#!/usr/bin/env python3
from __future__ import annotations

import base64
import csv
import gc
import io
import json
import os
import queue
import re
import select
import shlex
import socket
import subprocess
import threading
import time
import urllib.parse
import urllib.request
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, Optional
import concurrent.futures
import sys
import uuid

# Force socket to resolve IPv4 only to avoid slow AAAA (IPv6) DNS resolution timeouts (e.g. in WSL)
_orig_getaddrinfo = socket.getaddrinfo
def _ipv4_getaddrinfo(host, port, family=0, type=0, proto=0, flags=0):
    if family == 0:
        family = socket.AF_INET
    return _orig_getaddrinfo(host, port, family, type, proto, flags)
socket.getaddrinfo = _ipv4_getaddrinfo

import vpn_utils
import proxy_server
import snapshot_utils

API_HTTPS_URL = os.environ.get("VPNGATE_API_HTTPS_URL", "https://www.vpngate.net/api/iphone/").strip()
API_HTTP_URL = os.environ.get("VPNGATE_API_HTTP_URL", "http://www.vpngate.net/api/iphone/").strip()
MIRROR_HTTPS_URL = os.environ.get(
    "VPNGATE_MIRROR_HTTPS_URL",
    "https://scssw.github.io/aimili-vpngate/vpngate.csv",
).strip()
MIRROR_HTTP_URL = os.environ.get(
    "VPNGATE_MIRROR_HTTP_URL",
    "http://scssw.github.io/aimili-vpngate/vpngate.csv",
).strip()
MIRROR_META_URL = os.environ.get(
    "VPNGATE_MIRROR_META_URL",
    "https://scssw.github.io/aimili-vpngate/vpngate.meta.json",
).strip()
API_URL = API_HTTPS_URL
FETCH_INTERVAL_SECONDS = int(os.environ.get("FETCH_INTERVAL_SECONDS", "960"))
CHECK_INTERVAL_SECONDS = int(os.environ.get("CHECK_INTERVAL_SECONDS", "960"))
TARGET_VALID_NODES = int(os.environ.get("TARGET_VALID_NODES", "3"))
MAX_SCAN_ROWS = int(os.environ.get("MAX_SCAN_ROWS", "1000"))
API_FETCH_TIMEOUT_SECONDS = int(os.environ.get("API_FETCH_TIMEOUT_SECONDS", "12"))
API_SOURCE_DEADLINE_SECONDS = int(os.environ.get("API_SOURCE_DEADLINE_SECONDS", "12"))
NODE_TEST_BATCH_SIZE = int(os.environ.get("NODE_TEST_BATCH_SIZE", "20"))
NODE_TEST_CONCURRENCY = max(1, int(os.environ.get("NODE_TEST_CONCURRENCY", "5")))
MEMORY_RECLAIM_INTERVAL_SECONDS = max(30, int(os.environ.get("MEMORY_RECLAIM_INTERVAL_SECONDS", "120")))
US_RESIDENTIAL_TARGET = int(os.environ.get("US_RESIDENTIAL_TARGET", "20"))
US_RESIDENTIAL_COUNTRY_SHORT = os.environ.get("US_RESIDENTIAL_COUNTRY_SHORT", "US").upper()
OPENVPN_TEST_TIMEOUT_SECONDS = int(os.environ.get("OPENVPN_TEST_TIMEOUT_SECONDS", "35"))
OPENVPN_CMD = os.environ.get("OPENVPN_CMD", "openvpn")
OPENVPN_AUTH_USER = os.environ.get("OPENVPN_AUTH_USER", "vpn")
OPENVPN_AUTH_PASS = os.environ.get("OPENVPN_AUTH_PASS", "vpn")
LOCAL_PROXY_HOST = os.environ.get("LOCAL_PROXY_HOST", "127.0.0.1")
LOCAL_PROXY_PORT = int(os.environ.get("LOCAL_PROXY_PORT", "7928"))
UI_HOST = os.environ.get("UI_HOST", "0.0.0.0")
UI_PORT = int(os.environ.get("UI_PORT", "8787"))
INVALID_BACKOFF_SECONDS = int(os.environ.get("INVALID_BACKOFF_SECONDS", str(30 * 60)))
AUTO_REPLENISH_COOLDOWN_SECONDS = int(os.environ.get("AUTO_REPLENISH_COOLDOWN_SECONDS", "60"))

ROOT_DIR = Path(sys.executable).resolve().parent if globals().get("__compiled__") else Path(__file__).resolve().parent
DATA_DIR = Path(os.environ["VPNGATE_DATA_DIR"]).resolve() if os.environ.get("VPNGATE_DATA_DIR") else ROOT_DIR / "vpngate_data"
CONFIG_DIR = DATA_DIR / "configs"
NODES_FILE = DATA_DIR / "nodes.json"
STATE_FILE = DATA_DIR / "state.json"
SLOTS_FILE = DATA_DIR / "slots.json"
AUTH_FILE = DATA_DIR / "vpngate_auth.txt"
UPSTREAM_PROXY_AUTH_FILE = DATA_DIR / "upstream_proxy_auth.txt"
API_CACHE_FILE = DATA_DIR / "api_snapshot.csv"
API_CACHE_META_FILE = DATA_DIR / "api_snapshot.meta.json"
BUNDLED_SNAPSHOT_FILE = ROOT_DIR / "mirror" / "vpngate.csv"

DEFAULT_SLOT_ID = "slot-1"
ROUTE_TABLE_BASE = 100
MAX_SLOT_COUNT = 50
TEST_TUN_START = 100
TEST_TUN_END = 200

class SourceDeadlineExceeded(TimeoutError):
    pass

class TunnelSlot:
    def __init__(
        self,
        slot_id: str,
        index: int,
        port: int,
        tun_index: int,
        name: str = "",
        host: str = LOCAL_PROXY_HOST,
        is_default: bool = False,
        saved: Optional[dict[str, Any]] = None,
    ) -> None:
        saved = saved or {}
        self.id = slot_id
        self.index = int(index)
        self.port = int(port)
        self.tun_index = int(tun_index)
        self.tun_dev = f"tun{self.tun_index}"
        self.route_table = ROUTE_TABLE_BASE + self.tun_index
        self.name = str(name or "").strip() or f"节点{self.index}"
        self.host = str(host or LOCAL_PROXY_HOST).strip() or LOCAL_PROXY_HOST
        self.is_default = bool(is_default)

        # Persistent per-slot settings
        self.location_lock_enabled = bool(saved.get("location_lock_enabled", False))
        self.location_lock_country = str(saved.get("location_lock_country", "") or "")
        self.location_lock_country_short = str(saved.get("location_lock_country_short", "") or "")
        self.location_lock_location = str(saved.get("location_lock_location", "") or "")
        self.location_lock_label = str(saved.get("location_lock_label", "") or "")
        self.residential_ip_lock_enabled = bool(saved.get("residential_ip_lock_enabled", False))
        self.anti_disconnect_enabled = bool(saved.get("anti_disconnect_enabled", True))
        self.manual_disconnected = bool(saved.get("manual_disconnected", not is_default))
        self.sort_priority_enabled = bool(saved.get("sort_priority_enabled", False))
        mode = str(saved.get("sort_priority_mode", "location") or "location")
        self.sort_priority_mode = mode if mode in ("location", "asn") else "location"
        self.sort_priority_locations = [str(x).strip() for x in (saved.get("sort_priority_locations") or []) if str(x).strip()]
        self.sort_priority_asns = [str(x).strip() for x in (saved.get("sort_priority_asns") or []) if str(x).strip()]
        self.preferred_node_id = str(saved.get("preferred_node_id", "") or "")

        # Runtime state
        self.process: Optional[subprocess.Popen[str]] = None
        self.proxy_server: Optional[proxy_server.ProxyServerInstance] = None
        self.active_openvpn_node_id: str = ""
        self.is_connecting: bool = bool(is_default and not self.manual_disconnected)
        self.last_check_message: str = (
            "服务已启动，正在初始化网络并获取候选 VPN 节点..."
            if is_default
            else f"已创建本地代理端口 {self.port} ({self.tun_dev})，请在下方选择代理节点连接"
        )
        self.active_node_latency: str = "正在准备" if is_default else "未连接"
        self.last_active_ping_time: float = 0.0
        self.last_active_latency: int = 0
        self.proxy_ok: Optional[bool] = None
        self.proxy_ip: str = "-"
        self.proxy_latency_ms: int = 0
        self.proxy_error: str = ""
        self.degraded_failover_active: bool = False
        self.degraded_failover_reason: str = ""

        self.anti_disconnect_lock = threading.Lock()
        self.anti_disconnect_in_progress = False
        self.deleted = False

    def is_running(self) -> bool:
        return self.process is not None and self.process.poll() is None

    def to_persisted_dict(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "index": self.index,
            "name": self.name,
            "port": self.port,
            "host": self.host,
            "tun_index": self.tun_index,
            "is_default": self.is_default,
            "location_lock_enabled": self.location_lock_enabled,
            "location_lock_country": self.location_lock_country,
            "location_lock_country_short": self.location_lock_country_short,
            "location_lock_location": self.location_lock_location,
            "location_lock_label": self.location_lock_label,
            "residential_ip_lock_enabled": self.residential_ip_lock_enabled,
            "anti_disconnect_enabled": self.anti_disconnect_enabled,
            "manual_disconnected": self.manual_disconnected,
            "sort_priority_enabled": self.sort_priority_enabled,
            "sort_priority_mode": self.sort_priority_mode,
            "sort_priority_locations": list(self.sort_priority_locations),
            "sort_priority_asns": list(self.sort_priority_asns),
            "preferred_node_id": self.preferred_node_id,
        }

    def to_summary_dict(self, nodes_by_id: Optional[dict[str, dict[str, Any]]] = None) -> dict[str, Any]:
        node = (nodes_by_id or {}).get(self.active_openvpn_node_id) if self.active_openvpn_node_id else None
        return {
            "id": self.id,
            "index": self.index,
            "name": self.name,
            "port": self.port,
            "host": self.host,
            "tun_dev": self.tun_dev,
            "route_table": self.route_table,
            "is_default": self.is_default,
            "active_openvpn_node_id": self.active_openvpn_node_id,
            "active_country": str(node.get("country") or "") if node else "",
            "active_country_short": str(node.get("country_short") or "") if node else "",
            "active_location": str(node.get("location") or "") if node else "",
            "active_ip": str(node.get("ip") or node.get("remote_host") or "") if node else "",
            "is_connecting": self.is_connecting,
            "proxy_ok": self.proxy_ok,
            "proxy_ip": self.proxy_ip,
            "proxy_latency_ms": self.proxy_latency_ms,
            "manual_disconnected": self.manual_disconnected,
        }

    def to_state_dict(self, base_state: dict[str, Any]) -> dict[str, Any]:
        st = dict(base_state)
        st["slot_id"] = self.id
        st["slot_index"] = self.index
        st["slot_name"] = self.name
        st["slot_is_default"] = self.is_default
        st["proxy_port"] = self.port
        st["proxy_host"] = self.host
        st["tun_dev"] = self.tun_dev
        st["route_table"] = self.route_table
        st["local_proxy"] = f"http://{self.host}:{self.port}"
        st["active_openvpn_node_id"] = self.active_openvpn_node_id
        st["is_connecting"] = self.is_connecting
        st["last_check_message"] = self.last_check_message
        st["active_node_latency"] = self.active_node_latency
        st["location_lock_enabled"] = self.location_lock_enabled
        st["location_lock_country"] = self.location_lock_country
        st["location_lock_country_short"] = self.location_lock_country_short
        st["location_lock_location"] = self.location_lock_location
        st["location_lock_label"] = self.location_lock_label
        st["residential_ip_lock_enabled"] = self.residential_ip_lock_enabled
        st["anti_disconnect_enabled"] = self.anti_disconnect_enabled
        st["manual_disconnected"] = self.manual_disconnected
        st["degraded_failover_active"] = self.degraded_failover_active
        st["degraded_failover_reason"] = self.degraded_failover_reason
        st["sort_priority_enabled"] = self.sort_priority_enabled
        st["sort_priority_mode"] = self.sort_priority_mode
        st["sort_priority_locations"] = list(self.sort_priority_locations)
        st["sort_priority_asns"] = list(self.sort_priority_asns)
        if self.proxy_ok is not None:
            st["proxy_ok"] = self.proxy_ok
            st["proxy_ip"] = self.proxy_ip
            st["proxy_latency_ms"] = self.proxy_latency_ms
            st["proxy_error"] = self.proxy_error
        else:
            st.pop("proxy_ok", None)
            st.pop("proxy_ip", None)
            st.pop("proxy_latency_ms", None)
            st.pop("proxy_error", None)
        return st

lock = threading.RLock()
slots_lock = threading.RLock()
slots_registry: dict[str, TunnelSlot] = {}
active_sessions: dict[str, float] = {}
maintain_nodes_lock = threading.Lock()
auto_replenish_lock = threading.Lock()
auto_replenish_in_progress = False
last_auto_replenish_at = 0.0

_libc = None
try:
    import ctypes
    if sys.platform.startswith("linux"):
        _libc = ctypes.CDLL("libc.so.6")
except Exception:
    _libc = None

def release_memory() -> bool:
    """Run Python garbage collection and ask glibc to return freed heap arenas to the OS."""
    gc.collect()
    if _libc is not None:
        try:
            return bool(_libc.malloc_trim(0))
        except Exception:
            pass
    return False

def prune_expired_sessions() -> None:
    now = time.time()
    with lock:
        expired = [tok for tok, exp in active_sessions.items() if now > exp]
        for tok in expired:
            active_sessions.pop(tok, None)

def memory_reclaim_loop() -> None:
    while True:
        time.sleep(MEMORY_RECLAIM_INTERVAL_SECONDS)
        try:
            prune_expired_sessions()
            release_memory()
        except Exception as exc:
            print(f"[内存回收] 定期释放内存异常: {exc}", flush=True)

_LEGACY_OPENVPN_UNSUPPORTED_RE = re.compile(
    r"^(\s*)(data-ciphers(?:-fallback)?)\b(.*)$",
    re.IGNORECASE,
)

def sanitize_openvpn_config_text(config_text: str, version: Optional[float] = None) -> str:
    """Strip/comment OpenVPN 2.5+ only directives when running on OpenVPN < 2.5."""
    ver = get_openvpn_version() if version is None else version
    if ver >= 2.5 or not config_text:
        return config_text
    changed = False
    out_lines: list[str] = []
    for line in config_text.splitlines(keepends=True):
        if _LEGACY_OPENVPN_UNSUPPORTED_RE.match(line):
            out_lines.append("# " + line)
            changed = True
        else:
            out_lines.append(line)
    return "".join(out_lines) if changed else config_text

def ensure_openvpn_config_compatible(config_path: Path, version: Optional[float] = None) -> None:
    """Rewrite an existing .ovpn file in place if it contains directives unsupported by OpenVPN < 2.5."""
    ver = get_openvpn_version() if version is None else version
    if ver >= 2.5 or not config_path.exists():
        return
    try:
        raw = config_path.read_text(encoding="utf-8", errors="replace")
        sanitized = sanitize_openvpn_config_text(raw, version=ver)
        if sanitized != raw:
            config_path.write_text(sanitized, encoding="utf-8")
    except OSError:
        pass

def get_node_config_text(node: dict[str, Any]) -> str:
    text = node.get("config_text")
    if text:
        return str(text)
    config_file = node.get("config_file")
    if config_file:
        path = Path(str(config_file))
        if path.exists():
            try:
                return path.read_text(encoding="utf-8")
            except OSError:
                return ""
    return ""

def ensure_node_config_file(node: dict[str, Any]) -> Path:
    config_file = str(node.get("config_file") or "").strip()
    if not config_file:
        raise RuntimeError("Node config_file path is missing")
    config_path = Path(config_file)
    if config_path.exists() and config_path.stat().st_size > 0:
        ensure_openvpn_config_compatible(config_path)
        return config_path
    config_text = node.get("config_text") or ""
    if not config_text:
        raise RuntimeError(f"OpenVPN config file missing: {config_path}")
    CONFIG_DIR.mkdir(exist_ok=True, parents=True)
    config_path.write_text(sanitize_openvpn_config_text(str(config_text)), encoding="utf-8")
    return config_path

def migrate_nodes_file_strip_config_text() -> None:
    """Migrate legacy nodes.json by moving inline config_text to CONFIG_DIR/*.ovpn files."""
    if not NODES_FILE.exists():
        return
    with lock:
        nodes = read_json(NODES_FILE, [])
        if not isinstance(nodes, list) or not nodes:
            return
        changed = False
        CONFIG_DIR.mkdir(exist_ok=True, parents=True)
        for n in nodes:
            if not isinstance(n, dict):
                continue
            cfg_text = n.pop("config_text", None)
            if cfg_text is not None:
                changed = True
                cfg_file = n.get("config_file")
                if cfg_file and cfg_text:
                    cfg_path = Path(str(cfg_file))
                    if not cfg_path.exists():
                        try:
                            cfg_path.write_text(sanitize_openvpn_config_text(str(cfg_text)), encoding="utf-8")
                        except OSError:
                            pass
        if changed:
            write_json(NODES_FILE, nodes)
            print(f"[内存优化] 已将 {len(nodes)} 个节点的配置精简出 nodes.json，释放内存占用。", flush=True)
    if changed:
        release_memory()

def ensure_dirs() -> None:
    DATA_DIR.mkdir(exist_ok=True)
    CONFIG_DIR.mkdir(exist_ok=True)
    if not AUTH_FILE.exists():
        AUTH_FILE.write_text(f"{OPENVPN_AUTH_USER}\n{OPENVPN_AUTH_PASS}\n", encoding="utf-8")
        try:
            AUTH_FILE.chmod(0o600)
        except OSError:
            pass

def write_json(path: Path, data: Any) -> None:
    with lock:
        tmp = path.with_suffix(path.suffix + ".tmp")
        tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
        tmp.replace(path)

def read_json(path: Path, default: Any) -> Any:
    with lock:
        try:
            return json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return default

import hashlib
import random

def generate_random_password() -> str:
    import string
    chars = string.ascii_letters + string.digits
    while True:
        pwd = "".join(random.choices(chars, k=12))
        # Ensure it contains at least one lowercase, one uppercase, and one digit
        has_lower = any(c.islower() for c in pwd)
        has_upper = any(c.isupper() for c in pwd)
        has_digit = any(c.isdigit() for c in pwd)
        if has_lower and has_upper and has_digit:
            return pwd

def generate_random_username() -> str:
    import string
    chars = string.ascii_letters + string.digits
    while True:
        uname = "".join(random.choices(chars, k=12))
        # Ensure it starts with a letter and contains at least one lowercase, one uppercase, and one digit
        if uname[0].isalpha():
            has_lower = any(c.islower() for c in uname)
            has_upper = any(c.isupper() for c in uname)
            has_digit = any(c.isdigit() for c in uname)
            if has_lower and has_upper and has_digit:
                return uname

def load_ui_config() -> dict[str, Any]:
    with lock:
        auth_file = DATA_DIR / "ui_auth.json"
        config = {
            "username": "",
            "secret_path": "EJsW2EeBo9lY",
            "password": "",
            "host": "0.0.0.0",
            "port": 8787
        }
        updated = False
        if auth_file.exists():
            try:
                data = json.loads(auth_file.read_text(encoding="utf-8"))
                for key, val in data.items():
                    config[key] = val
            except Exception:
                pass
        
        if not config.get("username"):
            config["username"] = generate_random_username()
            updated = True
            
        if not config.get("password"):
            config["password"] = generate_random_password()
            updated = True
            
        if not auth_file.exists() or updated:
            try:
                DATA_DIR.mkdir(exist_ok=True, parents=True)
                auth_file.write_text(json.dumps(config, ensure_ascii=False, indent=2), encoding="utf-8")
            except Exception:
                pass
                
        return config

def get_session_token(password: str, username: str = "admin") -> str:
    salt = "aimilivpn_secure_salt_2026"
    return hashlib.sha256((username + ":" + password + salt).encode("utf-8")).hexdigest()

def cleanup_old_logs(logs_dir: Path) -> None:
    try:
        now = time.time()
        three_days_sec = 3 * 24 * 60 * 60
        for path in logs_dir.glob("*.json"):
            match = re.match(r"^(\d{4}-\d{2}-\d{2})\.json$", path.name)
            if match:
                date_str = match.group(1)
                try:
                    file_time = time.mktime(time.strptime(date_str, "%Y-%m-%d"))
                    today_str = time.strftime("%Y-%m-%d", time.localtime())
                    today_time = time.mktime(time.strptime(today_str, "%Y-%m-%d"))
                    if today_time - file_time >= three_days_sec:
                        path.unlink()
                        print(f"[清理] 已删除3天前的旧日志文件: {path.name}", flush=True)
                except Exception:
                    if now - path.stat().st_mtime > three_days_sec:
                        path.unlink()
    except Exception as e:
        print(f"[清理错误] 清理旧日志失败: {e}", flush=True)

def log_to_json(level: str, module: str, message: str) -> None:
    try:
        logs_dir = DATA_DIR / "logs"
        logs_dir.mkdir(exist_ok=True, parents=True)
        date_str = time.strftime("%Y-%m-%d", time.localtime())
        log_file = logs_dir / f"{date_str}.json"
        entry = {
            "timestamp": time.strftime("%Y-%m-%d %H:%M:%S", time.localtime()),
            "level": level,
            "module": module,
            "message": message
        }
        with open(log_file, "a", encoding="utf-8") as f:
            f.write(json.dumps(entry, ensure_ascii=False) + "\n")
        cleanup_old_logs(logs_dir)
    except Exception as e:
        print(f"[Log Error] Failed to write JSON log: {e}", flush=True)

_SLOT_STATE_KEYS = {
    "active_openvpn_node_id",
    "is_connecting",
    "last_check_message",
    "active_node_latency",
    "location_lock_enabled",
    "location_lock_country",
    "location_lock_country_short",
    "location_lock_location",
    "location_lock_label",
    "residential_ip_lock_enabled",
    "anti_disconnect_enabled",
    "manual_disconnected",
    "degraded_failover_active",
    "degraded_failover_reason",
    "sort_priority_enabled",
    "sort_priority_mode",
    "sort_priority_locations",
    "sort_priority_asns",
    "proxy_ok",
    "proxy_ip",
    "proxy_latency_ms",
    "proxy_error",
    "preferred_node_id",
}

_SLOT_PERSISTENT_KEYS = {
    "location_lock_enabled",
    "location_lock_country",
    "location_lock_country_short",
    "location_lock_location",
    "location_lock_label",
    "residential_ip_lock_enabled",
    "anti_disconnect_enabled",
    "manual_disconnected",
    "sort_priority_enabled",
    "sort_priority_mode",
    "sort_priority_locations",
    "sort_priority_asns",
    "preferred_node_id",
}

def _ensure_default_slot() -> TunnelSlot:
    with slots_lock:
        slot = slots_registry.get(DEFAULT_SLOT_ID)
        if slot is None:
            slot = TunnelSlot(
                slot_id=DEFAULT_SLOT_ID,
                index=1,
                port=LOCAL_PROXY_PORT,
                tun_index=0,
                name="节点1",
                host=LOCAL_PROXY_HOST,
                is_default=True,
            )
            slots_registry[DEFAULT_SLOT_ID] = slot
        return slot

def get_slot(slot_id: Optional[str] = None, strict: bool = False) -> TunnelSlot:
    with slots_lock:
        sid = str(slot_id or "").strip()
        if not sid:
            return _ensure_default_slot()
        slot = slots_registry.get(sid)
        if slot is not None:
            return slot
        if strict:
            raise ValueError(f"本地节点配置不存在: {sid}")
        return _ensure_default_slot()

def get_all_slots() -> list[TunnelSlot]:
    with slots_lock:
        if not slots_registry:
            _ensure_default_slot()
        return sorted(slots_registry.values(), key=lambda s: s.index)

def get_all_active_node_ids(exclude_slot_id: str = "") -> set[str]:
    result: set[str] = set()
    for s in get_all_slots():
        if exclude_slot_id and s.id == exclude_slot_id:
            continue
        if s.active_openvpn_node_id:
            result.add(s.active_openvpn_node_id)
    return result

def get_slots_summary(nodes: Optional[list[dict[str, Any]]] = None) -> list[dict[str, Any]]:
    if nodes is None:
        nodes = read_json(NODES_FILE, [])
    nodes_by_id = {n["id"]: n for n in nodes if isinstance(n, dict) and n.get("id")}
    return [s.to_summary_dict(nodes_by_id) for s in get_all_slots()]

def save_slots_config() -> None:
    with slots_lock:
        data = [s.to_persisted_dict() for s in get_all_slots()]
    write_json(SLOTS_FILE, data)

def _build_global_state_base() -> dict[str, Any]:
    state = read_json(STATE_FILE, {})
    if not isinstance(state, dict):
        state = {}
    state.setdefault("api_url", API_URL)
    state.setdefault("mirror_url", MIRROR_HTTPS_URL)
    state.setdefault("mirror_freshness", "")
    state.setdefault("mirror_generated_at", 0.0)
    state.setdefault("target_valid_nodes", TARGET_VALID_NODES)
    state.setdefault("us_residential_target", US_RESIDENTIAL_TARGET)
    state.setdefault("us_residential_country_short", US_RESIDENTIAL_COUNTRY_SHORT)
    state.setdefault("fetch_interval_seconds", FETCH_INTERVAL_SECONDS)
    state.setdefault("check_interval_seconds", CHECK_INTERVAL_SECONDS)
    state.setdefault("local_proxy", f"http://{LOCAL_PROXY_HOST}:{LOCAL_PROXY_PORT}")
    state.setdefault("last_fetch_status", "not_started")
    state.setdefault("last_fetch_source", "")
    state.setdefault("last_check_message", "")
    state.setdefault("blacklisted_nodes", 0)
    ui_cfg = load_ui_config()
    state["username"] = ui_cfg.get("username", "admin")
    state["port"] = ui_cfg.get("port", 8787)
    state["secret_path"] = ui_cfg.get("secret_path", "EJsW2EeBo9lY")
    return state

def _sync_state_file(extra_global_updates: Optional[dict[str, Any]] = None) -> None:
    with lock:
        state = _build_global_state_base()
        if extra_global_updates:
            state.update(extra_global_updates)
        default_slot = _ensure_default_slot()
        merged = default_slot.to_state_dict(state)
        merged["slots"] = [
            {
                "id": s.id,
                "index": s.index,
                "name": s.name,
                "port": s.port,
                "tun_dev": s.tun_dev,
                "active_openvpn_node_id": s.active_openvpn_node_id,
                "is_connecting": s.is_connecting,
                "proxy_ok": s.proxy_ok,
                "proxy_ip": s.proxy_ip,
                "proxy_latency_ms": s.proxy_latency_ms,
            }
            for s in get_all_slots()
        ]
        write_json(STATE_FILE, merged)

def set_slot_state(slot: Optional[TunnelSlot], **updates: Any) -> None:
    target_slot = slot if slot is not None else _ensure_default_slot()
    global_updates: dict[str, Any] = {}
    persist_slots = False
    with slots_lock:
        for key, value in updates.items():
            if key in _SLOT_STATE_KEYS:
                setattr(target_slot, key, value)
                if key in _SLOT_PERSISTENT_KEYS:
                    persist_slots = True
            else:
                global_updates[key] = value
    if persist_slots:
        save_slots_config()
    if global_updates or target_slot.is_default:
        _sync_state_file(global_updates)

def set_state(slot: Optional[TunnelSlot] = None, **updates: Any) -> None:
    set_slot_state(slot, **updates)

def get_state(slot_id: Optional[str] = None) -> dict[str, Any]:
    base_state = _build_global_state_base()
    target_slot = get_slot(slot_id)
    return target_slot.to_state_dict(base_state)

def create_slot(port: int, name: str = "") -> TunnelSlot:
    try:
        port_int = int(port)
    except (TypeError, ValueError):
        raise ValueError("代理端口必须是 1 到 65535 之间的整数")
    if not (1 <= port_int <= 65535):
        raise ValueError("代理端口范围必须在 1 至 65535 之间")

    ui_cfg = load_ui_config()
    ui_port = parse_int(ui_cfg.get("port", UI_PORT))
    if port_int == ui_port:
        raise ValueError(f"端口 {port_int} 已被管理后台页面占用，请使用其他端口")

    with slots_lock:
        existing = get_all_slots()
        if len(existing) >= MAX_SLOT_COUNT:
            raise ValueError(f"最多支持创建 {MAX_SLOT_COUNT} 个本地节点")
        for s in existing:
            if s.port == port_int:
                raise ValueError(f"端口 {port_int} 已被 {s.name} 使用，请输入其他端口")

        used_tun = {s.tun_index for s in existing}
        tun_index = 0
        while tun_index in used_tun:
            tun_index += 1
        if tun_index >= TEST_TUN_START:
            raise ValueError("可用的虚拟网卡编号已达上限")

        next_index = max((s.index for s in existing), default=1) + 1
        slot_id = f"slot-{next_index}"
        while slot_id in slots_registry:
            next_index += 1
            slot_id = f"slot-{next_index}"

        slot_name = str(name or "").strip() or f"节点{next_index}"
        slot = TunnelSlot(
            slot_id=slot_id,
            index=next_index,
            port=port_int,
            tun_index=tun_index,
            name=slot_name,
            host=LOCAL_PROXY_HOST,
            is_default=False,
            saved={"manual_disconnected": True, "anti_disconnect_enabled": True},
        )

        # Start local SOCKS5/HTTP proxy synchronously to validate port availability immediately
        srv = proxy_server.ProxyServerInstance(slot.host, slot.port, interface=slot.tun_dev)
        try:
            srv.start()
        except Exception as exc:
            raise ValueError(f"端口 {port_int} 监听失败（可能已被其他程序占用）: {exc}")
        slot.proxy_server = srv
        slots_registry[slot.id] = slot

    save_slots_config()
    _sync_state_file()
    log_to_json("INFO", "Slot", f"新增本地节点 {slot.name} ({slot.id}), 端口 {slot.port}, 网卡 {slot.tun_dev}, 路由表 {slot.route_table}")
    return slot

def delete_slot(slot_id: str) -> None:
    with slots_lock:
        slot = slots_registry.get(slot_id)
        if slot is None:
            raise ValueError("指定的本地节点不存在")
        if slot.is_default or slot.id == DEFAULT_SLOT_ID:
            raise ValueError("默认主节点 (节点1) 不可删除")
        slot.deleted = True
        slot.manual_disconnected = True
        slots_registry.pop(slot_id, None)

    try:
        stop_slot_openvpn(slot)
    except Exception as exc:
        print(f"[Slot] 停止节点 {slot.name} OpenVPN 失败: {exc}", flush=True)
    if slot.proxy_server is not None:
        try:
            slot.proxy_server.stop()
        except Exception as exc:
            print(f"[Slot] 停止节点 {slot.name} 代理监听失败: {exc}", flush=True)
        slot.proxy_server = None

    save_slots_config()
    _sync_state_file()
    log_to_json("INFO", "Slot", f"已删除本地节点 {slot.name} ({slot.id}, 端口 {slot.port})")

def init_slots_on_startup(previous_state: dict[str, Any]) -> None:
    saved_slots = read_json(SLOTS_FILE, [])
    if not isinstance(saved_slots, list):
        saved_slots = []

    with slots_lock:
        slots_registry.clear()
        if saved_slots:
            for item in saved_slots:
                if not isinstance(item, dict):
                    continue
                sid = str(item.get("id") or "").strip()
                if not sid or sid in slots_registry:
                    continue
                is_def = bool(item.get("is_default")) or sid == DEFAULT_SLOT_ID
                idx = parse_int(item.get("index")) or (1 if is_def else len(slots_registry) + 1)
                port = parse_int(item.get("port")) or (LOCAL_PROXY_PORT if is_def else LOCAL_PROXY_PORT + idx - 1)
                tun_idx = parse_int(item.get("tun_index")) if item.get("tun_index") is not None else (0 if is_def else idx - 1)
                slot = TunnelSlot(
                    slot_id=sid,
                    index=idx,
                    port=LOCAL_PROXY_PORT if is_def else port,
                    tun_index=0 if is_def else tun_idx,
                    name=str(item.get("name") or f"节点{idx}"),
                    host=str(item.get("host") or LOCAL_PROXY_HOST),
                    is_default=is_def,
                    saved=item,
                )
                slots_registry[slot.id] = slot

        if DEFAULT_SLOT_ID not in slots_registry:
            default_saved = {
                "location_lock_enabled": bool(previous_state.get("location_lock_enabled", False)),
                "location_lock_country": str(previous_state.get("location_lock_country", "") or ""),
                "location_lock_country_short": str(previous_state.get("location_lock_country_short", "") or ""),
                "location_lock_location": str(previous_state.get("location_lock_location", "") or ""),
                "location_lock_label": str(previous_state.get("location_lock_label", "") or ""),
                "residential_ip_lock_enabled": bool(previous_state.get("residential_ip_lock_enabled", False)),
                "anti_disconnect_enabled": bool(previous_state.get("anti_disconnect_enabled", True)),
                "manual_disconnected": False,
                "sort_priority_enabled": bool(previous_state.get("sort_priority_enabled", False)),
                "sort_priority_mode": str(previous_state.get("sort_priority_mode", "location") or "location"),
                "sort_priority_locations": previous_state.get("sort_priority_locations") or [],
                "sort_priority_asns": previous_state.get("sort_priority_asns") or [],
            }
            slots_registry[DEFAULT_SLOT_ID] = TunnelSlot(
                slot_id=DEFAULT_SLOT_ID,
                index=1,
                port=LOCAL_PROXY_PORT,
                tun_index=0,
                name="节点1",
                host=LOCAL_PROXY_HOST,
                is_default=True,
                saved=default_saved,
            )

    save_slots_config()
    for slot in get_all_slots():
        srv = proxy_server.ProxyServerInstance(slot.host, slot.port, interface=slot.tun_dev)
        try:
            srv.start()
            slot.proxy_server = srv
        except Exception as exc:
            print(f"[网关] 启动 {slot.name} 代理 {slot.host}:{slot.port} ({slot.tun_dev}) 失败: {exc}", flush=True)

def safe_name(value: str) -> str:
    value = re.sub(r"[^A-Za-z0-9_.-]+", "_", value.strip())
    return value.strip("._") or "node"

def parse_int(value: Any) -> int:
    try:
        return int(value)
    except (TypeError, ValueError):
        return 0

def proxy_basic_auth_header(username: str, password: str) -> str:
    token = base64.b64encode(f"{username}:{password}".encode("utf-8")).decode("ascii")
    return f"Proxy-Authorization: Basic {token}\r\n"

def recv_exact_from_socket(sock: socket.socket, size: int) -> bytes:
    data = b""
    while len(data) < size:
        chunk = sock.recv(size - len(data))
        if not chunk:
            raise RuntimeError("Unexpected EOF while reading proxy response")
        data += chunk
    return data

def read_http_response_head(sock: socket.socket, limit: int = 65536) -> bytes:
    data = b""
    while b"\r\n\r\n" not in data:
        chunk = sock.recv(4096)
        if not chunk:
            break
        data += chunk
        if len(data) > limit:
            raise RuntimeError("Proxy response header too large")
    if b"\r\n\r\n" not in data:
        raise RuntimeError("Incomplete HTTP proxy response header")
    return data

def socks5_address_bytes(host: str) -> tuple[int, bytes]:
    try:
        return 1, socket.inet_aton(host)
    except OSError:
        pass
    try:
        return 4, socket.inet_pton(socket.AF_INET6, host)
    except OSError:
        pass
    host_bytes = host.encode("idna")
    if len(host_bytes) > 255:
        raise RuntimeError("SOCKS5 target host name is too long")
    return 3, bytes([len(host_bytes)]) + host_bytes

def read_socks5_connect_reply(sock: socket.socket) -> None:
    header = recv_exact_from_socket(sock, 4)
    if header[0] != 5:
        raise RuntimeError("Invalid SOCKS5 reply version")
    atyp = header[3]
    if atyp == 1:
        recv_exact_from_socket(sock, 4)
    elif atyp == 3:
        domain_len = recv_exact_from_socket(sock, 1)[0]
        recv_exact_from_socket(sock, domain_len)
    elif atyp == 4:
        recv_exact_from_socket(sock, 16)
    else:
        raise RuntimeError(f"Invalid SOCKS5 reply address type: {atyp}")
    recv_exact_from_socket(sock, 2)
    if header[1] != 0:
        raise RuntimeError(f"SOCKS5 connection request rejected, code={header[1]}")

def format_host_port(host: str, port: int) -> str:
    return f"[{host}]:{port}" if ":" in host and not host.startswith("[") else f"{host}:{port}"

def fetch_api_text_via_proxy(url: str, ptype: str, phost: str, pport: int, use_ssl_verify: bool = True) -> str:
    import ssl
    parsed = urllib.parse.urlsplit(url)
    domain = parsed.hostname or "www.vpngate.net"
    port = parsed.port or (443 if parsed.scheme == "https" else 80)
    is_https = parsed.scheme == "https"
    path = parsed.path or "/"
    if parsed.query:
        path += "?" + parsed.query

    is_ipv6 = ":" in phost
    af = socket.AF_INET6 if is_ipv6 else socket.AF_INET
    s = None
    try:
        s = socket.socket(af, socket.SOCK_STREAM)
        s.settimeout(API_FETCH_TIMEOUT_SECONDS)
        s.connect((phost, pport))
        proxy_user, proxy_pass = vpn_utils.get_upstream_proxy_auth()
        if ptype == "socks":
            if proxy_user is not None:
                s.sendall(b"\x05\x02\x00\x02")
            else:
                s.sendall(b"\x05\x01\x00")
            resp = recv_exact_from_socket(s, 2)
            if len(resp) < 2 or resp[0] != 5:
                raise RuntimeError("SOCKS5 authentication failed or unsupported")
            if resp[1] == 2:
                if proxy_user is None:
                    raise RuntimeError("SOCKS5 proxy requires username/password authentication")
                user_bytes = proxy_user.encode("utf-8")
                pass_bytes = (proxy_pass or "").encode("utf-8")
                if len(user_bytes) > 255 or len(pass_bytes) > 255:
                    raise RuntimeError("SOCKS5 proxy credentials are too long")
                s.sendall(b"\x01" + bytes([len(user_bytes)]) + user_bytes + bytes([len(pass_bytes)]) + pass_bytes)
                auth_resp = recv_exact_from_socket(s, 2)
                if len(auth_resp) < 2 or auth_resp[1] != 0:
                    raise RuntimeError("SOCKS5 username/password authentication failed")
            elif resp[1] != 0:
                raise RuntimeError("SOCKS5 authentication method unsupported")
            atyp, addr_bytes = socks5_address_bytes(domain)
            req = b"\x05\x01\x00" + bytes([atyp]) + addr_bytes + port.to_bytes(2, 'big')
            s.sendall(req)
            read_socks5_connect_reply(s)
            if is_https:
                ctx = ssl.create_default_context() if use_ssl_verify else ssl._create_unverified_context()
                s = ctx.wrap_socket(s, server_hostname=domain)
        else: # http proxy
            if is_https:
                authority = format_host_port(domain, port)
                auth_header = proxy_basic_auth_header(proxy_user, proxy_pass or "") if proxy_user is not None else ""
                req_str = f"CONNECT {authority} HTTP/1.1\r\nHost: {authority}\r\nUser-Agent: Mozilla/5.0 vpngate-openvpn-manager/2.0\r\n{auth_header}Proxy-Connection: Keep-Alive\r\n\r\n"
                s.sendall(req_str.encode('ascii'))
                resp = read_http_response_head(s)
                status_line = resp.split(b"\r\n", 1)[0].decode("utf-8", errors="replace")
                status_parts = status_line.split()
                status_code = int(status_parts[1]) if len(status_parts) >= 2 and status_parts[1].isdigit() else 0
                if status_code != 200:
                    raise RuntimeError(f"HTTP CONNECT tunnel failed: {status_line}")
                ctx = ssl.create_default_context() if use_ssl_verify else ssl._create_unverified_context()
                s = ctx.wrap_socket(s, server_hostname=domain)

        if ptype == "http" and not is_https:
            request_uri = url
        else:
            request_uri = path
            
        req_headers = (
            f"GET {request_uri} HTTP/1.1\r\n"
            f"Host: {domain}\r\n"
            f"User-Agent: Mozilla/5.0 AimiliVPN/2.1.5\r\n"
            f"Accept: text/plain,*/*\r\n"
            f"{proxy_basic_auth_header(proxy_user, proxy_pass or '') if ptype == 'http' and not is_https and proxy_user is not None else ''}"
            f"Connection: close\r\n\r\n"
        )
        s.sendall(req_headers.encode('utf-8'))

        response_data = b""
        while True:
            chunk = s.recv(4096)
            if not chunk:
                break
            response_data += chunk
            if len(response_data) > snapshot_utils.MAX_SNAPSHOT_BYTES + 65536:
                raise RuntimeError("API response exceeds the maximum allowed size")
    finally:
        if s is not None:
            try:
                s.close()
            except Exception:
                pass

    header_end = response_data.find(b"\r\n\r\n")
    if header_end == -1:
        raise RuntimeError("Invalid HTTP response format")
    
    headers_part = response_data[:header_end].decode('utf-8', errors='replace')
    body_part = response_data[header_end+4:]

    lines = headers_part.splitlines()
    if not lines:
        raise RuntimeError("Empty response headers")
    status_line = lines[0]
    status_parts = status_line.split()
    if len(status_parts) >= 2:
        try:
            status_code = int(status_parts[1])
            if status_code != 200:
                raise RuntimeError(f"HTTP Server returned status {status_code}: {status_line}")
        except ValueError:
            pass

    is_chunked = False
    for line in lines[1:]:
        if ":" in line:
            k, v = line.split(":", 1)
            if k.strip().lower() == "transfer-encoding" and "chunked" in v.lower():
                is_chunked = True
                break

    if is_chunked:
        decoded = b""
        idx = 0
        while idx < len(body_part):
            c_end = body_part.find(b"\r\n", idx)
            if c_end == -1:
                break
            chunk_size_str = body_part[idx:c_end].split(b";")[0].strip()
            try:
                chunk_size = int(chunk_size_str, 16)
            except ValueError:
                break
            if chunk_size == 0:
                break
            idx = c_end + 2
            decoded += body_part[idx : idx + chunk_size]
            idx += chunk_size + 2
        body_part = decoded

    return body_part.decode('utf-8', errors='replace')

def fetch_api_text(url: str | None = None, use_ssl_verify: bool = True) -> str:
    if url is None:
        url = API_URL
    
    ptype, phost, pport = vpn_utils.get_upstream_proxy()
    if ptype and phost and pport:
        try:
            print(f"[fetch_api_text] 监测到上游代理 ({ptype}://{phost}:{pport})，尝试通过代理获取 API...", flush=True)
            return fetch_api_text_via_proxy(url, ptype, phost, pport, use_ssl_verify)
        except Exception as e:
            print(f"[fetch_api_text] 通过代理获取 API 失败: {e}，尝试使用直连/默认系统代理...", flush=True)
            log_to_json("WARNING", "Main", f"使用代理 {ptype}://{phost}:{pport} 获取 API 失败: {e}")

    request = urllib.request.Request(
        url,
        headers={
            "User-Agent": "Mozilla/5.0 AimiliVPN/2.1.5",
            "Accept": "text/plain,*/*",
        },
    )
    def read_limited(response: Any) -> bytes:
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = response.read(65536)
            if not chunk:
                break
            total += len(chunk)
            if total > snapshot_utils.MAX_SNAPSHOT_BYTES:
                raise RuntimeError("API response exceeds the maximum allowed size")
            chunks.append(chunk)
        return b"".join(chunks)

    if url.startswith("https://") and not use_ssl_verify:
        import ssl
        ctx = ssl._create_unverified_context()
        with urllib.request.urlopen(request, timeout=API_FETCH_TIMEOUT_SECONDS, context=ctx) as response:
            return read_limited(response).decode("utf-8", errors="replace")
    else:
        with urllib.request.urlopen(request, timeout=API_FETCH_TIMEOUT_SECONDS) as response:
            return read_limited(response).decode("utf-8", errors="replace")

def fetch_api_text_with_deadline(
    url: str,
    use_ssl_verify: bool = True,
    deadline_seconds: int | None = None,
) -> str:
    deadline = deadline_seconds or API_SOURCE_DEADLINE_SECONDS
    result_queue: queue.Queue[tuple[bool, Any]] = queue.Queue(maxsize=1)

    def worker() -> None:
        try:
            result_queue.put((True, fetch_api_text(url, use_ssl_verify)))
        except BaseException as exc:
            result_queue.put((False, exc))

    threading.Thread(target=worker, daemon=True).start()
    try:
        ok, value = result_queue.get(timeout=deadline)
    except queue.Empty as exc:
        raise SourceDeadlineExceeded(f"节点源超过 {deadline} 秒总时限") from exc
    if ok:
        return str(value)
    raise value

def parse_vpngate_rows(text: str) -> list[dict[str, str]]:
    filtered = io.StringIO()
    first = True
    for line in io.StringIO(text):
        stripped = line.rstrip("\r\n")
        if not stripped or stripped.startswith("*"):
            continue
        if first:
            if stripped.startswith("#"):
                stripped = stripped[1:]
            first = False
        filtered.write(stripped)
        filtered.write("\n")
    filtered.seek(0)
    return list(csv.DictReader(filtered))

def decode_config(encoded: str) -> str:
    return snapshot_utils.decode_config(encoded)

def load_blacklist() -> dict[str, dict[str, Any]]:
    return {}

def mark_blacklisted(node: dict[str, Any], message: str) -> None:
    pass

def row_to_node(row: dict[str, str], config_text: str) -> dict[str, Any]:
    ip = row.get("IP", "")
    country_short = row.get("CountryShort", "")
    remote_host, remote_port, proto = vpn_utils.parse_remote(config_text, ip)
    node_id = safe_name("_".join([country_short or "XX", ip or remote_host, str(remote_port), proto]))
    config_path = CONFIG_DIR / f"{node_id}.ovpn"
    
    country_long = row.get("CountryLong", "")
    country_zh = vpn_utils.COUNTRY_TRANSLATIONS.get(country_long, vpn_utils.COUNTRY_TRANSLATIONS.get(country_long.strip(), country_long))
    return {
        "id": node_id,
        "country": country_zh,
        "country_short": country_short,
        "host_name": row.get("HostName", ""),
        "ip": ip,
        "score": parse_int(row.get("Score")),
        "ping": parse_int(row.get("Ping")),
        "speed": parse_int(row.get("Speed")),
        "sessions": parse_int(row.get("NumVpnSessions")),
        "owner": "",
        "asn": "",
        "as_name": "",
        "location": "",
        "ip_type": "",
        "quality": "",
        "latency_ms": 0,
        "config_file": str(config_path),
        "config_text": config_text,
        "proto": proto,
        "remote_host": remote_host,
        "remote_port": remote_port,
        "fetched_at": time.time(),
        "probe_status": "not_checked",
        "probe_message": "",
        "probed_at": 0,
    }

def api_network_sources() -> list[tuple[str, str]]:
    configured = [
        ("official_https", API_HTTPS_URL),
        ("official_http", API_HTTP_URL),
        ("github_pages_https", MIRROR_HTTPS_URL),
        ("github_pages_http_redirect_https", MIRROR_HTTP_URL),
    ]
    sources: list[tuple[str, str]] = []
    seen: set[str] = set()
    for label, url in configured:
        normalized = str(url or "").strip()
        if not normalized or normalized in seen:
            continue
        if not normalized.startswith(("https://", "http://")):
            print(f"[配置警告] 忽略不支持的节点源 URL: {normalized}", flush=True)
            continue
        seen.add(normalized)
        sources.append((label, normalized))
    return sources

def read_snapshot_file(path: Path) -> str:
    size = path.stat().st_size
    if size <= 0 or size > snapshot_utils.MAX_SNAPSHOT_BYTES:
        raise ValueError(f"本地快照大小无效: {size}")
    return path.read_bytes().decode("utf-8", errors="strict")

def cache_api_snapshot(text: str, source: str, row_count: Optional[int] = None) -> None:
    if row_count is None:
        validated_rows = snapshot_utils.parse_and_validate_snapshot(text, max_rows=MAX_SCAN_ROWS)
        row_count = len(validated_rows)
        del validated_rows
    encoded = text.encode("utf-8")
    with lock:
        DATA_DIR.mkdir(exist_ok=True, parents=True)
        tmp = API_CACHE_FILE.with_suffix(API_CACHE_FILE.suffix + ".tmp")
        tmp.write_bytes(encoded)
        tmp.replace(API_CACHE_FILE)
        write_json(
            API_CACHE_META_FILE,
            {
                "source": source,
                "cached_at": time.time(),
                "row_count": row_count,
                "byte_count": len(encoded),
                "sha256": hashlib.sha256(encoded).hexdigest(),
            },
        )
    del encoded

def read_mirror_freshness() -> tuple[float, str]:
    if not MIRROR_META_URL:
        return 0.0, ""
    try:
        raw = fetch_api_text_with_deadline(MIRROR_META_URL, True, deadline_seconds=2)
        meta = json.loads(raw)
        generated_at = float(meta.get("generated_at", 0) or 0)
        if generated_at <= 0:
            return 0.0, ""
        age_seconds = max(0, int(time.time() - generated_at))
        if age_seconds < 3600:
            age_text = f"{max(1, age_seconds // 60)} 分钟"
        else:
            age_text = f"{age_seconds / 3600:.1f} 小时"
        return generated_at, f"镜像生成于 {age_text}前"
    except Exception as exc:
        print(f"[镜像元数据] 读取失败: {exc}", flush=True)
        return 0.0, "镜像生成时间未知"

def rows_to_candidates(
    rows: list[dict[str, str]],
    blacklist: dict[str, dict[str, Any]],
) -> list[dict[str, Any]]:
    candidates: list[dict[str, Any]] = []
    seen_ips: set[str] = set()
    for row in rows[:MAX_SCAN_ROWS]:
        ip = row.get("IP", "")
        if not ip or ip in seen_ips:
            continue
        try:
            config_text = decode_config(row.get("OpenVPN_ConfigData_Base64", ""))
            snapshot_utils.validate_openvpn_config(config_text)
            node = row_to_node(row, config_text)
        except Exception as row_exc:
            print(f"[fetch_candidates] 跳过损坏或不安全的节点配置记录: {row_exc}", flush=True)
            log_to_json("WARNING", "Main", f"跳过损坏或不安全的节点配置记录: {row_exc}")
            continue
        entry = blacklist.get(node["id"])
        if entry and float(entry.get("until", 0) or 0) > time.time():
            continue
        candidates.append(node)
        seen_ips.add(ip)
    return candidates

def fetch_candidates() -> list[dict[str, Any]]:
    blacklist = load_blacklist()
    last_err: Exception | None = None
    deadline_hosts: set[str] = set()
    log_to_json("INFO", "Main", "开始按官方、GitHub Pages、本地缓存顺序拉取节点列表...")

    for source_name, url in api_network_sources():
        source_host = (urllib.parse.urlsplit(url).hostname or "").lower()
        if url.startswith("http://") and source_host in deadline_hosts:
            msg = f"跳过同主机慢速 HTTP 节点源 {source_name}: {url}"
            print(f"[fetch_candidates] {msg}", flush=True)
            log_to_json("WARNING", "Main", msg)
            continue
        try:
            msg = f"尝试节点源 {source_name}: {url}"
            print(f"[fetch_candidates] {msg}", flush=True)
            log_to_json("INFO", "Main", msg)
            api_text = fetch_api_text_with_deadline(url, True)
            rows = parse_vpngate_rows(api_text)
            candidates = rows_to_candidates(rows, blacklist)
            if not candidates:
                raise ValueError("节点源通过格式校验，但没有未被屏蔽的候选节点")

            if url.startswith("https://"):
                try:
                    cache_api_snapshot(api_text, source_name, row_count=len(candidates))
                except Exception as cache_err:
                    print(f"[fetch_candidates] 写入本地快照缓存失败: {cache_err}", flush=True)
            del api_text, rows

            mirror_generated_at = 0.0
            mirror_freshness = ""
            if source_name.startswith("github_pages"):
                mirror_generated_at, mirror_freshness = read_mirror_freshness()
            source_note = f"，{mirror_freshness}" if mirror_freshness else ""

            set_state(
                last_fetch_at=time.time(),
                last_fetch_status="ok",
                last_fetch_source=source_name,
                last_fetch_message=(
                    f"从 {source_name} 成功获取 {len(candidates)} 个候选节点{source_note}。"
                ),
                mirror_generated_at=mirror_generated_at,
                mirror_freshness=mirror_freshness,
                blacklisted_nodes=len(blacklist),
            )
            log_to_json(
                "INFO",
                "Main",
                f"节点源 {source_name} 获取成功，共 {len(candidates)} 个候选节点",
            )
            return candidates
        except Exception as e:
            last_err = e
            if isinstance(e, SourceDeadlineExceeded) and url.startswith("https://"):
                deadline_hosts.add(source_host)
            print(f"[fetch_candidates] 节点源 {source_name} 失败: {e}", flush=True)
            log_to_json("WARNING", "Main", f"节点源 {source_name} 失败: {e}")

    local_sources = [("local_cache", API_CACHE_FILE)]
    if BUNDLED_SNAPSHOT_FILE != API_CACHE_FILE:
        local_sources.append(("bundled_initial", BUNDLED_SNAPSHOT_FILE))
    for source_name, path in local_sources:
        try:
            if not path.exists():
                continue
            api_text = read_snapshot_file(path)
            rows = parse_vpngate_rows(api_text)
            candidates = rows_to_candidates(rows, blacklist)
            if not candidates:
                raise ValueError("本地快照没有未被屏蔽的候选节点")
            if source_name == "bundled_initial" and not API_CACHE_FILE.exists():
                try:
                    cache_api_snapshot(api_text, source_name, row_count=len(candidates))
                except Exception:
                    pass
            del api_text, rows
            set_state(
                last_fetch_at=time.time(),
                last_fetch_status="cached",
                last_fetch_source=source_name,
                last_fetch_message=(
                    f"网络节点源不可用，已载入 {source_name} 的 {len(candidates)} 个候选节点。"
                ),
                blacklisted_nodes=len(blacklist),
            )
            log_to_json(
                "WARNING",
                "Main",
                f"网络节点源不可用，使用 {source_name}，共 {len(candidates)} 个候选节点",
            )
            return candidates
        except Exception as e:
            last_err = e
            print(f"[fetch_candidates] 本地节点源 {source_name} 失败: {e}", flush=True)
            log_to_json("WARNING", "Main", f"本地节点源 {source_name} 失败: {e}")

    err_code, diag_msg = vpn_utils.diagnose_api_failure(API_URL)
    full_err_msg = f"所有节点源和本地缓存均失败: {last_err} | 诊断结果: {diag_msg}"
    print(f"[错误代码 {err_code}] {full_err_msg}", flush=True)
    log_to_json("ERROR", "Main", f"[错误代码 {err_code}] {full_err_msg}")
    set_state(
        last_fetch_status="error",
        last_fetch_error_code=err_code,
        last_fetch_source="",
        last_fetch_message=diag_msg,
    )
    if last_err:
        raise RuntimeError(diag_msg) from last_err
    raise RuntimeError(diag_msg)

def cached_nodes() -> list[dict[str, Any]]:
    return read_json(NODES_FILE, [])

_openvpn_version = None

def get_openvpn_version() -> float:
    global _openvpn_version
    if _openvpn_version is not None:
        return _openvpn_version
    try:
        cmd = shlex.split(OPENVPN_CMD, posix=False) or ["openvpn"]
        res = subprocess.run([cmd[0], "--version"], capture_output=True, text=True, timeout=2)
        match = re.search(r"OpenVPN\s+(\d+\.\d+)", res.stdout or res.stderr)
        if match:
            _openvpn_version = float(match.group(1))
            return _openvpn_version
    except Exception:
        pass
    _openvpn_version = 2.4
    return _openvpn_version

def openvpn_command(config_file: str, route_nopull: bool, dev: str = "tun0") -> list[str]:
    command = shlex.split(OPENVPN_CMD, posix=False) or ["openvpn"]
    command.extend(
        [
            "--config",
            config_file,
            "--dev",
            dev,
            "--dev-type",
            "tun",
            "--pull-filter",
            "ignore",
            "route-ipv6",
            "--pull-filter",
            "ignore",
            "ifconfig-ipv6",
            "--route-delay",
            "2",
            "--connect-retry-max",
            "1",
            "--connect-timeout",
            "15",
            "--auth-user-pass",
            str(AUTH_FILE),
            "--auth-nocache",
        ]
    )
    
    version = get_openvpn_version()
    if version >= 2.5:
        command.extend(["--data-ciphers", "AES-128-CBC:AES-256-GCM:AES-128-GCM:CHACHA20-POLY1305"])
    else:
        ensure_openvpn_config_compatible(Path(config_file), version=version)
        command.extend(["--ncp-ciphers", "AES-128-CBC:AES-256-GCM:AES-128-GCM:CHACHA20-POLY1305"])

    command.extend(["--verb", "3"])
    
    try:
        content = Path(config_file).read_text(encoding="utf-8", errors="replace")
        if vpn_utils.is_config_tcp(content):
            ptype, host, port = vpn_utils.get_upstream_proxy()
            if ptype == "socks" and host and port:
                command.extend(["--socks-proxy", host, str(port)])
            elif ptype == "http" and host and port:
                command.extend(["--http-proxy", host, str(port)])
    except Exception:
        pass
        
    if route_nopull:
        command.append("--route-nopull")
    return command

def stop_process(process: Optional[subprocess.Popen[str]]) -> None:
    if process is None:
        return
    if process.poll() is None:
        process.terminate()
        try:
            process.wait(timeout=8)
        except subprocess.TimeoutExpired:
            process.kill()
            try:
                process.wait(timeout=2)
            except Exception:
                pass
    if process.stdout is not None:
        try:
            process.stdout.close()
        except Exception:
            pass

def kill_existing_openvpn_processes(dev: Optional[str] = None) -> None:
    if not sys.platform.startswith("linux"):
        return
    try:
        if dev:
            # Terminate only openvpn processes bound to this exact virtual device (avoid tun1 matching tun10)
            subprocess.run(["pkill", "-f", f"openvpn.*--dev {dev}( |$)"], capture_output=True, timeout=2)
        else:
            subprocess.run(["pkill", "-f", "openvpn.*vpngate_data"], capture_output=True, timeout=2)
            print("[Cleanup] Terminated existing AimiliVPN OpenVPN processes.", flush=True)
    except Exception as e:
        print(f"[Cleanup Error] Failed to kill existing OpenVPN processes: {e}", flush=True)

def update_handshake_status(line_lower: str, slot: Optional[TunnelSlot] = None) -> None:
    status_map = {
        "resolving": ("解析域名", "正在解析服务器域名与 IP 地址..."),
        "udp link local": ("物理连接", "已创建本地套接字，开始尝试发送数据包..."),
        "tcp link local": ("物理连接", "已创建本地套接字，开始尝试发送数据包..."),
        "tls: initial packet": ("证书握手", "已成功发送首包，正在与远程服务器建立 TLS 安全通道..."),
        "verify ok": ("证书校验", "服务器证书校验成功，正在进行身份验证..."),
        "peer connection initiated": ("协商加密", "控制通道已建立，已初始化与服务器的加密对等连接..."),
        "push_request": ("请求配置", "正在向服务器发送 PUSH_REQUEST 请求配置参数与 IP 分配..."),
        "push_reply": ("应用配置", "已接收服务器 PUSH_REPLY，获取到 IP 分配，正在准备配置网卡..."),
        "tun/tap device": ("创建网卡", "正在创建虚拟通道并打开 TUN 虚拟网卡设备..."),
        "do_ifconfig": ("网卡配置", "正在为虚拟网卡配置 IP 地址及相关网络属性..."),
    }
    for key, (short_status, detailed_desc) in status_map.items():
        if key in line_lower:
            set_slot_state(slot, active_node_latency=short_status, last_check_message=detailed_desc)
            break

def run_openvpn_until_ready(
    config_file: str,
    keep_alive: bool,
    route_nopull: bool,
    timeout: Optional[int] = None,
    dev: str = "tun0",
    slot: Optional[TunnelSlot] = None,
) -> tuple[bool, str, Optional[subprocess.Popen[str]]]:
    limit = timeout if timeout is not None else OPENVPN_TEST_TIMEOUT_SECONDS
    try:
        process = subprocess.Popen(
            openvpn_command(config_file, route_nopull, dev),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            cwd=str(ROOT_DIR),
        )
    except FileNotFoundError:
        return False, "openvpn command not found", None
    except OSError as exc:
        return False, f"openvpn start failed: {exc}", None

    lines: queue.Queue[Optional[str]] = queue.Queue()
    startup_done = [False]
    log_prefix = f"[OpenVPN:{dev}]"

    def reader() -> None:
        assert process.stdout is not None
        for line in process.stdout:
            if not startup_done[0]:
                lines.put(line.rstrip())
            else:
                if keep_alive:
                    print(f"{log_prefix} {line.rstrip()}", flush=True)
        if not startup_done[0]:
            lines.put(None)

    threading.Thread(target=reader, daemon=True).start()
    started = time.time()
    tail: list[str] = []
    ok = False
    message = "OpenVPN did not complete initialization."
    while time.time() - started < limit:
        try:
            line = lines.get(timeout=0.5)
        except queue.Empty:
            if process.poll() is not None:
                break
            continue
        if line is None:
            break
        if line:
            tail.append(line)
            tail = tail[-8:]
            if keep_alive:
                print(f"{log_prefix} {line}", flush=True)
        lower = line.lower()
        if keep_alive:
            update_handshake_status(lower, slot=slot)
        if "initialization sequence completed" in lower:
            ok = True
            message = f"OpenVPN connected in {int((time.time() - started) * 1000)} ms."
            break
        if "auth_failed" in lower or "authentication failed" in lower:
            message = "AUTH_FAILED"
            break
        if "cannot ioctl" in lower or "fatal error" in lower:
            message = line[-220:]
            break
    else:
        message = f"OpenVPN timeout after {limit}s."

    if not ok and tail:
        message = tail[-1][-220:]
    startup_done[0] = True
    if not keep_alive or not ok:
        stop_process(process)
        process = None
    return ok, message, process


def setup_policy_routing(interface: str = "tun0", table_id: int = ROUTE_TABLE_BASE) -> None:
    if not sys.platform.startswith("linux"):
        return
    table_str = str(table_id)
    cleanup_policy_routing(interface=interface, table_id=table_id, quiet=True)

    # Set loose reverse-path filtering on the TUN interface so multi-tunnel return packets are never dropped
    try:
        subprocess.run(["sysctl", "-w", f"net.ipv4.conf.{interface}.rp_filter=2"], capture_output=True, timeout=2)
    except Exception:
        pass

    success = False
    for attempt in range(1, 4):
        try:
            subprocess.run(["ip", "route", "add", "default", "dev", interface, "table", table_str], check=True, timeout=2)
            subprocess.run(["ip", "rule", "add", "oif", interface, "table", table_str], check=True, timeout=2)
            print(f"[policy_routing] Enabled policy routing for interface {interface} table {table_str} (attempt {attempt} success)", flush=True)
            success = True
            break
        except Exception as e:
            print(f"[policy_routing] Attempt {attempt} failed to enable policy routing ({interface}/table {table_str}): {e}", flush=True)
            time.sleep(1)

    if not success:
        print(f"[policy_routing] Failed to enable policy routing for {interface} table {table_str} after 3 attempts", flush=True)

def cleanup_policy_routing(interface: str = "tun0", table_id: int = ROUTE_TABLE_BASE, quiet: bool = False) -> None:
    if not sys.platform.startswith("linux"):
        return
    table_str = str(table_id)
    try:
        subprocess.run(["ip", "rule", "del", "oif", interface, "table", table_str], capture_output=True, timeout=2)
        subprocess.run(["ip", "rule", "del", "table", table_str], capture_output=True, timeout=2)
        subprocess.run(["ip", "route", "flush", "table", table_str], capture_output=True, timeout=2)
        if not quiet:
            print(f"[policy_routing] Cleared policy routing table {table_str} ({interface})", flush=True)
    except Exception:
        pass

def cleanup_all_policy_routing() -> None:
    if not sys.platform.startswith("linux"):
        return
    for idx in range(MAX_SLOT_COUNT):
        table_id = ROUTE_TABLE_BASE + idx
        cleanup_policy_routing(interface=f"tun{idx}", table_id=table_id, quiet=True)

def stop_slot_openvpn(slot: Optional[TunnelSlot] = None) -> None:
    target = slot if slot is not None else _ensure_default_slot()
    cleanup_policy_routing(interface=target.tun_dev, table_id=target.route_table)
    stop_process(target.process)
    target.process = None
    target.active_openvpn_node_id = ""
    kill_existing_openvpn_processes(dev=target.tun_dev)

def stop_active_openvpn(slot: Optional[TunnelSlot] = None) -> None:
    stop_slot_openvpn(slot)

def active_openvpn_running(slot: Optional[TunnelSlot] = None) -> bool:
    target = slot if slot is not None else _ensure_default_slot()
    return target.is_running()

def sort_all_nodes(nodes: list[dict[str, Any]]) -> list[dict[str, Any]]:
    available_nodes = sorted(
        [n for n in nodes if n.get("probe_status") == "available" or n.get("active")],
        key=lambda n: (parse_int(n.get("latency_ms")) or 999999, -parse_int(n.get("score")))
    )
    untested_nodes = sorted(
        [n for n in nodes if n.get("probe_status") == "not_checked" and not n.get("active")],
        key=lambda n: (-parse_int(n.get("score")), parse_int(n.get("ping")))
    )
    unavailable_nodes = sorted(
        [n for n in nodes if n.get("probe_status") == "unavailable" and not n.get("active")],
        key=lambda n: (-parse_int(n.get("score")), -float(n.get("probed_at", 0)))
    )
    return available_nodes + untested_nodes + unavailable_nodes

def normalize_location_value(value: Any) -> str:
    return re.sub(r"\s+", " ", str(value or "").strip()).casefold()

def get_location_lock(slot: Optional[TunnelSlot] = None) -> dict[str, Any]:
    target = slot if slot is not None else _ensure_default_slot()
    country = str(target.location_lock_country or "")
    country_short = str(target.location_lock_country_short or "")
    label = str(country or country_short or target.location_lock_label or "").strip()
    return {
        "enabled": bool(target.location_lock_enabled),
        "country": country,
        "country_short": country_short,
        "location": "",
        "label": label,
    }

def location_lock_label_for_node(node: dict[str, Any]) -> str:
    label = str(node.get("country") or node.get("country_short") or "").strip()
    if not label:
        loc = str(node.get("location") or "").strip()
        if loc:
            label = loc.split()[0]
    return label

def set_location_lock_from_node(node: dict[str, Any], slot: Optional[TunnelSlot] = None) -> None:
    target = slot if slot is not None else _ensure_default_slot()
    label = location_lock_label_for_node(node)
    new_country = str(node.get("country") or "")
    new_country_short = str(node.get("country_short") or "")
    old_lock = get_location_lock(target)
    country_changed = (
        normalize_location_value(old_lock.get("country_short")) != normalize_location_value(new_country_short)
        or normalize_location_value(old_lock.get("country")) != normalize_location_value(new_country)
    )
    updates: dict[str, Any] = {
        "location_lock_enabled": True,
        "location_lock_country": new_country,
        "location_lock_country_short": new_country_short,
        "location_lock_location": "",
        "location_lock_label": label,
        "last_check_message": f"已锁定自动切换国家: {label or '当前节点国家'}",
    }
    if country_changed:
        updates["sort_priority_enabled"] = False
        updates["sort_priority_locations"] = []
        updates["sort_priority_asns"] = []
    set_slot_state(target, **updates)

def clear_location_lock(slot: Optional[TunnelSlot] = None) -> None:
    target = slot if slot is not None else _ensure_default_slot()
    set_slot_state(
        target,
        location_lock_enabled=False,
        location_lock_country="",
        location_lock_country_short="",
        location_lock_location="",
        location_lock_label="",
        sort_priority_enabled=False,
        sort_priority_locations=[],
        sort_priority_asns=[],
        last_check_message="已取消自动切换国家锁定",
    )

def node_matches_location_lock(node: dict[str, Any], location_lock: Optional[dict[str, Any]] = None, strict_location: bool = True) -> bool:
    location_lock = location_lock or get_location_lock()
    if not location_lock.get("enabled"):
        return True

    lock_country_short = normalize_location_value(location_lock.get("country_short"))
    node_country_short = normalize_location_value(node.get("country_short"))
    if lock_country_short and node_country_short:
        return lock_country_short == node_country_short

    lock_country = normalize_location_value(location_lock.get("country"))
    node_country = normalize_location_value(node.get("country"))
    if lock_country and node_country:
        return lock_country == node_country

    return False

def get_residential_ip_lock(slot: Optional[TunnelSlot] = None) -> bool:
    target = slot if slot is not None else _ensure_default_slot()
    return bool(target.residential_ip_lock_enabled)

def set_residential_ip_lock(enabled: bool, slot: Optional[TunnelSlot] = None) -> None:
    target = slot if slot is not None else _ensure_default_slot()
    set_slot_state(
        target,
        residential_ip_lock_enabled=enabled,
        last_check_message="已锁定自动切换为住宅 IP 节点" if enabled else "已取消住宅 IP 自动切换锁定",
    )

def is_residential_ip_node(node: dict[str, Any]) -> bool:
    return normalize_location_value(node.get("ip_type")) == "residential"

def node_matches_residential_ip_lock(node: dict[str, Any], enabled: Optional[bool] = None, strict_ip_type: bool = True) -> bool:
    if enabled is None:
        enabled = get_residential_ip_lock()
    if not enabled:
        return True

    ip_type = normalize_location_value(node.get("ip_type"))
    if ip_type:
        return ip_type == "residential"

    return not strict_ip_type

def is_target_us_node(node: dict[str, Any]) -> bool:
    return normalize_location_value(node.get("country_short")) == normalize_location_value(US_RESIDENTIAL_COUNTRY_SHORT)

def is_available_target_us_residential_node(node: dict[str, Any]) -> bool:
    return (
        is_target_us_node(node)
        and is_residential_ip_node(node)
        and node.get("probe_status") == "available"
    )

def count_available_target_us_residential_nodes(nodes: list[dict[str, Any]]) -> int:
    return len([n for n in nodes if is_available_target_us_residential_node(n)])

def merge_fetched_candidate(existing: Optional[dict[str, Any]], candidate: dict[str, Any]) -> dict[str, Any]:
    if not existing:
        return candidate

    merged = candidate.copy()
    for key in (
        "owner",
        "asn",
        "as_name",
        "location",
        "ip_type",
        "quality",
        "latency_ms",
        "probe_status",
        "probe_message",
        "probed_at",
        "active",
    ):
        if existing.get(key) not in (None, ""):
            merged[key] = existing[key]
    return merged

def merge_and_save_candidates(candidates: list[dict[str, Any]]) -> list[dict[str, Any]]:
    with lock:
        current_nodes = read_json(NODES_FILE, [])
        existing_by_id = {n.get("id"): n for n in current_nodes if n.get("id")}
        all_active_ids = get_all_active_node_ids()

        merged: list[dict[str, Any]] = []
        seen_ids: set[str] = set()

        for aid in all_active_ids:
            active_node = existing_by_id.get(aid)
            if active_node and aid not in seen_ids:
                merged.append(active_node)
                seen_ids.add(aid)

        for cand in candidates:
            if cand["id"] not in seen_ids:
                merged.append(merge_fetched_candidate(existing_by_id.get(cand["id"]), cand))
                seen_ids.add(cand["id"])

        if len(merged) > 1000:
            merged = merged[:1000]

        CONFIG_DIR.mkdir(exist_ok=True, parents=True)
        keep_config_names: set[str] = set()
        for n in merged:
            config_path = Path(n["config_file"])
            keep_config_names.add(config_path.name)
            cfg_text = n.pop("config_text", None)
            if cfg_text and not config_path.exists():
                try:
                    config_path.write_text(sanitize_openvpn_config_text(cfg_text), encoding="utf-8")
                except Exception:
                    pass
            elif config_path.exists():
                ensure_openvpn_config_compatible(config_path)

        try:
            for existing_cfg in CONFIG_DIR.glob("*.ovpn"):
                if existing_cfg.name not in keep_config_names:
                    existing_cfg.unlink()
        except Exception:
            pass

        write_json(NODES_FILE, merged)
        release_memory()
        return merged

def extract_node_location_key(node: dict[str, Any]) -> str:
    loc = str(node.get("location") or "").strip()
    if not loc:
        return "未知位置"
    parts = loc.split()
    if len(parts) >= 2:
        return parts[1]
    return parts[0]

def extract_node_asn_key(node: dict[str, Any]) -> str:
    asn = str(node.get("asn") or "").strip()
    if asn:
        return asn
    as_name = str(node.get("as_name") or "").strip()
    if as_name:
        return as_name
    return "未知 ASN"

def get_sort_priority_config(state: Optional[dict[str, Any]] = None, slot: Optional[TunnelSlot] = None) -> dict[str, Any]:
    if state is not None:
        st = state
    else:
        target = slot if slot is not None else _ensure_default_slot()
        st = {
            "anti_disconnect_enabled": target.anti_disconnect_enabled,
            "location_lock_enabled": target.location_lock_enabled,
            "sort_priority_enabled": target.sort_priority_enabled,
            "sort_priority_mode": target.sort_priority_mode,
            "sort_priority_locations": list(target.sort_priority_locations),
            "sort_priority_asns": list(target.sort_priority_asns),
        }
    anti_enabled = st.get("anti_disconnect_enabled", True) is not False
    loc_enabled = bool(st.get("location_lock_enabled"))
    enabled = bool(st.get("sort_priority_enabled")) and anti_enabled and loc_enabled
    mode = str(st.get("sort_priority_mode") or "location")
    if mode not in ("location", "asn"):
        mode = "location"
    locations = [str(x) for x in (st.get("sort_priority_locations") or []) if str(x).strip()]
    asns = [str(x) for x in (st.get("sort_priority_asns") or []) if str(x).strip()]
    return {
        "enabled": enabled,
        "mode": mode,
        "locations": locations,
        "asns": asns,
    }

def node_priority_rank(node: dict[str, Any], sort_cfg: Optional[dict[str, Any]] = None) -> int:
    cfg = sort_cfg if sort_cfg is not None else get_sort_priority_config()
    if not cfg.get("enabled"):
        return 0
    if cfg.get("mode") == "asn":
        order = cfg.get("asns") or []
        key = extract_node_asn_key(node)
    else:
        order = cfg.get("locations") or []
        key = extract_node_location_key(node)
    try:
        return order.index(key)
    except ValueError:
        return len(order)

def enrich_nodes_for_location_lock(location_lock: dict[str, Any]) -> list[dict[str, Any]]:
    with lock:
        nodes = read_json(NODES_FILE, [])
        matching = [
            n for n in nodes
            if node_matches_location_lock(n, location_lock, strict_location=False)
        ]
        to_enrich = [
            dict(n) for n in matching
            if not str(n.get("location") or "").strip() or not str(n.get("asn") or "").strip()
        ]

    if to_enrich:
        vpn_utils.enrich_ip_info(to_enrich)
        enriched_by_id = {n["id"]: n for n in to_enrich if n.get("id")}
        with lock:
            nodes = read_json(NODES_FILE, [])
            changed = False
            for n in nodes:
                src = enriched_by_id.get(n.get("id"))
                if src:
                    for k in ("owner", "asn", "as_name", "location", "ip_type", "quality"):
                        if src.get(k) not in (None, ""):
                            n[k] = src[k]
                            changed = True
            if changed:
                write_json(NODES_FILE, nodes)
            matching = [
                n for n in nodes
                if node_matches_location_lock(n, location_lock, strict_location=False)
            ]
    return matching

def scan_location_sort_priority(slot: Optional[TunnelSlot] = None) -> dict[str, Any]:
    target = slot if slot is not None else _ensure_default_slot()
    if target.anti_disconnect_enabled is False:
        raise ValueError("请先开启防失联保护后再使用排序优先")
    location_lock = get_location_lock(target)
    if not location_lock.get("enabled"):
        raise ValueError("请先锁定国家后再配置排序优先")

    matching = enrich_nodes_for_location_lock(location_lock)
    loc_counts: dict[str, int] = {}
    asn_counts: dict[str, int] = {}
    for n in matching:
        loc_key = extract_node_location_key(n)
        asn_key = extract_node_asn_key(n)
        loc_counts[loc_key] = loc_counts.get(loc_key, 0) + 1
        asn_counts[asn_key] = asn_counts.get(asn_key, 0) + 1

    default_locations = [
        {"name": k, "count": v}
        for k, v in sorted(loc_counts.items(), key=lambda kv: (-kv[1], kv[0]))
    ]
    default_asns = [
        {"name": k, "count": v}
        for k, v in sorted(asn_counts.items(), key=lambda kv: (-kv[1], kv[0]))
    ]

    def merge_saved_order(default_items: list[dict[str, Any]], saved_order: list[str]) -> list[dict[str, Any]]:
        if not saved_order:
            return default_items
        by_name = {item["name"]: item for item in default_items}
        result: list[dict[str, Any]] = []
        seen: set[str] = set()
        for name in saved_order:
            if name in by_name and name not in seen:
                result.append(by_name[name])
                seen.add(name)
        for item in default_items:
            if item["name"] not in seen:
                result.append(item)
                seen.add(item["name"])
        return result

    saved_locs = [str(x) for x in (target.sort_priority_locations or [])]
    saved_asns = [str(x) for x in (target.sort_priority_asns or [])]
    mode = str(target.sort_priority_mode or "location")
    if mode not in ("location", "asn"):
        mode = "location"

    return {
        "ok": True,
        "country_label": location_lock.get("label") or location_lock.get("country") or "当前国家",
        "total_nodes": len(matching),
        "enabled": bool(target.sort_priority_enabled),
        "mode": mode,
        "locations": merge_saved_order(default_locations, saved_locs),
        "asns": merge_saved_order(default_asns, saved_asns),
        "default_locations": default_locations,
        "default_asns": default_asns,
    }

def find_auto_switch_candidates(
    nodes: list[dict[str, Any]],
    location_lock: dict[str, Any],
    residential_ip_lock: bool,
    slot: Optional[TunnelSlot] = None,
) -> tuple[list[dict[str, Any]], bool]:
    target = slot if slot is not None else _ensure_default_slot()
    sort_cfg = get_sort_priority_config(slot=target)
    used_ids = get_all_active_node_ids()
    candidates = [
        n for n in nodes
        if n.get("probe_status") == "available"
        and n.get("id") not in used_ids
        and node_matches_residential_ip_lock(n, residential_ip_lock, strict_ip_type=True)
        and node_matches_location_lock(n, location_lock, strict_location=False)
    ]
    candidates.sort(key=lambda n: (node_priority_rank(n, sort_cfg), parse_int(n.get("latency_ms")) or 999999, -parse_int(n.get("score"))))
    return candidates, False

def schedule_auto_replenish(reason: str = "") -> bool:
    global auto_replenish_in_progress, last_auto_replenish_at
    now = time.time()
    with auto_replenish_lock:
        if auto_replenish_in_progress:
            print("[自动切换] 已有后台节点补齐任务在运行，跳过重复拉取", flush=True)
            return False
        if now - last_auto_replenish_at < AUTO_REPLENISH_COOLDOWN_SECONDS:
            print("[自动切换] 后台节点补齐处于冷却期，跳过重复拉取", flush=True)
            return False
        auto_replenish_in_progress = True
        last_auto_replenish_at = now

    def bg_fetch_and_switch() -> None:
        global auto_replenish_in_progress
        try:
            maintain_valid_nodes(force=False)
            auto_switch_node()
        except Exception as e:
            print(f"[自动切换后台补齐] 获取并测试节点失败: {e}", flush=True)
        finally:
            with auto_replenish_lock:
                auto_replenish_in_progress = False

    threading.Thread(target=bg_fetch_and_switch, daemon=True).start()
    return True

active_test_indexes = set()
test_indexes_lock = threading.Lock()

def get_free_test_index() -> int:
    with test_indexes_lock:
        for idx in range(TEST_TUN_START, TEST_TUN_END):
            if idx not in active_test_indexes:
                active_test_indexes.add(idx)
                return idx
        return TEST_TUN_END - 1

def release_test_index(idx: int) -> None:
    with test_indexes_lock:
        active_test_indexes.discard(idx)

def _probe_single_node_latency(h: str, p: int, fallback_ping: int, proto: str, result_box: list[int]) -> None:
    try:
        result_box[0] = vpn_utils.ping_latency_ms(h, p, fallback_ping, proto=proto)
    except Exception:
        result_box[0] = fallback_ping if fallback_ping > 0 else 0

def test_node_by_id(node_id: str) -> dict[str, Any]:
    with lock:
        nodes = read_json(NODES_FILE, [])
        node = next((item for item in nodes if item.get("id") == node_id), None)
        if not node:
            raise ValueError(f"Node not found: {node_id}")
        config_file = str(node["config_file"])
        config_text = get_node_config_text(node)
        h = str(node.get("remote_host") or node.get("ip"))
        p = parse_int(node.get("remote_port"))
        fallback_ping = parse_int(node.get("ping"))
        proto = str(node.get("proto") or ("tcp" if vpn_utils.is_config_tcp(config_text) else "udp")).lower()

    try:
        ensure_node_config_file({"config_file": config_file, "config_text": config_text})
    except Exception as e:
        raise RuntimeError(f"Failed to write temp config file: {e}")

    lat_box = [0]
    lat_thread = threading.Thread(target=_probe_single_node_latency, args=(h, p, fallback_ping, proto, lat_box), daemon=True)
    lat_thread.start()

    idx = get_free_test_index()
    try:
        ok, message, _ = run_openvpn_until_ready(config_file, keep_alive=False, route_nopull=True, timeout=12, dev=f"tun{idx}")
    finally:
        release_test_index(idx)

    lat_thread.join(timeout=1.5)
    latency = lat_box[0]

    temp_node = {
        "id": node_id,
        "ip": h,
        "remote_host": h,
        "remote_port": p,
        "owner": "",
        "asn": "",
        "as_name": "",
        "location": "",
        "ip_type": "",
        "quality": "",
    }
    if ok:
        vpn_utils.enrich_ip_info([temp_node])

    with lock:
        nodes = read_json(NODES_FILE, [])
        node = next((item for item in nodes if item.get("id") == node_id), None)
        if node:
            node["latency_ms"] = latency
            node["probe_status"] = "available" if ok else "unavailable"
            node["probe_message"] = message
            node["probed_at"] = time.time()
            if ok:
                node["owner"] = temp_node["owner"]
                node["asn"] = temp_node["asn"]
                node["as_name"] = temp_node["as_name"]
                node["location"] = temp_node["location"]
                node["ip_type"] = temp_node["ip_type"]
                node["quality"] = temp_node["quality"]
            
            sorted_nodes = sort_all_nodes(nodes)
            write_json(NODES_FILE, sorted_nodes)
            res = next((item for item in sorted_nodes if item.get("id") == node_id), node)
            return res
        else:
            return {}

def test_multiple_nodes(node_ids: list[str]) -> list[dict[str, Any]]:
    with lock:
        nodes = read_json(NODES_FILE, [])
        to_test = [n for n in nodes if n.get("id") in node_ids]
        
    def test_worker(args: tuple[int, dict[str, Any]]) -> dict[str, Any]:
        idx, n_info = args
        node_id = n_info["id"]
        config_file = n_info["config_file"]
        config_text = get_node_config_text(n_info)
        h = str(n_info.get("remote_host") or n_info.get("ip"))
        p = parse_int(n_info.get("remote_port"))
        fallback_ping = parse_int(n_info.get("ping"))
        proto = str(n_info.get("proto") or ("tcp" if vpn_utils.is_config_tcp(config_text) else "udp")).lower()

        try:
            ensure_node_config_file({"config_file": config_file, "config_text": config_text})
        except Exception:
            pass

        lat_box = [0]
        lat_thread = threading.Thread(target=_probe_single_node_latency, args=(h, p, fallback_ping, proto, lat_box), daemon=True)
        lat_thread.start()

        test_idx = get_free_test_index()
        try:
            dev_name = f"tun{test_idx}"
            ok, message, _ = run_openvpn_until_ready(config_file, keep_alive=False, route_nopull=True, timeout=12, dev=dev_name)
        finally:
            release_test_index(test_idx)

        lat_thread.join(timeout=1.5)
        latency = lat_box[0]
            
        return {
            "id": node_id,
            "ip": n_info.get("ip"),
            "remote_host": h,
            "latency_ms": latency,
            "probe_status": "available" if ok else "unavailable",
            "probe_message": message,
            "probed_at": time.time(),
            "owner": "",
            "asn": "",
            "as_name": "",
            "location": "",
            "ip_type": "",
            "quality": "",
        }

    updated_nodes_map = {}
    worker_count = min(NODE_TEST_CONCURRENCY, max(1, len(to_test)))
    with concurrent.futures.ThreadPoolExecutor(max_workers=worker_count) as executor:
        futures = {executor.submit(test_worker, (idx, n)): n["id"] for idx, n in enumerate(to_test)}
        for future in concurrent.futures.as_completed(futures):
            nid = futures[future]
            try:
                res = future.result()
                updated_nodes_map[nid] = res
            except Exception as e:
                updated_nodes_map[nid] = {
                    "id": nid,
                    "probe_status": "unavailable",
                    "probe_message": f"Test exception: {e}",
                    "latency_ms": 0
                }

    ok_nodes = [res for res in updated_nodes_map.values() if res.get("probe_status") == "available"]
    if ok_nodes:
        vpn_utils.enrich_ip_info(ok_nodes)
                
    with lock:
        current_nodes = read_json(NODES_FILE, [])
        for n in current_nodes:
            nid = n.get("id")
            if nid in updated_nodes_map:
                res = updated_nodes_map[nid]
                for k in ("latency_ms", "probe_status", "probe_message", "probed_at", "owner", "asn", "as_name", "location", "ip_type", "quality"):
                    if k in res:
                        n[k] = res[k]
        sorted_nodes = sort_all_nodes(current_nodes)
        write_json(NODES_FILE, sorted_nodes)
        
    release_memory()
    return list(updated_nodes_map.values())

def try_connect_and_verify(node_id: str, slot: Optional[TunnelSlot] = None) -> bool:
    target = slot if slot is not None else _ensure_default_slot()
    if target.deleted:
        return False
    try:
        msg = connect_node(node_id, update_location_lock=False, slot_id=target.id)
        if "Already connecting" in msg:
            return False
        time.sleep(1)
        res = check_proxy_health(port=target.port, tun_dev=target.tun_dev)
        if res.get("ok"):
            print(f"[防失联:{target.name}] 节点 {node_id} 成功连接且代理出口检测通过 (IP: {res.get('ip')}, 延迟: {res.get('latency_ms')} ms)", flush=True)
            return True
        else:
            err = res.get("error", "出口测试失败")
            print(f"[防失联:{target.name}] 节点 {node_id} OpenVPN 连通但本地代理连通性测试未通过: {err}，断开并测试下一个", flush=True)
            with lock:
                nodes = read_json(NODES_FILE, [])
                for n in nodes:
                    if n.get("id") == node_id:
                        n["probe_status"] = "unavailable"
                        n["probe_message"] = f"代理测试未通过: {err}"
                        if target.is_default:
                            n["active"] = False
                write_json(NODES_FILE, nodes)
            stop_slot_openvpn(target)
            return False
    except Exception as exc:
        print(f"[防失联:{target.name}] 连接节点 {node_id} 发生异常: {exc}", flush=True)
        stop_slot_openvpn(target)
        return False

def try_recover_original_lock(slot: Optional[TunnelSlot] = None) -> bool:
    target_slot = slot if slot is not None else _ensure_default_slot()
    if target_slot.deleted or not target_slot.degraded_failover_active or target_slot.manual_disconnected:
        return False

    location_lock = get_location_lock(target_slot)
    residential_ip_lock = get_residential_ip_lock(target_slot)
    if not location_lock.get("enabled") and not residential_ip_lock:
        set_slot_state(target_slot, degraded_failover_active=False, degraded_failover_reason="")
        return False

    with lock:
        nodes = read_json(NODES_FILE, [])
        cands, _ = find_auto_switch_candidates(nodes, location_lock, residential_ip_lock, slot=target_slot)

    if cands:
        target = cands[0]
        if target.get("id") == target_slot.active_openvpn_node_id:
            set_slot_state(target_slot, degraded_failover_active=False, degraded_failover_reason="")
            return True
        print(f"[防失联平滑回切:{target_slot.name}] 发现原锁定条件的优质节点已恢复: {target['id']}，正在自动回切...", flush=True)
        if try_connect_and_verify(target["id"], slot=target_slot):
            set_slot_state(target_slot, degraded_failover_active=False, degraded_failover_reason="")
            log_to_json("INFO", "Failover", f"[{target_slot.name}] 防失联回切成功: 已自动恢复至锁定节点 {target['id']}")
            return True
    return False

def trigger_anti_disconnect_failover(reason: str = "", slot: Optional[TunnelSlot] = None) -> None:
    target_slot = slot if slot is not None else _ensure_default_slot()
    if target_slot.deleted:
        return
    if target_slot.manual_disconnected:
        print(f"[防失联:{target_slot.name}] 用户手动已断开，忽略触发 ({reason})", flush=True)
        return
    if not target_slot.anti_disconnect_enabled:
        print(f"[防失联:{target_slot.name}] 防失联策略已禁用，忽略触发 ({reason})", flush=True)
        return

    with target_slot.anti_disconnect_lock:
        if target_slot.anti_disconnect_in_progress:
            print(f"[防失联:{target_slot.name}] 已有防失联任务在执行中，跳过重复触发 ({reason})", flush=True)
            return
        target_slot.anti_disconnect_in_progress = True

    def failover_worker() -> None:
        try:
            run_anti_disconnect_engine(reason, slot=target_slot)
        except Exception as e:
            print(f"[防失联:{target_slot.name}] 执行出现未捕获异常: {e}", flush=True)
            log_to_json("ERROR", "Failover", f"[{target_slot.name}] 防失联执行异常: {e}")
        finally:
            with target_slot.anti_disconnect_lock:
                target_slot.anti_disconnect_in_progress = False

    threading.Thread(target=failover_worker, daemon=True).start()

def run_anti_disconnect_engine(reason: str = "", slot: Optional[TunnelSlot] = None) -> None:
    target_slot = slot if slot is not None else _ensure_default_slot()
    tag = f"防失联:{target_slot.name}"
    print(f"[{tag}] 触发防失联守护引擎 (原因: {reason})", flush=True)
    log_to_json("INFO", "Failover", f"[{target_slot.name}] 触发防失联引擎: {reason}")
    attempt_round = 0

    while True:
        attempt_round += 1
        if target_slot.deleted:
            print(f"[{tag}] 该本地节点已被删除，停止防失联引擎", flush=True)
            break
        if target_slot.manual_disconnected:
            print(f"[{tag}] 当前处于手动断开状态，停止自动重连", flush=True)
            set_slot_state(target_slot, last_check_message="已手动断开，防失联重连已暂停")
            break
        if not target_slot.anti_disconnect_enabled:
            print(f"[{tag}] 防失联策略已关闭", flush=True)
            break

        location_lock = get_location_lock(target_slot)
        residential_ip_lock = get_residential_ip_lock(target_slot)
        loc_enabled = location_lock.get("enabled", False)
        res_enabled = residential_ip_lock
        loc_label = location_lock.get("label") or location_lock.get("country") or "当前地区"

        print(f"[{tag}] >>> 开始第 {attempt_round} 轮测试与重连 (锁定地区: {loc_label if loc_enabled else '未开启'}, 固定住宅: {res_enabled}) <<<", flush=True)

        # -----------------------------------------------------------------
        # STAGE 1: 测试本地现有列表中符合【锁定地区 + 锁定住宅】的节点，有效就连接
        # -----------------------------------------------------------------
        set_slot_state(target_slot, last_check_message="[防失联] 阶段1: 正在测试本地列表中符合锁定条件的节点...")

        with lock:
            nodes = read_json(NODES_FILE, [])
            avail_cands, relaxed_loc = find_auto_switch_candidates(nodes, location_lock, residential_ip_lock, slot=target_slot)
            # If slot has a preferred_node_id matching current locks and not used by another slot, try it first
            if attempt_round == 1 and target_slot.preferred_node_id:
                pref_idx = next((i for i, n in enumerate(avail_cands) if n.get("id") == target_slot.preferred_node_id), -1)
                if pref_idx > 0:
                    avail_cands.insert(0, avail_cands.pop(pref_idx))

        connected = False
        for cand in avail_cands:
            if target_slot.deleted or target_slot.manual_disconnected:
                return
            print(f"[{tag} 阶段1.1] 尝试连接本地已就绪候选节点: {cand['id']}", flush=True)
            if try_connect_and_verify(cand["id"], slot=target_slot):
                connected = True
                set_slot_state(target_slot, degraded_failover_active=False, degraded_failover_reason="")
                log_to_json("INFO", "Failover", f"[{target_slot.name}] 防失联成功: 已连接本地就绪节点 {cand['id']}")
                break

        if connected:
            break

        if loc_enabled or res_enabled:
            sort_cfg = get_sort_priority_config(slot=target_slot)
            used_ids = get_all_active_node_ids()
            with lock:
                nodes = read_json(NODES_FILE, [])
                local_to_test = [
                    n for n in nodes
                    if n.get("id") not in used_ids
                    and n.get("probe_status") != "available"
                    and node_matches_location_lock(n, location_lock, strict_location=False)
                ]
                if res_enabled:
                    local_to_test = [
                        n for n in local_to_test
                        if node_matches_residential_ip_lock(n, res_enabled, strict_ip_type=False)
                    ]
                local_to_test.sort(key=lambda n: (node_priority_rank(n, sort_cfg), 0 if n.get("probe_status") == "not_checked" else 1, float(n.get("probed_at") or 0), -parse_int(n.get("score")), parse_int(n.get("ping"))))
                batch_ids = [n["id"] for n in local_to_test[:15]]

            if batch_ids:
                print(f"[{tag} 阶段1.2] 本地并发测试 {len(batch_ids)} 个匹配地区/住宅潜力的节点: {batch_ids[:5]}...", flush=True)
                set_slot_state(target_slot, last_check_message=f"[防失联] 阶段1: 正在并发测试本地 {len(batch_ids)} 个候选节点...")
                test_multiple_nodes(batch_ids)

                with lock:
                    nodes = read_json(NODES_FILE, [])
                    tested_cands, _ = find_auto_switch_candidates(nodes, location_lock, residential_ip_lock, slot=target_slot)

                for cand in tested_cands:
                    if target_slot.deleted or target_slot.manual_disconnected:
                        return
                    print(f"[{tag} 阶段1.2] 尝试连接刚测活的候选节点: {cand['id']}", flush=True)
                    if try_connect_and_verify(cand["id"], slot=target_slot):
                        connected = True
                        set_slot_state(target_slot, degraded_failover_active=False, degraded_failover_reason="")
                        log_to_json("INFO", "Failover", f"[{target_slot.name}] 防失联成功: 已连接本地新测活节点 {cand['id']}")
                        break

        if connected:
            break

        # -----------------------------------------------------------------
        # STAGE 2: 无效就更新节点再测试连接 (锁定地区/锁定住宅)
        # -----------------------------------------------------------------
        print(f"[{tag}] 阶段1本地节点未测出可用，进入阶段2: 在线更新节点并针对锁定条件测试...", flush=True)
        set_slot_state(target_slot, last_check_message="[防失联] 阶段2: 正在从官方 API 拉取最新节点并定向测试...")

        fetched = False
        try:
            candidates = fetch_candidates()
            if candidates:
                merge_and_save_candidates(candidates)
                fetched = True
        except Exception as exc:
            print(f"[{tag} 阶段2] 在线拉取节点失败: {exc}", flush=True)
            vpn_utils.check_and_fix_dns()

        if fetched:
            sort_cfg = get_sort_priority_config(slot=target_slot)
            if sort_cfg.get("enabled") and loc_enabled:
                enrich_nodes_for_location_lock(location_lock)
            used_ids = get_all_active_node_ids()
            with lock:
                nodes = read_json(NODES_FILE, [])
                fresh_to_test = [
                    n for n in nodes
                    if n.get("id") not in used_ids
                    and n.get("probe_status") != "available"
                    and node_matches_location_lock(n, location_lock, strict_location=False)
                ]
                if res_enabled:
                    fresh_to_test = [
                        n for n in fresh_to_test
                        if node_matches_residential_ip_lock(n, res_enabled, strict_ip_type=False)
                    ]
                fresh_to_test.sort(key=lambda n: (node_priority_rank(n, sort_cfg), 0 if n.get("probe_status") == "not_checked" else 1, float(n.get("probed_at") or 0), -parse_int(n.get("score")), parse_int(n.get("ping"))))
                batch_ids = [n["id"] for n in fresh_to_test[:20]]

            if batch_ids:
                print(f"[{tag} 阶段2] 针对锁定条件并发测试更新后的 {len(batch_ids)} 个节点: {batch_ids[:5]}...", flush=True)
                set_slot_state(target_slot, last_check_message=f"[防失联] 阶段2: 正在并发测试更新后的 {len(batch_ids)} 个锁定候选节点...")
                test_multiple_nodes(batch_ids)

                with lock:
                    nodes = read_json(NODES_FILE, [])
                    tested_cands, _ = find_auto_switch_candidates(nodes, location_lock, residential_ip_lock, slot=target_slot)

                for cand in tested_cands:
                    if target_slot.deleted or target_slot.manual_disconnected:
                        return
                    print(f"[{tag} 阶段2] 尝试连接更新后测活的候选节点: {cand['id']}", flush=True)
                    if try_connect_and_verify(cand["id"], slot=target_slot):
                        connected = True
                        set_slot_state(target_slot, degraded_failover_active=False, degraded_failover_reason="")
                        log_to_json("INFO", "Failover", f"[{target_slot.name}] 防失联成功: 已连接在线更新后的节点 {cand['id']}")
                        break

        if connected:
            break

        # -----------------------------------------------------------------
        # STAGE 3: 还是没有就放开代理+住宅节点一起测试直到连接上
        # -----------------------------------------------------------------
        print(f"[{tag}] 阶段2更新后依然无可用住宅节点，进入阶段3: 放开代理+住宅节点一起测试...", flush=True)
        log_to_json("WARNING", "Failover", f"[{target_slot.name}] 锁定住宅节点暂不可用，放开住宅限制（机房代理+住宅均可）并发测试")

        # 3.1 保持锁定地区不变，放开住宅限制（机房代理 + 住宅节点均可）
        if loc_enabled or res_enabled:
            set_slot_state(target_slot, last_check_message="[防失联] 阶段3: 锁定住宅暂不可用，正在测试该地区机房代理与住宅节点...")
            with lock:
                nodes = read_json(NODES_FILE, [])
                relaxed_res_cands, _ = find_auto_switch_candidates(nodes, location_lock, residential_ip_lock=False, slot=target_slot)

            for cand in relaxed_res_cands:
                if target_slot.deleted or target_slot.manual_disconnected:
                    return
                print(f"[{tag} 阶段3.1] 尝试连接同地区机房/代理可用节点: {cand['id']}", flush=True)
                if try_connect_and_verify(cand["id"], slot=target_slot):
                    connected = True
                    set_slot_state(
                        target_slot,
                        degraded_failover_active=True,
                        degraded_failover_reason=f"锁定地区住宅节点暂无可用，已降级连接同地区机房代理节点 ({cand['id']}) 以防失联"
                    )
                    log_to_json("INFO", "Failover", f"[{target_slot.name}] 防失联降级成功: 已连接同地区机房代理节点 {cand['id']}")
                    break

            if not connected:
                sort_cfg = get_sort_priority_config(slot=target_slot)
                used_ids = get_all_active_node_ids()
                with lock:
                    nodes = read_json(NODES_FILE, [])
                    loc_untested = [
                        n for n in nodes
                        if n.get("id") not in used_ids
                        and n.get("probe_status") != "available"
                        and node_matches_location_lock(n, location_lock, strict_location=False)
                    ]
                    loc_untested.sort(key=lambda n: (node_priority_rank(n, sort_cfg), 0 if n.get("probe_status") == "not_checked" else 1, float(n.get("probed_at") or 0), -parse_int(n.get("score")), parse_int(n.get("ping"))))
                    batch_ids = [n["id"] for n in loc_untested[:15]]

                if batch_ids:
                    print(f"[{tag} 阶段3.1] 并发测试同地区 {len(batch_ids)} 个普通机房/代理节点...", flush=True)
                    set_slot_state(target_slot, last_check_message=f"[防失联] 阶段3: 正在并发测试同地区 {len(batch_ids)} 个普通节点...")
                    test_multiple_nodes(batch_ids)

                    with lock:
                        nodes = read_json(NODES_FILE, [])
                        relaxed_res_cands, _ = find_auto_switch_candidates(nodes, location_lock, residential_ip_lock=False, slot=target_slot)

                    for cand in relaxed_res_cands:
                        if target_slot.deleted or target_slot.manual_disconnected:
                            return
                        print(f"[{tag} 阶段3.1] 尝试连接新测活的同地区节点: {cand['id']}", flush=True)
                        if try_connect_and_verify(cand["id"], slot=target_slot):
                            connected = True
                            set_slot_state(
                                target_slot,
                                degraded_failover_active=True,
                                degraded_failover_reason=f"锁定地区住宅节点暂无可用，已降级连接同地区节点 ({cand['id']}) 以防失联"
                            )
                            log_to_json("INFO", "Failover", f"[{target_slot.name}] 防失联降级成功: 已连接同地区测活节点 {cand['id']}")
                            break

        if connected:
            break

        # 3.2 该地区也无任何可用节点，放开地区限制，全局测试优质节点（机房代理 + 住宅均可）
        print(f"[{tag}] 该地区全部节点均不可用，进入阶段3.2: 放开地区与住宅限制，全局并发测试...", flush=True)
        set_slot_state(target_slot, last_check_message="[防失联] 阶段3: 正在全局节点池中并发测试（代理+住宅）以防失联...")
        log_to_json("WARNING", "Failover", f"[{target_slot.name}] 该地区无可用节点，放开地区限制进行全局测活")

        used_ids = get_all_active_node_ids()
        with lock:
            nodes = read_json(NODES_FILE, [])
            global_cands = [
                n for n in nodes
                if n.get("probe_status") == "available" and n.get("id") not in used_ids
            ]
            global_cands.sort(key=lambda n: (parse_int(n.get("latency_ms")) or 999999, -parse_int(n.get("score"))))

        for cand in global_cands:
            if target_slot.deleted or target_slot.manual_disconnected:
                return
            print(f"[{tag} 阶段3.2] 尝试连接全局可用备用节点: {cand['id']}", flush=True)
            if try_connect_and_verify(cand["id"], slot=target_slot):
                connected = True
                set_slot_state(
                    target_slot,
                    degraded_failover_active=True,
                    degraded_failover_reason=f"锁定地区节点全部不可用，已全局降级连接优质备用节点 ({cand['id']}) 以防失联"
                )
                log_to_json("INFO", "Failover", f"[{target_slot.name}] 防失联全局降级成功: 已连接备用节点 {cand['id']}")
                break

        if connected:
            break

        # 全局也没有现成的 available 节点，从全局未测试节点中选一批优质节点并发测试
        used_ids = get_all_active_node_ids()
        with lock:
            nodes = read_json(NODES_FILE, [])
            global_untested = [
                n for n in nodes
                if n.get("id") not in used_ids and n.get("probe_status") != "available"
            ]
            global_untested.sort(key=lambda n: (0 if n.get("probe_status") == "not_checked" else 1, float(n.get("probed_at") or 0), -parse_int(n.get("score")), parse_int(n.get("ping"))))
            batch_ids = [n["id"] for n in global_untested[:20]]

        if batch_ids:
            print(f"[{tag} 阶段3.2] 全局并发测试前 {len(batch_ids)} 个高分节点: {batch_ids[:5]}...", flush=True)
            set_slot_state(target_slot, last_check_message=f"[防失联] 阶段3: 正在全局测试 {len(batch_ids)} 个优质节点...")
            test_multiple_nodes(batch_ids)

            used_ids = get_all_active_node_ids()
            with lock:
                nodes = read_json(NODES_FILE, [])
                global_cands = [
                    n for n in nodes
                    if n.get("probe_status") == "available" and n.get("id") not in used_ids
                ]
                global_cands.sort(key=lambda n: (parse_int(n.get("latency_ms")) or 999999, -parse_int(n.get("score"))))

            for cand in global_cands:
                if target_slot.deleted or target_slot.manual_disconnected:
                    return
                print(f"[{tag} 阶段3.2] 尝试连接全局测活节点: {cand['id']}", flush=True)
                if try_connect_and_verify(cand["id"], slot=target_slot):
                    connected = True
                    set_slot_state(
                        target_slot,
                        degraded_failover_active=True,
                        degraded_failover_reason=f"锁定地区节点不可用，已全局降级连接备用节点 ({cand['id']}) 以防失联"
                    )
                    log_to_json("INFO", "Failover", f"[{target_slot.name}] 防失联全局降级成功: 已连接测活节点 {cand['id']}")
                    break

        if connected:
            break

        # -----------------------------------------------------------------
        # STAGE 3.3: 依然没有连接上，持续重试直到连接上
        # -----------------------------------------------------------------
        wait_sec = 10
        print(f"[{tag}] 本轮多阶段探测均未成功建立连接，休眠 {wait_sec} 秒后重新从 API 拉取并重试，直到连接上...", flush=True)
        set_slot_state(target_slot, last_check_message=f"[防失联] 本轮未找到可用节点，{wait_sec} 秒后继续重试直到连接上...")
        time.sleep(wait_sec)

def auto_switch_node(attempt: int = 0, slot: Optional[TunnelSlot] = None) -> None:
    trigger_anti_disconnect_failover("auto_switch_node", slot=slot)

def connect_node(node_id: str, update_location_lock: bool = False, slot_id: Optional[str] = None) -> str:
    slot = get_slot(slot_id, strict=bool(slot_id))
    with slots_lock:
        if slot.is_connecting:
            print(f"[连接:{slot.name}] 正在建立其他连接中，跳过此请求", flush=True)
            return "Already connecting"
        slot.is_connecting = True
        slot.active_openvpn_node_id = node_id
    set_slot_state(
        slot,
        active_openvpn_node_id=node_id,
        is_connecting=True,
        active_node_latency="正在连接",
        last_check_message=f"正在初始化 {slot.name} ({slot.tun_dev}) 连接配置...",
    )

    try:
        log_to_json("INFO", "VPN", f"[{slot.name}] 开始连接节点: {node_id} (端口 {slot.port}, 网卡 {slot.tun_dev})")
        nodes = read_json(NODES_FILE, [])
        node = next((item for item in nodes if item.get("id") == node_id), None)
        if not node:
            raise ValueError(f"Node not found: {node_id}")

        set_slot_state(slot, active_node_latency="清理连接", last_check_message=f"正在关闭与清理 {slot.name} 旧的 VPN 连接及网卡 ({slot.tun_dev})...")
        stop_slot_openvpn(slot)

        set_slot_state(slot, active_node_latency="写入配置", last_check_message="正在写入 OpenVPN 节点配置文件...")
        try:
            config_path = ensure_node_config_file(node)
        except Exception as e:
            raise RuntimeError(f"Failed to write configuration: {e}")

        set_slot_state(slot, active_node_latency="启动核心", last_check_message=f"正在启动 OpenVPN ({slot.tun_dev}) 并建立连接...")
        ok, message, process = run_openvpn_until_ready(str(config_path), keep_alive=True, route_nopull=True, dev=slot.tun_dev, slot=slot)
        if not ok or process is None:
            with lock:
                nodes = read_json(NODES_FILE, [])
                for item in nodes:
                    if item.get("id") == node_id:
                        item["probe_status"] = "unavailable"
                        item["probe_message"] = message
                    if slot.is_default:
                        item["active"] = False
                write_json(NODES_FILE, nodes)
            log_to_json("ERROR", "VPN", f"[{slot.name}] 连接节点 {node_id} 失败: {message}")
            set_slot_state(slot, active_openvpn_node_id="", is_connecting=False, active_node_latency="无活动连接", last_check_message=f"连接失败: {message}")
            raise RuntimeError(message)

        slot.process = process
        slot.active_openvpn_node_id = node_id
        slot.preferred_node_id = node_id

        set_slot_state(slot, active_node_latency="配置路由", last_check_message=f"正在配置策略路由规则 (Table {slot.route_table} -> {slot.tun_dev})...")
        setup_policy_routing(interface=slot.tun_dev, table_id=slot.route_table)

        slot.last_active_ping_time = time.time()
        slot.last_active_latency = 0

        set_slot_state(slot, active_node_latency="测试延迟", last_check_message="正在直连测试代理出口延迟与可用性...")
        try:
            ip = node.get("ip") or node.get("remote_host")
            port = parse_int(node.get("remote_port"))
            fallback = parse_int(node.get("ping"))
            proto = str(node.get("proto") or "")
            latency = vpn_utils.ping_latency_ms(ip, port, fallback, proto=proto)
            if latency > 0:
                slot.last_active_latency = latency
        except Exception:
            pass

        with lock:
            nodes = read_json(NODES_FILE, [])
            default_active_id = _ensure_default_slot().active_openvpn_node_id
            for item in nodes:
                item["active"] = bool(default_active_id and item.get("id") == default_active_id)
                if item.get("id") == node_id:
                    item["probe_status"] = "available"
                    item["probe_message"] = f"Active on {slot.name} ({slot.host}:{slot.port} / {slot.tun_dev})"
            write_json(NODES_FILE, nodes)

        if update_location_lock and get_location_lock(slot).get("enabled"):
            set_location_lock_from_node(node, slot=slot)

        set_slot_state(slot, last_check_message=f"正在测试本地代理端口 {slot.port} 出站联通性与出口 IP...")
        res = check_proxy_health(port=slot.port, tun_dev=slot.tun_dev)
        if res["ok"]:
            set_slot_state(
                slot,
                proxy_ok=True,
                proxy_ip=res["ip"],
                proxy_latency_ms=res["latency_ms"],
                proxy_error=""
            )
        else:
            set_slot_state(
                slot,
                proxy_ok=False,
                proxy_ip="-",
                proxy_latency_ms=0,
                proxy_error=res.get("error", "未知错误")
            )

        latency_str = f"{slot.last_active_latency} ms" if slot.last_active_latency > 0 else "检测超时"
        set_slot_state(
            slot,
            active_openvpn_node_id=node_id,
            preferred_node_id=node_id,
            manual_disconnected=False,
            is_connecting=False,
            last_check_message=f"Connected {node_id}",
            active_node_latency=latency_str,
        )
        log_to_json("INFO", "VPN", f"[{slot.name}] 节点 {node_id} 连接成功，出口网卡 {slot.tun_dev} / 端口 {slot.port} 已启用")
        return f"Connected {node_id}"
    finally:
        with slots_lock:
            slot.is_connecting = False
        if slot.is_default:
            _sync_state_file()

def disconnect_slot(slot_id: Optional[str] = None) -> None:
    slot = get_slot(slot_id, strict=bool(slot_id))
    stop_slot_openvpn(slot)
    if slot.is_default:
        with lock:
            nodes = read_json(NODES_FILE, [])
            for item in nodes:
                item["active"] = False
            write_json(NODES_FILE, nodes)
    slot.last_active_ping_time = 0.0
    slot.last_active_latency = 0
    set_slot_state(
        slot,
        active_openvpn_node_id="",
        is_connecting=False,
        last_check_message="手动断开连接",
        active_node_latency="无活动连接",
        manual_disconnected=True,
        degraded_failover_active=False,
        degraded_failover_reason="",
        proxy_ok=False,
        proxy_ip="-",
        proxy_latency_ms=0,
        proxy_error="已手动断开 VPN 连接",
    )

def maintain_valid_nodes(force: bool = False, slot_id: Optional[str] = None) -> str:
    ensure_dirs()
    target_slot = get_slot(slot_id)
    if not maintain_nodes_lock.acquire(blocking=False):
        msg = "节点维护任务已在运行，跳过重复请求"
        print(f"[维护线程] {msg}", flush=True)
        set_slot_state(target_slot, last_check_message=msg)
        return msg
    need_initial_connect = False
    try:
        if force:
            stop_slot_openvpn(target_slot)
            set_slot_state(target_slot, manual_disconnected=False, is_connecting=True)
            need_initial_connect = True
        else:
            # Detect unexpected OpenVPN exit on any slot that expects to stay connected
            for s in get_all_slots():
                if not s.is_running() and s.active_openvpn_node_id and not s.manual_disconnected and not s.is_connecting:
                    print(f"[维护线程] 检测到 {s.name} OpenVPN 进程已意外退出，准备自动切换节点", flush=True)
                    stop_slot_openvpn(s)
                    auto_switch_node(slot=s)

        if target_slot.is_default and not target_slot.is_running() and not target_slot.manual_disconnected:
            need_initial_connect = True
            set_slot_state(target_slot, is_connecting=True)

        try:
            set_slot_state(target_slot, last_check_message="正在拉取最新的免费 VPN 节点列表...")
            candidates = fetch_candidates()
        except Exception as exc:
            vpn_utils.check_and_fix_dns()
            set_state(last_fetch_at=time.time(), last_fetch_status="error", last_fetch_message=str(exc))
            candidates = []

        if not candidates:
            return "没有拉取到新节点"

        location_lock = get_location_lock(target_slot)
        residential_ip_lock = get_residential_ip_lock(target_slot)
        if location_lock.get("enabled"):
            candidates.sort(
                key=lambda n: (
                    0 if node_matches_location_lock(n, location_lock, strict_location=False) else 1,
                    -parse_int(n.get("score")),
                    parse_int(n.get("ping")),
                )
            )
        if residential_ip_lock:
            candidates.sort(
                key=lambda n: (
                    0 if is_residential_ip_node(n) else 1 if not normalize_location_value(n.get("ip_type")) else 2,
                    -parse_int(n.get("score")),
                    parse_int(n.get("ping")),
                )
            )

        merged = merge_and_save_candidates(candidates)
        del candidates

        used_ids = get_all_active_node_ids()
        with lock:
            current_nodes = read_json(NODES_FILE, [])
            available_us_residential = count_available_target_us_residential_nodes(current_nodes)
            to_test_candidates = [
                n for n in current_nodes
                if n.get("id") not in used_ids and n.get("probe_status") != "available"
            ]
            if location_lock.get("enabled"):
                to_test_candidates = [
                    n for n in to_test_candidates
                    if node_matches_location_lock(n, location_lock, strict_location=False)
                ]
            if residential_ip_lock:
                to_test_candidates = [
                    n for n in to_test_candidates
                    if node_matches_residential_ip_lock(n, residential_ip_lock, strict_ip_type=False)
                ]
            if US_RESIDENTIAL_TARGET > 0 and available_us_residential < US_RESIDENTIAL_TARGET:
                to_test_candidates.sort(
                    key=lambda n: (
                        0 if is_target_us_node(n) else 1,
                        0 if n.get("probe_status") == "not_checked" else 1,
                        0 if not normalize_location_value(n.get("ip_type")) else 1,
                        -parse_int(n.get("score")),
                        parse_int(n.get("ping")),
                    )
                )
            to_test = to_test_candidates[:NODE_TEST_BATCH_SIZE]
            to_test_ids = [n["id"] for n in to_test]

        print(f"[维护线程] 正在检测新获取列表的前 {NODE_TEST_BATCH_SIZE} 个节点: {to_test_ids}", flush=True)
        set_slot_state(target_slot, last_check_message="正在并发检测筛选可用节点，这可能需要 5-30 秒...")
        test_multiple_nodes(to_test_ids)

        if need_initial_connect:
            set_slot_state(target_slot, is_connecting=False)

        with lock:
            merged = read_json(NODES_FILE, [])
        available_candidates = [n for n in merged if n.get("probe_status") == "available"]
        if available_candidates:
            for s in get_all_slots():
                if not s.is_running() and not s.manual_disconnected and not s.is_connecting and s.anti_disconnect_enabled:
                    auto_switch_node(slot=s)

        valid_nodes_count = len(available_candidates)
        tested_count = len(to_test_ids)
        message = f"成功获取 {tested_count} 个待测节点，完成连通性检测（当前可用 {valid_nodes_count} 个）。"
        set_slot_state(
            target_slot,
            last_check_at=time.time(),
            last_check_message=message,
            valid_nodes=valid_nodes_count,
            us_residential_nodes=count_available_target_us_residential_nodes(merged),
        )
        return message
    finally:
        if need_initial_connect and not target_slot.is_running():
            set_slot_state(target_slot, is_connecting=False)
        maintain_nodes_lock.release()
        release_memory()


def collector_loop() -> None:
    while True:
        success = False
        try:
            res = maintain_valid_nodes(force=False)
            if "没有拉取到新节点" not in res:
                success = True
            for s in get_all_slots():
                if s.is_running() and s.active_openvpn_node_id:
                    try_recover_original_lock(slot=s)
        except Exception as exc:
            set_state(last_check_at=time.time(), last_check_message=f"check error: {exc}")

        default_slot = _ensure_default_slot()
        if not default_slot.is_running() and not default_slot.manual_disconnected and not success:
            sleep_time = 30
        else:
            sleep_time = CHECK_INTERVAL_SECONDS

        time.sleep(sleep_time)

LOGIN_HTML = r"""<!DOCTYPE html>
<html lang="zh-CN">
<head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <title>AimiliVPN - 安全登录</title>
  <link href="https://fonts.googleapis.com/css2?family=Outfit:wght@300;400;500;600;700&display=swap" rel="stylesheet">
  <style>
    :root {
      --bg-dark: #090d16;
      --bg-surface: rgba(15, 23, 42, 0.45);
      --border-color: rgba(255, 255, 255, 0.08);
      --text-primary: #f8fafc;
      --text-secondary: #94a3b8;
      --primary: #6366f1;
      --primary-gradient: linear-gradient(135deg, #6366f1 0%, #4f46e5 100%);
      --primary-hover: linear-gradient(135deg, #4f46e5 0%, #3730a3 100%);
      --success: #10b981;
      --danger: #f43f5e;
    }

    body {
      margin: 0;
      padding: 0;
      font-family: 'Outfit', -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
      background-color: var(--bg-dark);
      background-image: 
        radial-gradient(at 0% 0%, rgba(99, 102, 241, 0.15) 0px, transparent 50%),
        radial-gradient(at 100% 0%, rgba(16, 185, 129, 0.08) 0px, transparent 50%);
      height: 100vh;
      display: flex;
      align-items: center;
      justify-content: center;
      overflow: hidden;
    }

    .login-container {
      width: 100%;
      max-width: 400px;
      padding: 24px;
      box-sizing: border-box;
    }

    .login-card {
      background: var(--bg-surface);
      backdrop-filter: blur(16px);
      -webkit-backdrop-filter: blur(16px);
      border: 1px solid var(--border-color);
      border-radius: 20px;
      padding: 40px 32px;
      box-shadow: 0 20px 40px rgba(0, 0, 0, 0.3);
      text-align: center;
      transition: all 0.3s cubic-bezier(0.4, 0, 0.2, 1);
    }

    .brand-logo {
      width: 64px;
      height: 64px;
      background: rgba(99, 102, 241, 0.1);
      border: 1px solid rgba(99, 102, 241, 0.25);
      border-radius: 16px;
      display: flex;
      align-items: center;
      justify-content: center;
      margin: 0 auto 24px auto;
      color: var(--primary);
      position: relative;
    }

    .brand-logo::after {
      content: '';
      position: absolute;
      width: 100%;
      height: 100%;
      border-radius: 16px;
      border: 1px solid var(--success);
      opacity: 0.5;
      animation: ripple 2s infinite ease-out;
    }

    @keyframes ripple {
      0% { transform: scale(1); opacity: 0.5; }
      100% { transform: scale(1.3); opacity: 0; }
    }

    .login-title {
      font-size: 24px;
      font-weight: 700;
      color: var(--text-primary);
      margin: 0 0 8px 0;
      letter-spacing: 0.5px;
    }

    .login-subtitle {
      font-size: 14px;
      color: var(--text-secondary);
      margin: 0 0 32px 0;
    }

    .form-group {
      margin-bottom: 20px;
      text-align: left;
    }

    .form-label {
      display: block;
      font-size: 13px;
      font-weight: 500;
      color: var(--text-secondary);
      margin-bottom: 8px;
      margin-left: 4px;
    }

    .input-wrapper {
      position: relative;
    }

    .input-field {
      width: 100%;
      height: 48px;
      background: rgba(255, 255, 255, 0.03);
      border: 1px solid var(--border-color);
      border-radius: 10px;
      padding: 0 16px;
      box-sizing: border-box;
      color: var(--text-primary);
      font-family: inherit;
      font-size: 15px;
      outline: none;
      transition: all 0.2s ease;
    }

    .input-field:focus {
      border-color: var(--primary);
      box-shadow: 0 0 0 3px rgba(99, 102, 241, 0.2);
      background: rgba(15, 23, 42, 0.6);
    }

    .error-message {
      color: var(--danger);
      font-size: 13px;
      margin-top: 8px;
      min-height: 18px;
      text-align: left;
      margin-left: 4px;
      display: none;
    }

    .login-btn {
      width: 100%;
      height: 48px;
      background: var(--primary-gradient);
      border: none;
      border-radius: 10px;
      color: white;
      font-family: inherit;
      font-size: 15px;
      font-weight: 600;
      cursor: pointer;
      transition: all 0.2s ease;
      display: flex;
      align-items: center;
      justify-content: center;
      gap: 8px;
      box-shadow: 0 4px 12px rgba(99, 102, 241, 0.25);
    }

    .login-btn:hover {
      background: var(--primary-hover);
      transform: translateY(-1px);
      box-shadow: 0 6px 16px rgba(99, 102, 241, 0.35);
    }

    .login-btn:active {
      transform: translateY(1px);
    }

    .login-btn:disabled {
      opacity: 0.6;
      cursor: not-allowed;
      transform: none !important;
    }
  </style>
</head>
<body>
  <div class="login-container">
    <div class="login-card">
      <div class="brand-logo">
        <svg xmlns="http://www.w3.org/2000/svg" width="28" height="28" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2">
          <path stroke-linecap="round" stroke-linejoin="round" d="M12 15v2m-6 4h12a2 2 0 002-2v-6a2 2 0 00-2-2H6a2 2 0 00-2 2v6a2 2 0 002 2zm10-10V7a4 4 0 00-8 0v4h8z" />
        </svg>
      </div>
      <h2 class="login-title">AimiliVPN</h2>
      <p class="login-subtitle">请输入您的管理账号和安全密码以继续</p>
      
      <form id="login_form" onsubmit="handleLogin(event)">
        <div class="form-group">
          <label class="form-label" for="username">管理账号</label>
          <div class="input-wrapper">
            <input type="text" id="username" class="input-field" placeholder="请输入管理账号" required autocomplete="username">
          </div>
        </div>
        <div class="form-group" style="margin-top: 16px;">
          <label class="form-label" for="password">安全密码</label>
          <div class="input-wrapper">
            <input type="password" id="password" class="input-field" placeholder="请输入安全密码" required autocomplete="current-password">
          </div>
          <div id="error_text" class="error-message"></div>
        </div>
        
        <button type="submit" id="submit_btn" class="login-btn">
          <span>登录</span>
        </button>
      </form>
    </div>
  </div>

  <script>
    async function handleLogin(e) {
      e.preventDefault();
      const uname = document.getElementById("username").value;
      const pwd = document.getElementById("password").value;
      const errorText = document.getElementById("error_text");
      const submitBtn = document.getElementById("submit_btn");
      
      errorText.style.display = "none";
      submitBtn.disabled = true;
      submitBtn.querySelector("span").textContent = "正在验证...";
      
      try {
        const controller = new AbortController();
        const timeoutId = setTimeout(() => controller.abort(), 10000);
        const response = await fetch("./api/login", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          credentials: "same-origin",
          cache: "no-store",
          signal: controller.signal,
          body: JSON.stringify({ username: uname, password: pwd })
        });
        clearTimeout(timeoutId);
        
        const data = await response.json().catch(() => ({}));
        if (response.ok && data.ok) {
          const redirectUrl = new URL(data.redirect || "./", window.location.href);
          window.location.replace(redirectUrl.toString());
        } else {
          errorText.textContent = data.error || "账号或密码不正确，请重新输入";
          errorText.style.display = "block";
          submitBtn.disabled = false;
          submitBtn.querySelector("span").textContent = "登录";
        }
      } catch (err) {
        errorText.textContent = err && err.name === "AbortError" ? "登录请求超时，请刷新页面后重试" : "连接服务器失败，请稍后重试";
        errorText.style.display = "block";
        submitBtn.disabled = false;
        submitBtn.querySelector("span").textContent = "登录";
      }
    }
  </script>
</body>
</html>
"""

INDEX_HTML = r"""<!doctype html>
<html lang="zh-CN">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>AimiliVPN 节点池管理系统</title>
  <style>
    @import url('https://fonts.googleapis.com/css2?family=Outfit:wght@300;400;500;600;700&family=JetBrains+Mono:wght@400;500&display=swap');
    
    :root {
      --bg-dark: #0b0f19;
      --bg-surface: rgba(22, 30, 49, 0.6);
      --bg-surface-hover: rgba(30, 41, 67, 0.85);
      --border-color: rgba(255, 255, 255, 0.08);
      --border-color-hover: rgba(99, 102, 241, 0.35);
      --text-primary: #f3f4f6;
      --text-secondary: #9ca3af;
      --primary: #6366f1;
      --primary-gradient: linear-gradient(135deg, #6366f1 0%, #4f46e5 100%);
      --primary-hover: linear-gradient(135deg, #4f46e5 0%, #3730a3 100%);
      --success: #10b981;
      --success-gradient: linear-gradient(135deg, #34d399 0%, #059669 100%);
      --danger: #f43f5e;
      --danger-gradient: linear-gradient(135deg, #fb7185 0%, #e11d48 100%);
      --warning: #f59e0b;
      --warning-gradient: linear-gradient(135deg, #fbbf24 0%, #d97706 100%);
      --active-row-bg: rgba(16, 185, 129, 0.06);
      --active-row-border: rgba(16, 185, 129, 0.25);
    }

    body {
      margin: 0;
      font-family: 'Outfit', -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
      background-color: var(--bg-dark);
      background-image: 
        radial-gradient(at 0% 0%, rgba(99, 102, 241, 0.15) 0px, transparent 50%),
        radial-gradient(at 100% 0%, rgba(16, 185, 129, 0.08) 0px, transparent 50%),
        radial-gradient(at 50% 100%, rgba(79, 70, 229, 0.05) 0px, transparent 50%);
      background-attachment: fixed;
      color: var(--text-primary);
      min-height: 100vh;
      -webkit-font-smoothing: antialiased;
    }

    .top-shell {
      position: sticky;
      top: 0;
      z-index: 100;
    }

    .slots-topbar {
      padding: 8px 32px;
      background: rgba(8, 12, 22, 0.9);
      backdrop-filter: blur(20px);
      -webkit-backdrop-filter: blur(20px);
      border-bottom: 1px solid rgba(255, 255, 255, 0.06);
      display: flex;
      align-items: center;
      gap: 12px;
    }

    .slots-topbar-label {
      font-size: 12px;
      font-weight: 600;
      color: var(--text-secondary);
      white-space: nowrap;
      display: inline-flex;
      align-items: center;
      gap: 6px;
      flex-shrink: 0;
    }

    .slot-tabs-wrap {
      display: flex;
      align-items: center;
      gap: 8px;
      min-width: 0;
      flex: 1;
    }

    .slot-tabs {
      display: flex;
      align-items: center;
      gap: 8px;
      flex-wrap: nowrap;
      overflow-x: auto;
      scrollbar-width: thin;
      scrollbar-color: rgba(148, 163, 184, 0.25) transparent;
      padding-bottom: 2px;
      min-width: 0;
      scroll-snap-type: inline proximity;
    }

    .slot-tab-item {
      display: inline-flex;
      align-items: center;
      flex: none;
      scroll-snap-align: start;
      border-radius: 9px;
      background: rgba(255, 255, 255, 0.035);
      border: 1px solid rgba(255, 255, 255, 0.08);
      transition: background 0.18s ease, border-color 0.18s ease;
    }

    .slot-tab-item:hover {
      background: rgba(255, 255, 255, 0.07);
      border-color: rgba(99, 102, 241, 0.35);
    }

    .slot-tab-item.is-selected {
      background: rgba(99, 102, 241, 0.16);
      border-color: rgba(129, 140, 248, 0.55);
    }

    .slot-tab {
      position: relative;
      height: 32px;
      padding: 0 12px;
      border: none;
      background: transparent;
      color: var(--text-secondary);
      font-size: 13px;
      font-weight: 600;
      border-radius: 9px;
      display: inline-flex;
      align-items: center;
      gap: 6px;
      white-space: nowrap;
      cursor: pointer;
    }

    .slot-tab:hover {
      background: transparent;
      border: none;
      transform: none;
      color: var(--text-primary);
    }

    .slot-tab[aria-selected="true"] {
      color: #ffffff;
    }

    .slot-tab[aria-selected="true"]::after {
      content: "";
      position: absolute;
      inset: auto 8px 0 8px;
      border-block-end: 3px solid #818cf8;
      border-radius: 2px;
    }

    .slot-dot {
      width: 7px;
      height: 7px;
      border-radius: 50%;
      flex-shrink: 0;
      background: #64748b;
    }

    .slot-dot.is-online {
      background: #10b981;
      box-shadow: 0 0 8px rgba(16, 185, 129, 0.8);
    }

    .slot-dot.is-connecting {
      background: #f59e0b;
      animation: pulse 1.5s infinite;
    }

    .slot-dot.is-error {
      background: #f43f5e;
    }

    .slot-port-tag {
      font-family: 'JetBrains Mono', Consolas, monospace;
      font-size: 11px;
      font-weight: 500;
      color: #a5b4fc;
      background: rgba(99, 102, 241, 0.14);
      padding: 1px 6px;
      border-radius: 5px;
    }

    .slot-delete-btn {
      width: 24px;
      height: 24px;
      margin-right: 4px;
      padding: 0;
      border: none;
      border-radius: 6px;
      background: transparent;
      color: var(--text-secondary);
      font-size: 15px;
      line-height: 1;
      cursor: pointer;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      flex-shrink: 0;
    }

    .slot-delete-btn:hover {
      background: rgba(244, 63, 94, 0.2);
      color: #fb7185;
      border: none;
      transform: none;
    }

    .slot-quick-add-btn {
      height: 32px;
      padding: 0 10px;
      border-radius: 8px;
      border: 1px dashed rgba(56, 189, 248, 0.45);
      background: rgba(14, 165, 233, 0.1);
      color: #7dd3fc;
      font-size: 12px;
      font-weight: 600;
      white-space: nowrap;
      flex-shrink: 0;
    }

    .slot-quick-add-btn:hover {
      background: rgba(14, 165, 233, 0.2);
      border-color: rgba(56, 189, 248, 0.8);
      color: #ffffff;
    }

    /* Native modal dialog (Modern Web Guidance) */
    dialog.native-dialog {
      background: rgba(22, 30, 49, 0.96);
      color: var(--text-primary);
      border: 1px solid rgba(255, 255, 255, 0.12);
      border-radius: 20px;
      width: min(92vw, 460px);
      padding: 28px;
      box-shadow: 0 24px 60px rgba(0, 0, 0, 0.6);
      box-sizing: border-box;
    }

    dialog.native-dialog:modal {
      overscroll-behavior: contain;
    }

    dialog.native-dialog::backdrop {
      background: rgba(9, 13, 22, 0.72);
      backdrop-filter: blur(8px);
      -webkit-backdrop-filter: blur(8px);
      overflow: hidden;
      overscroll-behavior: contain;
    }

    .dialog-title {
      margin: 0;
      font-size: 18px;
      font-weight: 700;
      color: var(--text-primary);
      display: flex;
      align-items: center;
      gap: 8px;
      background: none;
      -webkit-text-fill-color: currentColor;
      letter-spacing: 0;
    }

    .slot-usage-pill {
      display: inline-block;
      margin-top: 4px;
      font-size: 11px;
      font-weight: 600;
      padding: 2px 7px;
      border-radius: 5px;
      background: rgba(56, 189, 248, 0.14);
      color: #7dd3fc;
      border: 1px solid rgba(56, 189, 248, 0.3);
    }

    header {
      padding: 16px 32px;
      background: rgba(11, 15, 25, 0.78);
      backdrop-filter: blur(20px);
      -webkit-backdrop-filter: blur(20px);
      border-bottom: 1px solid var(--border-color);
      display: flex;
      justify-content: space-between;
      gap: 16px;
      align-items: center;
      flex-wrap: wrap;
    }

    .brand {
      display: flex;
      flex-direction: column;
    }

    h1 {
      font-size: 20px;
      font-weight: 700;
      margin: 0;
      background: linear-gradient(135deg, #a5b4fc 0%, #6366f1 100%);
      -webkit-background-clip: text;
      -webkit-text-fill-color: transparent;
      letter-spacing: -0.5px;
      display: flex;
      align-items: center;
      gap: 8px;
    }

    .status {
      font-size: 13px;
      color: var(--text-secondary);
      margin-top: 4px;
      display: flex;
      align-items: center;
      gap: 8px;
    }

    .status-dot {
      width: 8px;
      height: 8px;
      border-radius: 50%;
      background: var(--success);
      box-shadow: 0 0 10px var(--success);
      display: inline-block;
    }

    .btn-group {
      display: flex;
      gap: 10px;
      flex-wrap: wrap;
      align-items: center;
    }

    button {
      height: 38px;
      border: 1px solid var(--border-color);
      border-radius: 8px;
      padding: 0 16px;
      font-weight: 600;
      font-size: 13px;
      cursor: pointer;
      transition: all 0.2s cubic-bezier(0.4, 0, 0.2, 1);
      display: inline-flex;
      align-items: center;
      justify-content: center;
      gap: 6px;
      background: rgba(255, 255, 255, 0.04);
      color: var(--text-primary);
    }

    button:hover {
      background: rgba(255, 255, 255, 0.08);
      border-color: rgba(255, 255, 255, 0.15);
      transform: translateY(-1px);
    }

    .btn-primary {
      background: var(--primary-gradient);
      color: white;
      border: none;
      box-shadow: 0 4px 12px rgba(99, 102, 241, 0.2);
    }

    .btn-primary:hover {
      background: var(--primary-hover);
      box-shadow: 0 6px 16px rgba(99, 102, 241, 0.35);
    }

    .btn-danger {
      background: var(--danger-gradient);
      color: white;
      border: none;
      box-shadow: 0 4px 12px rgba(244, 63, 94, 0.2);
    }

    .btn-danger:hover {
      opacity: 0.95;
      box-shadow: 0 6px 16px rgba(244, 63, 94, 0.35);
    }

    button:disabled {
      opacity: 0.4;
      cursor: not-allowed;
      transform: none !important;
      box-shadow: none !important;
    }

    main {
      padding: 24px 32px;
      max-width: 1400px;
      margin: 0 auto;
    }

    .active-card {
      background: linear-gradient(135deg, rgba(99, 102, 241, 0.12) 0%, rgba(79, 70, 229, 0.04) 100%);
      backdrop-filter: blur(20px);
      -webkit-backdrop-filter: blur(20px);
      border: 1px solid rgba(99, 102, 241, 0.25);
      border-radius: 16px;
      padding: 24px;
      display: flex;
      justify-content: space-between;
      align-items: center;
      gap: 24px;
      box-shadow: 0 8px 32px rgba(99, 102, 241, 0.12);
      transition: all 0.3s ease;
      width: 100%;
      box-sizing: border-box;
    }
    
    .active-card-info {
      display: flex;
      align-items: center;
      gap: 20px;
      flex-wrap: wrap;
    }
    
    .active-card-details {
      display: flex;
      flex-direction: column;
      gap: 6px;
    }
    
    .active-card-title {
      font-size: 14px;
      font-weight: 700;
      text-transform: uppercase;
      letter-spacing: 1px;
      color: #a5b4fc;
      display: flex;
      align-items: center;
      gap: 8px;
    }
    
    .active-card-value {
      font-size: 24px;
      font-weight: 700;
      color: var(--text-primary);
    }
    
    .active-card-meta {
      display: flex;
      gap: 16px;
      font-size: 13px;
      color: var(--text-secondary);
      flex-wrap: wrap;
    }

    .active-card-meta span strong {
      color: var(--text-primary);
    }

    .stats {
      display: grid;
      grid-template-columns: repeat(auto-fit, minmax(220px, 1fr));
      gap: 16px;
      margin-bottom: 24px;
    }

    .stat {
      background: var(--bg-surface);
      backdrop-filter: blur(12px);
      -webkit-backdrop-filter: blur(12px);
      border: 1px solid var(--border-color);
      border-radius: 12px;
      padding: 20px;
      transition: all 0.3s cubic-bezier(0.4, 0, 0.2, 1);
      position: relative;
      overflow: hidden;
      display: flex;
      justify-content: space-between;
      align-items: center;
    }

    .stat:hover {
      background: var(--bg-surface-hover);
      border-color: var(--border-color-hover);
      transform: translateY(-2px);
      box-shadow: 0 8px 24px rgba(99, 102, 241, 0.1);
    }

    .stat-info {
      display: flex;
      flex-direction: column;
    }

    .stat strong {
      font-size: 32px;
      font-weight: 700;
      display: block;
      margin-bottom: 4px;
      background: linear-gradient(135deg, #ffffff 0%, #cbd5e1 100%);
      -webkit-background-clip: text;
      -webkit-text-fill-color: transparent;
    }

    .stat span {
      font-size: 13px;
      color: var(--text-secondary);
      font-weight: 500;
    }

    .stat-icon-wrapper {
      width: 44px;
      height: 44px;
      border-radius: 10px;
      background: rgba(255, 255, 255, 0.04);
      display: flex;
      align-items: center;
      justify-content: center;
      border: 1px solid rgba(255, 255, 255, 0.06);
    }

    .stat-icon {
      width: 22px;
      height: 22px;
      color: var(--primary);
    }

    .stat:nth-child(2) .stat-icon { color: var(--warning); }
    .stat:nth-child(3) .stat-icon { color: var(--success); }

    .ad-section {
      background: var(--bg-surface);
      backdrop-filter: blur(12px);
      -webkit-backdrop-filter: blur(12px);
      border: 1px solid var(--border-color);
      border-radius: 16px;
      padding: 20px;
      margin-bottom: 24px;
    }
    
    .ad-card {
      display: flex;
      flex-direction: column;
      gap: 16px;
    }
    
    .ad-title {
      font-size: 15px;
      font-weight: 700;
      color: var(--text-primary);
      display: flex;
      align-items: center;
      gap: 8px;
    }
    
    .ad-badge {
      background: var(--primary-gradient);
      color: white;
      font-size: 11px;
      padding: 3px 8px;
      border-radius: 6px;
      font-weight: 700;
      text-transform: uppercase;
      box-shadow: 0 2px 6px rgba(99, 102, 241, 0.3);
    }
    
    .ad-links {
      display: grid;
      grid-template-columns: repeat(auto-fit, minmax(280px, 1fr));
      gap: 16px;
    }
    
    .ad-item {
      background: rgba(255, 255, 255, 0.02);
      border: 1px solid rgba(255, 255, 255, 0.04);
      border-radius: 10px;
      padding: 16px;
      display: flex;
      flex-direction: column;
      gap: 12px;
      justify-content: space-between;
      transition: all 0.2s ease;
    }
    
    .ad-item:hover {
      background: rgba(255, 255, 255, 0.04);
      border-color: var(--border-color-hover);
      transform: translateY(-2px);
    }
    
    .ad-tag {
      font-size: 11px;
      font-weight: 700;
      padding: 3px 8px;
      border-radius: 6px;
      width: fit-content;
    }
    
    .tag-normal {
      background: rgba(99, 102, 241, 0.15);
      color: #a5b4fc;
      border: 1px solid rgba(99, 102, 241, 0.2);
    }
    
    .tag-opt {
      background: rgba(245, 158, 11, 0.15);
      color: #fde047;
      border: 1px solid rgba(245, 158, 11, 0.2);
    }
    
    .tag-premium {
      background: rgba(16, 185, 129, 0.15);
      color: #6ee7b7;
      border: 1px solid rgba(16, 185, 129, 0.2);
    }
    
    .ad-desc {
      font-size: 13px;
      color: var(--text-secondary);
      line-height: 1.5;
      flex: 1;
    }
    
    .ad-btn {
      align-self: flex-start;
      text-decoration: none;
      background: rgba(255, 255, 255, 0.06);
      border: 1px solid rgba(255, 255, 255, 0.08);
      color: var(--text-primary);
      font-size: 12px;
      font-weight: 600;
      padding: 6px 14px;
      border-radius: 6px;
      transition: all 0.2s ease;
      text-align: center;
    }
    
    .ad-item:hover .ad-btn {
      background: var(--primary-gradient);
      border-color: transparent;
      color: white;
      box-shadow: 0 4px 10px rgba(99, 102, 241, 0.2);
    }
    
    .ad-footer {
      border-top: 1px dashed rgba(255, 255, 255, 0.08);
      padding-top: 12px;
      font-size: 13px;
      color: var(--text-secondary);
      text-align: center;
    }
    
    .forum-link {
      color: #818cf8;
      font-weight: 700;
      text-decoration: none;
      transition: color 0.2s ease;
    }
    
    .forum-link:hover {
      color: #a5b4fc;
      text-decoration: underline;
    }

    .toolbar {
      background: var(--bg-surface);
      backdrop-filter: blur(12px);
      -webkit-backdrop-filter: blur(12px);
      border: 1px solid var(--border-color);
      border-radius: 12px;
      padding: 16px;
      margin-bottom: 24px;
      display: flex;
      gap: 16px;
      flex-wrap: wrap;
      align-items: center;
    }

    .toolbar select {
      width: 180px;
      height: 42px;
      background: rgba(255, 255, 255, 0.03);
      border: 1px solid var(--border-color);
      border-radius: 8px;
      padding: 0 12px;
      color: var(--text-primary);
      font-family: inherit;
      font-size: 14px;
      outline: none;
      transition: all 0.2s ease;
      cursor: pointer;
    }

    .toolbar select:focus {
      border-color: var(--primary);
      box-shadow: 0 0 0 2px rgba(99, 102, 241, 0.2);
      background: #0f172a;
    }

    .toolbar input {
      flex: 1;
      min-width: 250px;
      height: 42px;
      background: rgba(255, 255, 255, 0.03);
      border: 1px solid var(--border-color);
      border-radius: 8px;
      padding: 0 16px;
      color: var(--text-primary);
      font-family: inherit;
      font-size: 14px;
      transition: all 0.2s ease;
    }

    .toolbar input:focus {
      outline: none;
      border-color: var(--primary);
      box-shadow: 0 0 0 2px rgba(99, 102, 241, 0.2);
      background: rgba(15, 23, 42, 0.8);
    }

    .table-wrapper {
      background: var(--bg-surface);
      backdrop-filter: blur(12px);
      -webkit-backdrop-filter: blur(12px);
      border: 1px solid var(--border-color);
      border-radius: 16px;
      overflow: hidden;
      box-shadow: 0 8px 32px rgba(0, 0, 0, 0.2);
    }

    .table-container {
      overflow-x: auto;
    }

    table {
      width: 100%;
      border-collapse: collapse;
      text-align: left;
      min-width: 1000px;
    }

    th, td {
      padding: 14px 20px;
      border-bottom: 1px solid var(--border-color);
      font-size: 14px;
    }

    th {
      background: rgba(17, 24, 39, 0.4);
      font-size: 12px;
      font-weight: 700;
      text-transform: uppercase;
      letter-spacing: 0.8px;
      color: var(--text-secondary);
    }

    tr {
      transition: background 0.2s ease;
    }

    tr:hover {
      background: rgba(255, 255, 255, 0.015);
    }

    .active-row {
      background: var(--active-row-bg) !important;
      outline: 2px solid var(--success) !important;
      outline-offset: -2px;
      position: relative;
      z-index: 5;
    }

    .active-row td {
      border-bottom: 1px solid var(--active-row-border);
      border-top: 1px solid var(--active-row-border);
    }

    .badge {
      padding: 4px 10px;
      border-radius: 6px;
      font-size: 12px;
      font-weight: 600;
      display: inline-flex;
      align-items: center;
      gap: 6px;
      border: 1px solid transparent;
    }

    .badge-pulse {
      width: 6px;
      height: 6px;
      border-radius: 50%;
      background: currentColor;
      animation: pulse 1.5s infinite;
      display: inline-block;
    }

    @keyframes pulse {
      0% { transform: scale(0.9); opacity: 1; }
      50% { transform: scale(1.6); opacity: 0.4; }
      100% { transform: scale(0.9); opacity: 1; }
    }

    @keyframes spin {
      from { transform: rotate(0deg); }
      to { transform: rotate(360deg); }
    }

    .available {
      background: rgba(16, 185, 129, 0.1);
      color: #34d399;
      border-color: rgba(16, 185, 129, 0.2);
    }

    .unavailable {
      background: rgba(244, 63, 94, 0.1);
      color: #fb7185;
      border-color: rgba(244, 63, 94, 0.2);
    }

    .not_checked {
      background: rgba(245, 158, 11, 0.1);
      color: #fbbf24;
      border-color: rgba(245, 158, 11, 0.2);
    }

    .current-badge {
      background: rgba(99, 102, 241, 0.15);
      color: #818cf8;
      border-color: rgba(99, 102, 241, 0.3);
    }

    .table-actions {
      display: flex;
      gap: 8px;
    }

    .connect-btn {
      background: transparent;
      color: #818cf8;
      border: 1px solid rgba(99, 102, 241, 0.4);
      border-radius: 6px;
      padding: 0 12px;
      height: 30px;
      font-size: 12px;
      font-weight: 600;
      transition: all 0.2s ease;
      cursor: pointer;
    }

    .connect-btn:hover:not(:disabled) {
      background: var(--primary-gradient);
      color: white;
      border-color: transparent;
      box-shadow: 0 4px 10px rgba(99, 102, 241, 0.3);
    }

    .connect-btn:disabled {
      opacity: 0.3;
      cursor: not-allowed;
    }

    .test-btn {
      background: transparent;
      color: #34d399;
      border: 1px solid rgba(16, 185, 129, 0.4);
      border-radius: 6px;
      padding: 0 12px;
      height: 30px;
      font-size: 12px;
      font-weight: 600;
      cursor: pointer;
      transition: all 0.2s ease;
    }

    .test-btn:hover:not(:disabled) {
      background: var(--success-gradient);
      color: white;
      border-color: transparent;
      box-shadow: 0 4px 10px rgba(16, 185, 129, 0.3);
    }

    .test-btn:disabled {
      opacity: 0.4;
      cursor: not-allowed;
    }

    .mono {
      font-family: 'JetBrains Mono', Consolas, monospace;
      font-size: 13px;
      color: #e2e8f0;
    }

    .latency-val {
      font-weight: 600;
      padding: 2px 6px;
      border-radius: 4px;
      font-size: 12px;
    }

    .latency-good {
      background: rgba(16, 185, 129, 0.1);
      color: #34d399;
    }
    
    .latency-medium {
      background: rgba(245, 158, 11, 0.1);
      color: #fbbf24;
    }
    
    .latency-poor {
      background: rgba(244, 63, 94, 0.1);
      color: #fb7185;
    }

    @media (max-width: 768px) {
      .slots-topbar {
        padding: 8px 16px;
      }
      header {
        flex-direction: column;
        align-items: flex-start;
        padding: 14px 16px;
      }
      .btn-group {
        width: 100%;
        margin-top: 10px;
      }
      .btn-group button {
        flex: 1 1 auto;
      }
      main {
        padding: 16px 20px;
      }
      .active-card {
        flex-direction: column;
        align-items: flex-start;
        gap: 16px;
      }
      .active-card button {
        width: 100%;
      }
    }
    
    /* Admin dropdown styles */
    .dropdown {
      position: relative;
      display: inline-block;
    }
    .dropdown-content {
      display: none;
      position: absolute;
      right: 0;
      margin-top: 6px;
      min-width: 140px;
      background: rgba(22, 30, 49, 0.95);
      border: 1px solid var(--border-color);
      border-radius: 8px;
      box-shadow: 0 10px 25px rgba(0,0,0,0.5);
      z-index: 1000;
      overflow: hidden;
      backdrop-filter: blur(10px);
      -webkit-backdrop-filter: blur(10px);
    }
    .dropdown-content a {
      display: flex;
      align-items: center;
      gap: 8px;
      padding: 10px 16px;
      color: var(--text-primary);
      text-decoration: none;
      font-size: 13px;
      font-weight: 500;
      transition: background 0.2s;
    }
    .dropdown-content a:hover {
      background: rgba(255,255,255,0.08);
    }
    
    /* Modal styles */
    .modal {
      display: none;
      position: fixed;
      z-index: 10000;
      left: 0;
      top: 0;
      width: 100%;
      height: 100%;
      overflow: auto;
      background-color: rgba(9, 13, 22, 0.7);
      backdrop-filter: blur(8px);
      -webkit-backdrop-filter: blur(8px);
      align-items: center;
      justify-content: center;
    }
    .modal-content {
      background: rgba(22, 30, 49, 0.9);
      border: 1px solid var(--border-color);
      border-radius: 20px;
      width: 90%;
      max-width: 480px;
      padding: 32px;
      box-shadow: 0 20px 50px rgba(0, 0, 0, 0.5);
      position: relative;
      box-sizing: border-box;
      animation: modalFadeIn 0.3s cubic-bezier(0.4, 0, 0.2, 1);
    }
    @keyframes modalFadeIn {
      from { transform: scale(0.95); opacity: 0; }
      to { transform: scale(1); opacity: 1; }
    }
    
    /* Inputs in settings */
    .form-group {
      margin-bottom: 20px;
      text-align: left;
    }
    .form-label {
      display: block;
      font-size: 13px;
      font-weight: 500;
      color: var(--text-secondary);
      margin-bottom: 8px;
      margin-left: 4px;
    }
    .input-field {
      width: 100%;
      height: 40px;
      background: rgba(255, 255, 255, 0.03);
      border: 1px solid var(--border-color);
      border-radius: 8px;
      padding: 0 12px;
      box-sizing: border-box;
      color: var(--text-primary);
      font-family: inherit;
      font-size: 14px;
      outline: none;
      transition: all 0.2s ease;
    }
    .input-field:focus {
      border-color: var(--primary);
      box-shadow: 0 0 0 3px rgba(99, 102, 241, 0.2);
      background: rgba(15, 23, 42, 0.6);
    }

    /* Sort Priority Modal */
    .sort-priority-modal-content {
      max-width: 880px;
      width: 94%;
      padding: 24px 28px;
    }
    .priority-columns {
      display: grid;
      grid-template-columns: 1fr 1fr;
      gap: 16px;
      margin-top: 14px;
    }
    @media (max-width: 760px) {
      .priority-columns {
        grid-template-columns: 1fr;
      }
    }
    .priority-col {
      border-radius: 14px;
      padding: 14px;
      transition: all 0.2s ease;
      display: flex;
      flex-direction: column;
      max-height: 400px;
      border: 2px solid transparent;
    }
    .priority-col.is-green {
      background: rgba(16, 185, 129, 0.08);
      border-color: rgba(16, 185, 129, 0.55);
      box-shadow: 0 0 18px rgba(16, 185, 129, 0.12);
    }
    .priority-col.is-yellow {
      background: rgba(245, 158, 11, 0.07);
      border-color: rgba(245, 158, 11, 0.5);
      cursor: pointer;
    }
    .priority-col.is-yellow:hover {
      background: rgba(245, 158, 11, 0.12);
      border-color: rgba(245, 158, 11, 0.8);
    }
    .priority-col-header {
      display: flex;
      justify-content: space-between;
      align-items: center;
      padding-bottom: 10px;
      margin-bottom: 10px;
      border-bottom: 1px solid rgba(255, 255, 255, 0.08);
      cursor: pointer;
      user-select: none;
    }
    .priority-col-title {
      font-size: 15px;
      font-weight: 700;
      display: flex;
      align-items: center;
      gap: 8px;
    }
    .priority-col.is-green .priority-col-title {
      color: #34d399;
    }
    .priority-col.is-yellow .priority-col-title {
      color: #fbbf24;
    }
    .priority-status-pill {
      font-size: 11px;
      font-weight: 600;
      padding: 3px 9px;
      border-radius: 999px;
    }
    .priority-col.is-green .priority-status-pill {
      background: rgba(16, 185, 129, 0.22);
      color: #34d399;
      border: 1px solid rgba(16, 185, 129, 0.4);
    }
    .priority-col.is-yellow .priority-status-pill {
      background: rgba(245, 158, 11, 0.2);
      color: #fbbf24;
      border: 1px solid rgba(245, 158, 11, 0.4);
    }
    .priority-list {
      overflow-y: auto;
      display: flex;
      flex-direction: column;
      gap: 6px;
      padding-right: 4px;
    }
    .priority-item {
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 8px;
      padding: 8px 10px;
      border-radius: 9px;
      background: rgba(15, 23, 42, 0.55);
      border: 1px solid rgba(255, 255, 255, 0.06);
      font-size: 13px;
    }
    .priority-item-left {
      display: flex;
      align-items: center;
      gap: 8px;
      min-width: 0;
      flex: 1;
    }
    .priority-rank {
      font-size: 11px;
      font-weight: 700;
      color: var(--text-secondary);
      width: 22px;
      text-align: center;
      flex-shrink: 0;
    }
    .priority-name {
      color: var(--text-primary);
      overflow: hidden;
      text-overflow: ellipsis;
      white-space: nowrap;
      font-weight: 500;
    }
    .priority-item-right {
      display: flex;
      align-items: center;
      gap: 6px;
      flex-shrink: 0;
    }
    .priority-count {
      font-size: 12px;
      color: var(--text-secondary);
      background: rgba(255, 255, 255, 0.06);
      padding: 2px 8px;
      border-radius: 6px;
      white-space: nowrap;
    }
    .priority-move-btn {
      width: 24px;
      height: 24px;
      padding: 0;
      border-radius: 6px;
      border: 1px solid rgba(255, 255, 255, 0.12);
      background: rgba(255, 255, 255, 0.05);
      color: var(--text-primary);
      cursor: pointer;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      font-size: 12px;
      line-height: 1;
    }
    .priority-move-btn:hover:not(:disabled) {
      background: rgba(99, 102, 241, 0.25);
      border-color: rgba(99, 102, 241, 0.5);
    }
    .priority-move-btn:disabled {
      opacity: 0.3;
      cursor: not-allowed;
    }
  </style>
</head>
<body>
<div class="top-shell">
  <div class="slots-topbar" id="slots_topbar">
    <span class="slots-topbar-label">
      <svg xmlns="http://www.w3.org/2000/svg" style="width:15px; height:15px; color:#38bdf8;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M5 12h14M5 12a2 2 0 01-2-2V6a2 2 0 012-2h14a2 2 0 012 2v4a2 2 0 01-2 2M5 12a2 2 0 00-2 2v4a2 2 0 002 2h14a2 2 0 002-2v-4a2 2 0 00-2-2" /></svg>
      本地节点
    </span>
    <div class="slot-tabs-wrap">
      <div id="slot_tabs" class="slot-tabs" role="tablist" aria-label="本地代理节点列表"></div>
      <button type="button" id="topbar_add_slot_btn" class="slot-quick-add-btn" onclick="openAddSlotDialog()" title="新增本地 SOCKS5/HTTP 节点端口">
        + 新增节点
      </button>
    </div>
  </div>
<header>
  <div class="brand">
    <h1>
      <svg xmlns="http://www.w3.org/2000/svg" style="width:24px; height:24px; color:#818cf8;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2.5"><path stroke-linecap="round" stroke-linejoin="round" d="M9 12l2 2 4-4m5.618-4.016A11.955 11.955 0 0112 2.944a11.955 11.955 0 01-8.618 3.04A12.02 12.02 0 003 9c0 5.591 3.824 10.29 9 11.622 5.176-1.332 9-6.03 9-11.622 0-1.042-.133-2.052-.382-3.016z" /></svg>
      AimiliVPN 节点管理系统
    </h1>
    <div id="status" class="status"><span class="status-dot"></span>服务加载中...</div>
  </div>
  <div class="btn-group">
    <button id="add_slot_btn" type="button" class="btn-primary" onclick="openAddSlotDialog()" style="background: linear-gradient(135deg, #0ea5e9 0%, #2563eb 100%); color: white; max-width: 176px; white-space: nowrap;" title="新增一个本地 SOCKS5/HTTP 端口并配置独立的 VPN 代理隧道">
      <svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2.3"><path stroke-linecap="round" stroke-linejoin="round" d="M12 4v16m8-8H4" /></svg>
      新增节点
    </button>
    <button id="residential_ip_lock" class="btn-primary" style="background: rgba(255, 255, 255, 0.08); border: 1px solid var(--border-color); color: var(--text-primary); max-width: 176px; white-space: nowrap;">
      <svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M3 11l9-7 9 7" /><path stroke-linecap="round" stroke-linejoin="round" d="M5 10v10h14V10" /><path stroke-linecap="round" stroke-linejoin="round" d="M9 20v-6h6v6" /></svg>
      锁定住宅IP
    </button>
    <button id="location_lock" class="btn-primary" style="background: rgba(255, 255, 255, 0.08); border: 1px solid var(--border-color); color: var(--text-primary); max-width: 176px; white-space: nowrap;">
      <svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M12 11c1.657 0 3-1.343 3-3S13.657 5 12 5 9 6.343 9 8s1.343 3 3 3z" /><path stroke-linecap="round" stroke-linejoin="round" d="M19.5 8.5c0 5.25-7.5 12-7.5 12s-7.5-6.75-7.5-12a7.5 7.5 0 1115 0z" /></svg>
      锁定位置
    </button>
    <button id="sort_priority_btn" class="btn-primary" style="background: rgba(255, 255, 255, 0.08); border: 1px solid var(--border-color); color: var(--text-primary); max-width: 176px; white-space: nowrap;" title="需开启防失联保护后才能使用排序优先">
      <svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M3 4h13M3 8h9m-9 4h6m4 0l4-4m0 0l4 4m-4-4v12" /></svg>
      排序优先
    </button>
    <button id="anti_disconnect_toggle" class="btn-primary" style="background: rgba(16, 185, 129, 0.15); border: 1px solid rgba(16, 185, 129, 0.3); color: #34d399; max-width: 176px; white-space: nowrap;" title="防失联策略：断连先测锁定地区/住宅，无效更新节点重试，仍无可用放开代理+住宅并发测试直到连上">
      <svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M9 12l2 2 4-4m5.618-4.016A11.955 11.955 0 0112 2.944a11.955 11.955 0 01-8.618 3.04A12.02 12.02 0 003 9c0 5.591 3.824 10.29 9 11.622 5.176-1.332 9-6.03 9-11.622 0-1.042-.133-2.052-.382-3.016z" /></svg>
      防失联保护
    </button>
    <button id="refresh" class="btn-primary" style="background: var(--success-gradient);">
      <svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M4 4v5h.582m15.356 2A8.001 8.001 0 1121.21 8H18.5" /></svg>
      更新节点
    </button>
    <button id="check" class="btn-primary">
      <svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M4 4v5h.582m15.356 2A8.001 8.001 0 1121.21 8H18.5" /></svg>
      立即检测补齐
    </button>
    <div class="dropdown">
      <button id="admin_btn" class="btn-primary" style="background: rgba(255, 255, 255, 0.08); border: 1px solid var(--border-color); color: var(--text-primary);">
        <svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M16 7a4 4 0 11-8 0 4 4 0 018 0zM12 14a7 7 0 00-7 7h14a7 7 0 00-7-7z" /></svg>
        管理员
        <svg xmlns="http://www.w3.org/2000/svg" style="width:12px; height:12px; margin-left: 2px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="3"><path stroke-linecap="round" stroke-linejoin="round" d="M19 9l-7 7-7-7" /></svg>
      </button>
      <div id="admin_dropdown" class="dropdown-content">
        <a href="javascript:void(0)" onclick="openSettingsModal()">
          <svg xmlns="http://www.w3.org/2000/svg" style="width:14px; height:14px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M10.325 4.317c.426-1.756 2.924-1.756 3.35 0a1.724 1.724 0 002.573 1.066c1.543-.94 3.31.826 2.37 2.37a1.724 1.724 0 001.065 2.572c1.756.426 1.756 2.924 0 3.35a1.724 1.724 0 00-1.066 2.573c.94 1.543-.826 3.31-2.37 2.37a1.724 1.724 0 00-2.572 1.065c-.426 1.756-2.924 1.756-3.35 0a1.724 1.724 0 00-2.573-1.066c-1.543.94-3.31-.826-2.37-2.37a1.724 1.724 0 00-1.065-2.572c-1.756-.426-1.756-2.924 0-3.35a1.724 1.724 0 001.066-2.573c-.94-1.543.826-3.31 2.37-2.37.996.608 2.296.07 2.572-1.065z" /><path stroke-linecap="round" stroke-linejoin="round" d="M15 12a3 3 0 11-6 0 3 3 0 016 0z" /></svg>
          设置
        </a>
        <a href="javascript:void(0)" onclick="logoutAdmin()" style="color: var(--danger); border-top: 1px solid rgba(255,255,255,0.05);">
          <svg xmlns="http://www.w3.org/2000/svg" style="width:14px; height:14px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M17 16l4-4m0 0l-4-4m4 4H7m6 4v1a3 3 0 01-3 3H6a3 3 0 01-3-3V7a3 3 0 013-3h4a3 3 0 013 3v1" /></svg>
          退出
        </a>
      </div>
    </div>
  </div>
</header>
</div>
<main>
  <section class="ad-section">
    <div class="ad-card">
      <div class="ad-title">
        <span class="ad-badge">推荐</span> <strong>购买高性价比 VPS 搭建节点或用作客户端</strong>
      </div>
      <div class="ad-links">
        <div class="ad-item">
          <span class="ad-tag tag-normal">普通用户推荐</span>
          <span class="ad-desc">RackNerd - 超低折扣价格，日常使用实惠方便，海外多机房可选，推荐普通家庭或低频用户。</span>
          <a href="https://my.racknerd.com/aff.php?aff=18708" target="_blank" class="ad-btn">点击进入官网</a>
        </div>
        <div class="ad-item">
          <span class="ad-tag tag-opt">网络优化推荐</span>
          <span class="ad-desc">VMiss - 专线优化网络 (CN2 GIA/9929/CMIN2 等顶级线路)，低延迟不丢包，推荐高网络要求用户。</span>
          <a href="https://app.vmiss.com/aff.php?aff=4619" target="_blank" class="ad-btn">点击进入官网</a>
        </div>
        <div class="ad-item">
          <span class="ad-tag tag-premium">高端企业推荐</span>
          <span class="ad-desc">BandwagonHost (搬瓦工) - 直连三网顶级专线，经典高带宽 CN2 GIA 线路，超凡稳定速度。</span>
          <a href="https://bandwagonhost.com/aff.php?aff=81790" target="_blank" class="ad-btn">点击进入官网</a>
        </div>
      </div>
      <div class="ad-footer">
        官方技术支持及优质资源交流论坛：<a href="https://339936.xyz" target="_blank" class="forum-link">339936.xyz</a>
      </div>
    </div>
  </section>

  <!-- 当前连接活动节点卡片 -->
  <section class="active-node-section" id="active_node_card" style="margin-bottom: 24px;">
    <!-- Rendered dynamically by render() -->
  </section>

  <section class="stats">
    <div class="stat">
      <div class="stat-info">
        <strong id="total">0</strong>
        <span>可用节点池</span>
      </div>
      <div class="stat-icon-wrapper">
        <svg xmlns="http://www.w3.org/2000/svg" class="stat-icon" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M19 11H5m14 0a2 2 0 012 2v6a2 2 0 01-2 2H5a2 2 0 01-2-2v-6a2 2 0 012-2m14 0V9a2 2 0 00-2-2M5 11V9a2 2 0 012-2m0 0V5a2 2 0 012-2h6a2 2 0 012 2v2M7 7h10" /></svg>
      </div>
    </div>
    <div class="stat">
      <div class="stat-info">
        <strong id="target">3</strong>
        <span>目标储备数</span>
      </div>
      <div class="stat-icon-wrapper">
        <svg xmlns="http://www.w3.org/2000/svg" class="stat-icon" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M9 12l2 2 4-4m6 2a9 9 0 11-18 0 9 9 0 0118 0z" /></svg>
      </div>
    </div>
    <div class="stat">
      <div class="stat-info">
        <strong id="active">0</strong>
        <span>已激活连接</span>
      </div>
      <div class="stat-icon-wrapper">
        <svg xmlns="http://www.w3.org/2000/svg" class="stat-icon" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M13 10V3L4 14h7v7l9-11h-7z" /></svg>
      </div>
    </div>
  </section>

  <section class="proxy-test-section" style="margin-bottom: 24px;">
    <div class="stat" style="display: flex; flex-direction: row; justify-content: space-between; align-items: center; width: 100%; box-sizing: border-box; flex-wrap: wrap; gap: 16px;">
      <div style="display: flex; align-items: center; gap: 16px; flex-wrap: wrap;">
        <div class="stat-icon-wrapper" style="background: rgba(99, 102, 241, 0.1); border-color: rgba(99, 102, 241, 0.2);">
          <svg xmlns="http://www.w3.org/2000/svg" class="stat-icon" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2" style="color: var(--primary);"><path stroke-linecap="round" stroke-linejoin="round" d="M8.111 16.404a5.5 5.5 0 017.778 0M12 20h.01m-7.08-7.071a10.5 10.5 0 0114.14 0M1.414 8.05a16 16 0 0121.172 0" /></svg>
        </div>
        <div>
          <h3 id="proxy_test_heading" style="margin: 0 0 4px 0; font-size: 16px; font-weight: 600; color: var(--text-primary);">本地代理出口检测 (Port 7928)</h3>
          <p style="margin: 0; font-size: 13px; color: var(--text-secondary);">
            测试本地 HTTP/SOCKS5 代理是否成功通过当前 VPN 节点出站，并获取实际出口公网 IP 和延迟。
          </p>
        </div>
      </div>
      <div style="display: flex; align-items: center; gap: 16px; flex-wrap: wrap; margin-left: auto;">
        <div id="proxy_test_result" style="text-align: right;">
          <div style="font-size: 14px; font-weight: 500; color: var(--text-secondary);">
            测试状态: <span id="proxy_status_badge" class="badge not_checked" style="margin-left: 4px;">未检测</span>
          </div>
          <div style="font-size: 12px; color: var(--text-secondary); margin-top: 4px;">
            出口 IP: <span id="proxy_ip_val" class="mono" style="font-weight: 600; color: var(--text-primary); cursor: default; text-decoration: underline dotted rgba(148, 163, 184, 0.4); text-underline-offset: 3px;" title="点击复制出口 IP">-</span><span id="proxy_ip_copied" style="display: none; margin-left: 6px; font-size: 11px; color: #34d399; font-weight: 600;">已复制</span> 
            <span id="proxy_latency_val" style="margin-left: 8px;"></span>
          </div>
        </div>
        <button id="btn_test_proxy" class="btn-primary" style="height: 40px; padding: 0 16px;">
          <svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M9 12l2 2 4-4m6 2a9 9 0 11-18 0 9 9 0 0118 0z" /></svg>
          测试代理
        </button>
      </div>
    </div>
  </section>

  <section class="toolbar">
    <select id="country_filter">
      <option value="">所有国家</option>
    </select>
    <input id="search" placeholder="输入国家、位置、IP、ASN、运营主体等过滤节点..." />
    <button id="btn_batch_test" class="btn-primary" style="height: 42px; padding: 0 20px; font-weight: 600; background: var(--primary-gradient);">
      <svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M9 12l2 2 4-4m6 2a9 9 0 11-18 0 9 9 0 0118 0z" /></svg>
      批量测试本页
    </button>
  </section>
  <div class="table-wrapper">
    <div class="table-container">
      <table>
        <thead>
          <tr>
            <th style="width: 110px;">状态</th>
            <th style="width: 100px;">延迟</th>
            <th style="width: 220px;">IP 地址 : 端口</th>
            <th>物理位置</th>
            <th style="width: 100px;">ASN</th>
            <th>运营主体 / ISP</th>
            <th style="width: 110px;">网络质量</th>
            <th style="width: 110px;">IP 类型</th>
            <th style="width: 160px;">操作</th>
          </tr>
        </thead>
        <tbody id="rows"></tbody>
      </table>
    </div>
    
    <!-- 分页控制栏 -->
    <div class="pagination-container" style="padding: 16px; display: flex; justify-content: space-between; align-items: center; border-top: 1px solid var(--border-color); flex-wrap: wrap; gap: 12px;">
      <div style="font-size: 13px; color: var(--text-secondary);">
        显示第 <span id="page_start" style="color: var(--text-primary); font-weight:600;">0</span> - <span id="page_end" style="color: var(--text-primary); font-weight:600;">0</span> 条，共 <span id="filtered_count" style="color: var(--text-primary); font-weight:600;">0</span> 条备选节点
      </div>
      <div style="display: flex; gap: 8px; align-items: center;">
        <button id="btn_first_page" class="connect-btn" style="height: 32px; padding: 0 10px;">首页</button>
        <button id="btn_prev_page" class="connect-btn" style="height: 32px; padding: 0 10px;">上一页</button>
        <span style="font-size: 13px; color: var(--text-secondary); margin: 0 8px;">
          页码 <strong id="current_page_val" style="color: var(--primary);">1</strong> / <strong id="total_pages_val">1</strong>
        </span>
        <button id="btn_next_page" class="connect-btn" style="height: 32px; padding: 0 10px;">下一页</button>
        <button id="btn_last_page" class="connect-btn" style="height: 32px; padding: 0 10px;">尾页</button>
      </div>
    </div>
  </div>

  <!-- Add Local Node Slot Native Dialog -->
  <dialog id="add_slot_dialog" class="native-dialog" closedby="any" aria-labelledby="add_slot_title">
    <div style="display: flex; justify-content: space-between; align-items: center; margin-bottom: 18px;">
      <h1 id="add_slot_title" class="dialog-title">
        <svg xmlns="http://www.w3.org/2000/svg" style="width:20px; height:20px; color:#38bdf8;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2.2"><path stroke-linecap="round" stroke-linejoin="round" d="M12 4v16m8-8H4" /></svg>
        新增本地节点
      </h1>
      <button type="button" onclick="closeAddSlotDialog()" aria-label="关闭弹窗" style="background: transparent; border: none; padding: 4px; cursor: pointer; color: var(--text-secondary); width: 28px; height: 28px; display: flex; align-items: center; justify-content: center; border-radius: 50%;">
        <svg xmlns="http://www.w3.org/2000/svg" style="width:18px; height:18px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2.5"><path stroke-linecap="round" stroke-linejoin="round" d="M6 18L18 6M6 6l12 12" /></svg>
      </button>
    </div>

    <p style="margin: 0 0 18px 0; font-size: 13px; color: var(--text-secondary); line-height: 1.55;">
      输入新的本地 SOCKS5 / HTTP 代理端口，系统将自动分配独立的虚拟网卡（如 <span class="mono">tun1</span>）与策略路由表，并打开该节点的独立配置首页，与已有节点同时运行、互不干扰。
    </p>

    <div id="add_slot_error" style="color: var(--danger); font-size: 13px; margin-bottom: 14px; padding: 8px 12px; background: rgba(244,63,94,0.1); border: 1px solid rgba(244,63,94,0.25); border-radius: 8px; display: none;"></div>

    <form id="add_slot_form" onsubmit="submitAddSlot(event)">
      <div class="form-group" style="margin-bottom: 14px;">
        <label class="form-label" for="add_slot_port">SOCKS5 / HTTP 代理端口 (1 - 65535)</label>
        <input type="number" id="add_slot_port" class="input-field" required min="1" max="65535" placeholder="例如：7929" autofocus>
      </div>
      <div class="form-group" style="margin-bottom: 20px;">
        <label class="form-label" for="add_slot_name">节点名称（可选，留空自动命名）</label>
        <input type="text" id="add_slot_name" class="input-field" maxlength="24" placeholder="例如：节点2">
      </div>
      <div style="display: flex; gap: 10px; justify-content: flex-end;">
        <button type="button" onclick="closeAddSlotDialog()" style="height: 38px; padding: 0 16px; font-weight: 600; border-radius: 8px; border: 1px solid var(--border-color); background: transparent; color: var(--text-secondary); cursor: pointer;">取消</button>
        <button type="submit" id="add_slot_submit_btn" class="btn-primary" style="height: 38px; padding: 0 20px; font-weight: 600; border-radius: 8px; background: linear-gradient(135deg, #0ea5e9 0%, #2563eb 100%);">创建并进入配置</button>
      </div>
    </form>
  </dialog>

  <!-- Settings Modal -->
  <div id="settings_modal" class="modal">
    <div class="modal-content">
      <div style="display: flex; justify-content: space-between; align-items: center; margin-bottom: 24px;">
        <h3 style="margin: 0; font-size: 18px; font-weight: 700; color: var(--text-primary); display: flex; align-items: center; gap: 8px;">
          <svg xmlns="http://www.w3.org/2000/svg" style="width:20px; height:20px; color: var(--primary);" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M10.325 4.317c.426-1.756 2.924-1.756 3.35 0a1.724 1.724 0 002.573 1.066c1.543-.94 3.31.826 2.37 2.37a1.724 1.724 0 001.065 2.572c1.756.426 1.756 2.924 0 3.35a1.724 1.724 0 00-1.066 2.573c.94 1.543-.826 3.31-2.37 2.37a1.724 1.724 0 00-2.572 1.065c-.426 1.756-2.924 1.756-3.35 0a1.724 1.724 0 00-2.573-1.066c-1.543.94-3.31-.826-2.37-2.37a1.724 1.724 0 00-1.065-2.572c-1.756-.426-1.756-2.924 0-3.35a1.724 1.724 0 001.066-2.573c-.94-1.543.826-3.31 2.37-2.37.996.608 2.296.07 2.572-1.065z" /><path stroke-linecap="round" stroke-linejoin="round" d="M15 12a3 3 0 11-6 0 3 3 0 016 0z" /></svg>
          管理员设置
        </h3>
        <button type="button" onclick="closeSettingsModal()" style="background: transparent; border: none; padding: 4px; cursor: pointer; color: var(--text-secondary); width: 28px; height: 28px; display: flex; align-items: center; justify-content: center; border-radius: 50%;" onmouseover="this.style.background='rgba(255,255,255,0.05)'" onmouseout="this.style.background='transparent'">
          <svg xmlns="http://www.w3.org/2000/svg" style="width:18px; height:18px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2.5"><path stroke-linecap="round" stroke-linejoin="round" d="M6 18L18 6M6 6l12 12" /></svg>
        </button>
      </div>
      
      <div id="settings_error" style="color: var(--danger); font-size: 13px; margin-bottom: 16px; padding: 8px 12px; background: rgba(244,63,94,0.1); border: 1px solid rgba(244,63,94,0.2); border-radius: 6px; display: none;"></div>
      <div id="settings_success" style="color: var(--success); font-size: 13px; margin-bottom: 16px; padding: 8px 12px; background: rgba(16,185,129,0.1); border: 1px solid rgba(16,185,129,0.2); border-radius: 6px; display: none;"></div>

      <form id="settings_form" onsubmit="saveSettings(event)">
        <div style="border-bottom: 1px solid rgba(255,255,255,0.05); padding-bottom: 16px; margin-bottom: 16px;">
          <div style="font-size: 12px; text-transform: uppercase; letter-spacing: 0.5px; color: var(--text-secondary); font-weight: 600; margin-bottom: 12px;">修改网页访问配置</div>
          
          <div class="form-group" style="margin-bottom: 12px;">
            <label class="form-label" for="settings_port">网页端口</label>
            <input type="number" id="settings_port" class="input-field" required min="1" max="65535" placeholder="8787">
          </div>
          
          <div class="form-group" style="margin-bottom: 12px;">
            <label class="form-label" for="settings_suffix">登录安全后缀 (仅字母数字)</label>
            <input type="text" id="settings_suffix" class="input-field" required pattern="[A-Za-z0-9]+" placeholder="EJsW2EeBo9lY">
          </div>

          <div class="form-group" style="margin-bottom: 12px;">
            <label class="form-label" for="settings_new_username">新管理账号 (留空则不修改)</label>
            <input type="text" id="settings_new_username" class="input-field" placeholder="留空则不修改">
          </div>
          
          <div class="form-group">
            <label class="form-label" for="settings_new_password">新安全密码 (留空则不修改)</label>
            <input type="password" id="settings_new_password" class="input-field" placeholder="留空则不修改">
          </div>
        </div>
        
        <div style="margin-bottom: 24px;">
          <div style="font-size: 12px; text-transform: uppercase; letter-spacing: 0.5px; color: var(--text-secondary); font-weight: 600; margin-bottom: 12px;">安全验证 (必须输入当前账号密码)</div>
          
          <div class="form-group" style="margin-bottom: 12px;">
            <label class="form-label" for="settings_curr_username">当前管理账号</label>
            <input type="text" id="settings_curr_username" class="input-field" required placeholder="请输入当前管理账号">
          </div>
          
          <div class="form-group">
            <label class="form-label" for="settings_curr_password">当前安全密码</label>
            <input type="password" id="settings_curr_password" class="input-field" required placeholder="请输入当前安全密码">
          </div>
        </div>
        
        <div style="display: flex; gap: 12px; justify-content: flex-end;">
          <button type="button" onclick="closeSettingsModal()" style="height: 40px; padding: 0 16px; font-weight: 600; border-radius: 8px; border: 1px solid var(--border-color); background: transparent; color: var(--text-secondary); cursor: pointer;">取消</button>
          <button type="submit" id="settings_submit_btn" class="btn-primary" style="height: 40px; padding: 0 20px; font-weight: 600; border-radius: 8px;">保存修改</button>
        </div>
      </form>
    </div>
  </div>

  <!-- Sort Priority Modal -->
  <div id="sort_priority_modal" class="modal">
    <div class="modal-content sort-priority-modal-content">
      <div style="display: flex; justify-content: space-between; align-items: center; margin-bottom: 8px;">
        <h3 style="margin: 0; font-size: 18px; font-weight: 700; color: var(--text-primary); display: flex; align-items: center; gap: 8px;">
          <svg xmlns="http://www.w3.org/2000/svg" style="width:20px; height:20px; color: #34d399;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M3 4h13M3 8h9m-9 4h6m4 0l4-4m0 0l4 4m-4-4v12" /></svg>
          排序优先设置
          <span id="sort_priority_country_badge" style="font-size: 12px; font-weight: 600; padding: 2px 10px; border-radius: 999px; background: rgba(99, 102, 241, 0.2); color: #a5b4fc; border: 1px solid rgba(99, 102, 241, 0.35);"></span>
        </h3>
        <button type="button" onclick="closeSortPriorityModal()" style="background: transparent; border: none; padding: 4px; cursor: pointer; color: var(--text-secondary); width: 28px; height: 28px; display: flex; align-items: center; justify-content: center; border-radius: 50%;" onmouseover="this.style.background='rgba(255,255,255,0.05)'" onmouseout="this.style.background='transparent'">
          <svg xmlns="http://www.w3.org/2000/svg" style="width:18px; height:18px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2.5"><path stroke-linecap="round" stroke-linejoin="round" d="M6 18L18 6M6 6l12 12" /></svg>
        </button>
      </div>
      <div style="font-size: 13px; color: var(--text-secondary); margin-bottom: 6px;">
        绿色为失联后当前启用的优先分类，点击黄色分类可切换；点击条目右侧上下箭头可调整连接顺序。
      </div>
      <div id="sort_priority_error" style="color: var(--danger); font-size: 13px; margin: 8px 0; padding: 8px 12px; background: rgba(244,63,94,0.1); border: 1px solid rgba(244,63,94,0.2); border-radius: 6px; display: none;"></div>
      <div id="sort_priority_loading" style="text-align: center; padding: 40px 16px; color: var(--text-secondary); font-size: 14px; display: none;">
        正在搜索并解析当前锁定国家节点的位置与 ASN 信息...
      </div>

      <div id="sort_priority_columns" class="priority-columns">
        <div id="priority_col_location" class="priority-col is-green" onclick="selectSortPriorityMode('location')">
          <div class="priority-col-header">
            <span class="priority-col-title">位置分类</span>
            <span id="priority_pill_location" class="priority-status-pill">当前启用</span>
          </div>
          <div id="priority_list_location" class="priority-list"></div>
        </div>
        <div id="priority_col_asn" class="priority-col is-yellow" onclick="selectSortPriorityMode('asn')">
          <div class="priority-col-header">
            <span class="priority-col-title">ASN 分类</span>
            <span id="priority_pill_asn" class="priority-status-pill">点击切换启用</span>
          </div>
          <div id="priority_list_asn" class="priority-list"></div>
        </div>
      </div>

      <div style="display: flex; justify-content: space-between; align-items: center; gap: 12px; margin-top: 18px; flex-wrap: wrap;">
        <div style="display: flex; gap: 8px;">
          <button type="button" onclick="resetSortPriorityToDefault()" style="height: 38px; padding: 0 14px; font-weight: 600; border-radius: 8px; border: 1px solid var(--border-color); background: rgba(255,255,255,0.05); color: var(--text-secondary); cursor: pointer;">按数量恢复默认</button>
          <button type="button" id="sort_priority_disable_btn" onclick="saveSortPriority(false)" style="height: 38px; padding: 0 14px; font-weight: 600; border-radius: 8px; border: 1px solid rgba(244,63,94,0.35); background: rgba(244,63,94,0.12); color: #fb7185; cursor: pointer;">关闭排序优先</button>
        </div>
        <div style="display: flex; gap: 10px;">
          <button type="button" onclick="closeSortPriorityModal()" style="height: 38px; padding: 0 16px; font-weight: 600; border-radius: 8px; border: 1px solid var(--border-color); background: transparent; color: var(--text-secondary); cursor: pointer;">取消</button>
          <button type="button" id="sort_priority_save_btn" onclick="saveSortPriority(true)" class="btn-primary" style="height: 38px; padding: 0 20px; font-weight: 600; border-radius: 8px;">保存并启用</button>
        </div>
      </div>
    </div>
  </div>
</main>
<script>
const $=id=>document.getElementById(id);
const esc=s=>String(s||"").replace(/[&<>"']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#039;"}[c]));
const base=p=>(p||"").split(/[\\/]/).pop();
function time(ts){return ts?new Date(ts*1000).toLocaleString():"从未"}
function speed(v){return v?`${(v*8/1000/1000).toFixed(1)} Mbps`:"-"}

let nodes=[], state={}, slots=[], testingNodeIds = new Set();
let currentPage = 1;
const pageSize = 11;
let currentPageNodes = [];
let loadSeq = 0;
let pollInterval = null;

function getInitialSlotId() {
  try {
    const hashMatch = (window.location.hash || "").match(/slot=([A-Za-z0-9_-]+)/);
    if (hashMatch && hashMatch[1]) return hashMatch[1];
    const saved = sessionStorage.getItem("aimili_current_slot_id");
    if (saved) return saved;
  } catch (e) {}
  return "slot-1";
}

let currentSlotId = getInitialSlotId();

function persistCurrentSlotId(slotId) {
  currentSlotId = slotId || "slot-1";
  try {
    sessionStorage.setItem("aimili_current_slot_id", currentSlotId);
    if (window.history && window.history.replaceState) {
      window.history.replaceState(null, "", `#slot=${encodeURIComponent(currentSlotId)}`);
    }
  } catch (e) {}
}

function getSlotLabelText(slot) {
  const baseName = slot.name || `节点${slot.index || 1}`;
  if (slot.active_country) {
    const cn = translateCountry(slot.active_country);
    if (cn && cn !== "-") return `${baseName}${cn}`;
  }
  if (slot.active_country_short) {
    return `${baseName}${slot.active_country_short}`;
  }
  if (slot.is_connecting) {
    return `${baseName} 连接中`;
  }
  if (slot.active_openvpn_node_id) {
    return `${baseName} 已连接`;
  }
  return `${baseName} 未连接`;
}

function renderSlotTabs() {
  const container = $("slot_tabs");
  if (!container) return;
  const list = Array.isArray(slots) && slots.length > 0 ? slots : [{
    id: state.slot_id || "slot-1",
    index: state.slot_index || 1,
    name: state.slot_name || "节点1",
    port: state.proxy_port || 7928,
    tun_dev: state.tun_dev || "tun0",
    is_default: true,
    active_openvpn_node_id: state.active_openvpn_node_id || "",
    active_country: "",
    is_connecting: !!state.is_connecting,
    proxy_ok: state.proxy_ok,
  }];

  if (!list.some(s => s.id === currentSlotId)) {
    persistCurrentSlotId(list[0].id);
  }

  container.innerHTML = list.map(slot => {
    const selected = slot.id === currentSlotId;
    let dotClass = "";
    if (slot.is_connecting) {
      dotClass = "is-connecting";
    } else if (slot.active_openvpn_node_id && slot.proxy_ok !== false) {
      dotClass = "is-online";
    } else if (slot.active_openvpn_node_id && slot.proxy_ok === false) {
      dotClass = "is-error";
    }
    const label = getSlotLabelText(slot);
    const delBtn = slot.is_default ? "" : `
      <button type="button" class="slot-delete-btn" aria-label="删除 ${esc(slot.name || '')}" title="删除 ${esc(slot.name || '')} (端口 ${slot.port})" onclick="deleteSlot('${esc(slot.id)}', '${esc(slot.name || '')}', ${slot.port})">×</button>
    `;
    return `
      <div class="slot-tab-item ${selected ? "is-selected" : ""}">
        <button type="button" role="tab" class="slot-tab" data-slot-id="${esc(slot.id)}" aria-selected="${selected ? "true" : "false"}" tabindex="${selected ? "0" : "-1"}" title="${esc(label)} · 端口 ${slot.port} (${esc(slot.tun_dev || '')})" onclick="switchSlot('${esc(slot.id)}')">
          <span class="slot-dot ${dotClass}"></span>
          <span>${esc(label)}</span>
          <span class="slot-port-tag">:${slot.port}</span>
        </button>
        ${delBtn}
      </div>
    `;
  }).join("");

  const activeTab = container.querySelector('.slot-tab[aria-selected="true"]');
  if (activeTab && typeof activeTab.scrollIntoView === "function") {
    try {
      activeTab.scrollIntoView({ block: "nearest", inline: "nearest" });
    } catch (e) {}
  }
}

// Keyboard navigation for top slot tablist
if ($("slot_tabs")) {
  $("slot_tabs").addEventListener("keydown", (e) => {
    const tabs = Array.from($("slot_tabs").querySelectorAll('[role="tab"]'));
    if (!tabs.length) return;
    const idx = tabs.indexOf(document.activeElement);
    if (idx === -1) return;
    let nextIdx = -1;
    if (e.key === "ArrowRight") nextIdx = (idx + 1) % tabs.length;
    else if (e.key === "ArrowLeft") nextIdx = (idx - 1 + tabs.length) % tabs.length;
    else if (e.key === "Home") nextIdx = 0;
    else if (e.key === "End") nextIdx = tabs.length - 1;
    if (nextIdx !== -1) {
      e.preventDefault();
      const target = tabs[nextIdx];
      target.focus();
      const sid = target.getAttribute("data-slot-id");
      if (sid && sid !== currentSlotId) {
        switchSlot(sid);
      }
    }
  });
}

async function switchSlot(slotId) {
  if (!slotId || slotId === currentSlotId) return;
  if (pollInterval) {
    clearInterval(pollInterval);
    pollInterval = null;
  }
  persistCurrentSlotId(slotId);
  renderSlotTabs();
  await load();
}

function getNextSuggestedPort() {
  const usedPorts = new Set((slots || []).map(s => Number(s.port)).filter(Boolean));
  if (state && state.port) usedPorts.add(Number(state.port));
  let candidate = 7929;
  const maxExisting = Math.max(7928, ...Array.from(usedPorts).filter(p => p >= 7928 && p < 65000));
  candidate = maxExisting + 1;
  while (usedPorts.has(candidate) && candidate < 65535) {
    candidate++;
  }
  return candidate <= 65535 ? candidate : 7929;
}

function openAddSlotDialog() {
  const dialog = $("add_slot_dialog");
  if (!dialog) return;
  $("add_slot_error").style.display = "none";
  $("add_slot_form").reset();
  const suggestedPort = getNextSuggestedPort();
  const nextIndex = (slots && slots.length ? Math.max(...slots.map(s => Number(s.index) || 1)) : 1) + 1;
  $("add_slot_port").value = String(suggestedPort);
  $("add_slot_name").placeholder = `例如：节点${nextIndex}（留空自动命名）`;
  $("add_slot_submit_btn").disabled = false;
  $("add_slot_submit_btn").textContent = "创建并进入配置";
  if (typeof dialog.showModal === "function") {
    dialog.showModal();
  } else {
    dialog.setAttribute("open", "");
  }
  $("add_slot_port").focus();
  $("add_slot_port").select();
}

function closeAddSlotDialog() {
  const dialog = $("add_slot_dialog");
  if (!dialog) return;
  if (typeof dialog.close === "function" && dialog.open) {
    dialog.close();
  } else {
    dialog.removeAttribute("open");
  }
}

// Light-dismiss fallback for browsers without native dialog closedby="any"
if (typeof HTMLDialogElement !== "undefined" && !("closedBy" in HTMLDialogElement.prototype)) {
  const addDialog = $("add_slot_dialog");
  if (addDialog) {
    const isOutside = (e, dlg) => {
      const r = dlg.getBoundingClientRect();
      return e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom;
    };
    let pressedOutside = false;
    addDialog.addEventListener("pointerdown", (e) => { pressedOutside = isOutside(e, addDialog); });
    addDialog.addEventListener("pointerup", (e) => { if (pressedOutside && isOutside(e, addDialog)) closeAddSlotDialog(); });
  }
}

async function submitAddSlot(e) {
  e.preventDefault();
  const errEl = $("add_slot_error");
  const submitBtn = $("add_slot_submit_btn");
  errEl.style.display = "none";

  const port = parseInt($("add_slot_port").value, 10);
  const name = $("add_slot_name").value.trim();

  if (isNaN(port) || port < 1 || port > 65535) {
    errEl.textContent = "端口范围必须在 1 至 65535 之间";
    errEl.style.display = "block";
    return;
  }

  submitBtn.disabled = true;
  submitBtn.textContent = "正在创建...";
  try {
    const res = await fetch("./api/slots", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ port, name })
    });
    const data = await res.json();
    if (!res.ok || !data.ok) {
      errEl.textContent = data.error || "新增本地节点失败";
      errEl.style.display = "block";
      submitBtn.disabled = false;
      submitBtn.textContent = "创建并进入配置";
      return;
    }

    slots = data.slots || slots;
    closeAddSlotDialog();
    if (pollInterval) {
      clearInterval(pollInterval);
      pollInterval = null;
    }
    persistCurrentSlotId(data.slot.id);
    currentPage = 1;
    await load();
  } catch (err) {
    errEl.textContent = "请求失败，请检查服务连接后重试";
    errEl.style.display = "block";
    submitBtn.disabled = false;
    submitBtn.textContent = "创建并进入配置";
  }
}

async function deleteSlot(slotId, slotName, port) {
  if (!confirm(`确定要删除 ${slotName || slotId}（端口 ${port}）吗？\n删除后将断开该节点的 VPN 连接并关闭其本地代理端口。`)) {
    return;
  }
  try {
    const res = await fetch("./api/slots/delete", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ slot_id: slotId })
    });
    const data = await res.json();
    if (!res.ok || !data.ok) {
      alert("删除失败: " + (data.error || "未知错误"));
      return;
    }
    slots = data.slots || [];
    if (currentSlotId === slotId) {
      persistCurrentSlotId(slots.length ? slots[0].id : "slot-1");
    }
    await load();
  } catch (err) {
    alert("删除节点请求失败");
  }
}

const translateQuality = q => {
  const dict = {"normal": "普通", "proxy": "代理", "datacenter": "数据中心", "mobile": "移动端"};
  return dict[q] || q || "-";
};

const translateIpType = t => {
  const dict = {"residential": "住宅 IP", "hosting": "机房 IP", "mobile": "移动网", "proxy": "代理 IP"};
  return dict[t] || t || "-";
};

const translateCountry = c => {
  const dict = {
    "Japan": "日本",
    "Korea Republic of": "韩国",
    "Korea": "韩国",
    "Republic of Korea": "韩国",
    "Thailand": "泰国",
    "United States": "美国",
    "United Kingdom": "英国",
    "Russian Federation": "俄罗斯",
    "Russian": "俄罗斯",
    "Viet Nam": "越南",
    "Vietnam": "越南",
    "China": "中国",
    "Taiwan": "台湾",
    "Taiwan Province of China": "台湾",
    "Hong Kong": "香港",
    "Singapore": "新加坡",
    "Malaysia": "马来西亚",
    "Indonesia": "印度尼西亚",
    "India": "印度",
    "Philippines": "菲律宾",
    "Australia": "澳大利亚",
    "New Zealand": "新西兰",
    "Canada": "加拿大",
    "Ukraine": "乌克兰",
    "France": "法国",
    "Germany": "德国",
    "Netherlands": "荷兰",
    "Sweden": "瑞典",
    "Norway": "挪威",
    "Spain": "西班牙",
    "Turkey": "土耳其",
    "South Africa": "南非",
    "Brazil": "巴西",
    "Argentina": "阿根廷",
    "Chile": "智利",
    "Mexico": "墨西哥",
    "Egypt": "埃及",
    "Romania": "罗马尼亚",
    "Poland": "波兰",
    "Kazakhstan": "哈萨克斯坦",
    "Georgia": "格鲁吉亚",
    "Mongolia": "蒙古",
    "Saudi Arabia": "沙特阿拉伯",
    "Iran": "伊朗",
    "Iraq": "伊拉克",
    "Colombia": "哥伦比亚",
    "Cambodia": "柬埔寨",
    "Ireland": "爱尔兰",
    "Italy": "意大利",
    "Switzerland": "瑞士",
    "Belgium": "比利时",
    "Austria": "奥地利",
    "Denmark": "丹麦",
    "Finland": "芬兰",
    "Portugal": "葡萄牙",
    "Greece": "希腊",
    "Czech Republic": "捷克",
    "Hungary": "匈牙利",
    "Israel": "以色列",
    "United Arab Emirates": "阿联酋",
    "UAE": "阿联酋",
    "Macao": "澳门",
    "Macau": "澳门",
    "Iceland": "冰岛",
    "Luxembourg": "卢森堡"
  };
  return dict[c] || c || "-";
};

const translateStatus = s => {
  const dict = {"available": "可用", "unavailable": "不可用", "not_checked": "待检测"};
  return dict[s] || s || "待检测";
};

function getLatencyClass(ms) {
  if (!ms) return '';
  if (ms < 50) return 'latency-good';
  if (ms < 150) return 'latency-medium';
  return 'latency-poor';
}

function updateCountryFilter() {
  const select = $("country_filter");
  const selectedValue = select.value;
  const countries = Array.from(new Set(nodes.map(n => n.country).filter(Boolean))).sort();
  
  const currentOptions = Array.from(select.options).map(o => o.value).filter(Boolean);
  if (JSON.stringify(countries) === JSON.stringify(currentOptions)) {
    return;
  }
  
  select.innerHTML = '<option value="">所有国家</option>' + 
    countries.map(c => `<option value="${esc(c)}">${esc(c)}</option>`).join("");
  
  if (countries.includes(selectedValue)) {
    select.value = selectedValue;
  } else {
    select.value = "";
  }
}

function getFilteredNodes() {
  const q = $("search").value.toLowerCase();
  const selectedCountry = $("country_filter").value;
  return nodes.filter(n => {
    if (selectedCountry && n.country !== selectedCountry) {
      return false;
    }
    const searchStr = [
      n.country, n.country_short, n.ip, n.remote_host, n.proto,
      translateQuality(n.quality), translateIpType(n.ip_type), n.location, n.owner, n.as_name
    ].join(" ").toLowerCase();
    return searchStr.includes(q);
  });
}

function stableSortNodes() {
  nodes.sort((a, b) => {
    if ((b.score || 0) !== (a.score || 0)) {
      return (b.score || 0) - (a.score || 0);
    }
    return a.id.localeCompare(b.id);
  });
}

function renderResidentialIpLockButton() {
  const btn = $("residential_ip_lock");
  if (!btn) return;
  const enabled = !!state.residential_ip_lock_enabled;
  const homeIcon = `<svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M3 11l9-7 9 7" /><path stroke-linecap="round" stroke-linejoin="round" d="M5 10v10h14V10" /><path stroke-linecap="round" stroke-linejoin="round" d="M9 20v-6h6v6" /></svg>`;
  const lockIcon = `<svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M7 10V8a5 5 0 0110 0v2" /><rect x="5" y="10" width="14" height="10" rx="2" /><path stroke-linecap="round" stroke-linejoin="round" d="M12 14v2" /></svg>`;
  btn.disabled = !!state.is_connecting;
  btn.style.background = enabled ? "var(--warning-gradient)" : "rgba(255, 255, 255, 0.08)";
  btn.style.border = enabled ? "none" : "1px solid var(--border-color)";
  btn.style.color = enabled ? "white" : "var(--text-primary)";
  btn.title = enabled ? "自动切换已锁定为住宅 IP 节点，点击取消" : "自动切换时只选择住宅 IP 节点";
  btn.innerHTML = `${enabled ? lockIcon : homeIcon}${enabled ? "已锁定住宅IP" : "锁定住宅IP"}`;
}

function getLockDisplayLabel(activeNode) {
  return state.location_lock_country || state.location_lock_label || (activeNode ? (translateCountry(activeNode.country) || activeNode.country_short || "") : "");
}

function renderLocationLockButton(activeNode) {
  const btn = $("location_lock");
  if (!btn) return;
  const enabled = !!state.location_lock_enabled;
  const label = getLockDisplayLabel(activeNode);
  const shortLabel = label && label.length > 12 ? `${label.slice(0, 12)}...` : label;
  const pinIcon = `<svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M12 11c1.657 0 3-1.343 3-3S13.657 5 12 5 9 6.343 9 8s1.343 3 3 3z" /><path stroke-linecap="round" stroke-linejoin="round" d="M19.5 8.5c0 5.25-7.5 12-7.5 12s-7.5-6.75-7.5-12a7.5 7.5 0 1115 0z" /></svg>`;
  const lockIcon = `<svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M7 10V8a5 5 0 0110 0v2" /><rect x="5" y="10" width="14" height="10" rx="2" /><path stroke-linecap="round" stroke-linejoin="round" d="M12 14v2" /></svg>`;
  btn.disabled = state.is_connecting || (!enabled && !activeNode);
  btn.style.background = enabled ? "var(--warning-gradient)" : "rgba(255, 255, 255, 0.08)";
  btn.style.border = enabled ? "none" : "1px solid var(--border-color)";
  btn.style.color = enabled ? "white" : "var(--text-primary)";
  btn.title = enabled
    ? `自动切换已锁定在 ${label || "当前国家"}，点击取消`
    : (activeNode ? `锁定自动切换到 ${label || "当前节点国家"}` : "连接节点后可锁定国家");
  btn.innerHTML = `${enabled ? lockIcon : pinIcon}${enabled ? `已锁定 ${esc(shortLabel || "国家")}` : "锁定国家"}`;
}

function renderAntiDisconnectButton() {
  const btn = $("anti_disconnect_toggle");
  if (!btn) return;
  const enabled = state.anti_disconnect_enabled !== false;
  const shieldIcon = `<svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M9 12l2 2 4-4m5.618-4.016A11.955 11.955 0 0112 2.944a11.955 11.955 0 01-8.618 3.04A12.02 12.02 0 003 9c0 5.591 3.824 10.29 9 11.622 5.176-1.332 9-6.03 9-11.622 0-1.042-.133-2.052-.382-3.016z" /></svg>`;
  btn.style.background = enabled ? "rgba(16, 185, 129, 0.15)" : "rgba(255, 255, 255, 0.08)";
  btn.style.border = enabled ? "1px solid rgba(16, 185, 129, 0.3)" : "1px solid var(--border-color)";
  btn.style.color = enabled ? "#34d399" : "var(--text-secondary)";
  btn.title = enabled ? "防失联保护已开启：断连先测锁定条件，无效更新节点重试，仍无可用放开代理+住宅并发测活直到连上" : "防失联保护已关闭，点击开启";
  btn.innerHTML = `${shieldIcon}${enabled ? "防失联: 开启" : "防失联: 关闭"}`;
}

function renderSortPriorityButton() {
  const btn = $("sort_priority_btn");
  if (!btn) return;
  const antiEnabled = state.anti_disconnect_enabled !== false;
  const locEnabled = !!state.location_lock_enabled;
  const sortEnabled = !!state.sort_priority_enabled && antiEnabled && locEnabled;
  const mode = state.sort_priority_mode === "asn" ? "ASN" : "位置";
  const sortIcon = `<svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M3 4h13M3 8h9m-9 4h6m4 0l4-4m0 0l4 4m-4-4v12" /></svg>`;
  btn.disabled = !antiEnabled || !!state.is_connecting;
  btn.style.opacity = antiEnabled ? "1" : "0.45";
  btn.style.cursor = (!antiEnabled || state.is_connecting) ? "not-allowed" : "pointer";
  btn.style.background = sortEnabled ? "rgba(16, 185, 129, 0.18)" : "rgba(255, 255, 255, 0.08)";
  btn.style.border = sortEnabled ? "1px solid rgba(16, 185, 129, 0.45)" : "1px solid var(--border-color)";
  btn.style.color = sortEnabled ? "#34d399" : "var(--text-primary)";
  if (!antiEnabled) {
    btn.title = "需先开启「防失联」保护才能开启排序优先";
  } else if (!locEnabled) {
    btn.title = "请先点击左侧「锁定国家」后再配置排序优先";
  } else if (sortEnabled) {
    btn.title = `排序优先已开启（当前按 ${mode} 优先），点击修改分类或顺序`;
  } else {
    btn.title = "搜索当前锁定国家的节点位置与 ASN 分类，设置失联后优先连接的节点分类";
  }
  btn.innerHTML = `${sortIcon}${sortEnabled ? `排序优先: ${mode}` : "排序优先"}`;
}

function render(){
  renderSlotTabs();
  const activeNodeId = state.active_openvpn_node_id;
  const activeNode = nodes.find(n => n.active || (activeNodeId && n.id === activeNodeId));
  const curSlotName = state.slot_name || "节点1";
  const curProxyPort = state.proxy_port || 7928;
  const curTunDev = state.tun_dev || "tun0";
  const curLocalProxy = state.local_proxy || `http://127.0.0.1:${curProxyPort}`;

  const proxyHeading = $("proxy_test_heading");
  if (proxyHeading) {
    proxyHeading.textContent = `本地代理出口检测 (${curSlotName} · Port ${curProxyPort} · ${curTunDev})`;
  }

  renderResidentialIpLockButton();
  renderLocationLockButton(activeNode);
  renderSortPriorityButton();
  renderAntiDisconnectButton();
  
  // Render separated Active Node Card
  const activeCardContainer = $("active_node_card");
  const slotBadgeHtml = `<span class="badge current-badge" style="padding: 2px 8px;">${esc(curSlotName)} · :${curProxyPort}</span>`;
  if (state.is_connecting) {
    activeCardContainer.innerHTML = `
      <div class="active-card" style="background: var(--bg-surface); border-color: var(--warning); box-shadow: 0 0 15px rgba(245, 158, 11, 0.15);">
        <div class="active-card-info">
          <div class="stat-icon-wrapper" style="background: rgba(245, 158, 11, 0.15); border-color: rgba(245, 158, 11, 0.3); width: 48px; height: 48px; border-radius: 12px;">
            <svg xmlns="http://www.w3.org/2000/svg" class="stat-icon" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2.5" style="color: #f59e0b; width: 24px; height: 24px; animation: spin 2s linear infinite;"><path stroke-linecap="round" stroke-linejoin="round" d="M4 4v5h.582m15.356 2A8.001 8.001 0 1121.21 8H18" /></svg>
          </div>
          <div class="active-card-details">
            <div class="active-card-title" style="color: var(--text-primary);">
              ${slotBadgeHtml}
              <span class="badge" style="background: rgba(245, 158, 11, 0.15); color: #f59e0b; border-color: rgba(245, 158, 11, 0.3);"><span class="badge-pulse" style="background: #f59e0b;"></span>正在连接</span>
              <strong>${esc(state.active_node_latency || '正在连接...')}</strong>
            </div>
            <div class="active-card-meta" style="margin-top: 4px;">
              ${esc(state.last_check_message || '正在与 VPN 节点建立加密隧道，请稍候...')}
            </div>
          </div>
        </div>
      </div>
    `;
  } else if (activeNode) {
    const latencyClass = getLatencyClass(activeNode.latency_ms);
    const latencyText = activeNode.latency_ms ? `<span class="latency-val ${latencyClass}">${activeNode.latency_ms} ms</span>` : "-";
    const displayLocation = activeNode.location || translateCountry(activeNode.country) || "-";
    const degradedHtml = state.degraded_failover_active ? `
      <div style="background: rgba(245, 158, 11, 0.12); border: 1px solid rgba(245, 158, 11, 0.35); border-radius: 8px; padding: 10px 14px; margin-bottom: 12px; display: flex; align-items: center; gap: 8px; color: #f59e0b; font-size: 13px;">
        <span>⚠️</span>
        <div><strong>防失联降级保护中:</strong> ${esc(state.degraded_failover_reason || "当前锁定规则节点不可用，已临时放开限制连接备用节点维持在线。后台将持续探测原规则节点，恢复后自动切回。")}</div>
      </div>
    ` : '';
    activeCardContainer.innerHTML = `
      ${degradedHtml}
      <div class="active-card">
        <div class="active-card-info">
          <div class="stat-icon-wrapper" style="background: rgba(16, 185, 129, 0.15); border-color: rgba(16, 185, 129, 0.3); width: 48px; height: 48px; border-radius: 12px;">
            <svg xmlns="http://www.w3.org/2000/svg" class="stat-icon" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2.5" style="color: #34d399; width: 24px; height: 24px;"><path stroke-linecap="round" stroke-linejoin="round" d="M13 10V3L4 14h7v7l9-11h-7z" /></svg>
          </div>
          <div class="active-card-details">
            <div class="active-card-title">
              ${slotBadgeHtml}
              <span class="badge available"><span class="badge-pulse"></span>已连接</span>
              <strong>${esc(translateCountry(activeNode.country))} 节点</strong>
            </div>
            <div class="active-card-value mono" style="font-size: 20px; margin-top: 2px;">
              ${esc(activeNode.ip || activeNode.remote_host)}:${activeNode.remote_port || ""}
            </div>
            <div class="active-card-meta" style="margin-top: 4px;">
              <span>物理位置: <strong>${esc(displayLocation)}</strong></span>
              <span style="margin-left: 12px;">延时: <strong>${latencyText}</strong></span>
              <span style="margin-left: 12px;">运营主体: <strong>${esc(activeNode.owner || activeNode.as_name || "-")}</strong></span>
              <span style="margin-left: 12px;">IP 类型: <strong>${esc(translateIpType(activeNode.ip_type))}</strong></span>
              <span style="margin-left: 12px;">虚拟网卡: <strong class="mono">${esc(curTunDev)}</strong></span>
            </div>
          </div>
        </div>
        <button class="btn-danger" style="height: 38px; padding: 0 16px; border-radius: 8px;" onclick="disconnectNode()">
          <svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M10 14l2-2m0 0l2-2m-2 2l-2-2m2 2l2 2m7-2a9 9 0 11-18 0 9 9 0 0118 0z" /></svg>
          断开连接
        </button>
      </div>
    `;
  } else {
    activeCardContainer.innerHTML = `
      <div class="active-card" style="background: var(--bg-surface); border-color: var(--border-color); box-shadow: none;">
        <div class="active-card-info">
          <div class="stat-icon-wrapper" style="background: rgba(244, 63, 94, 0.1); border-color: rgba(244, 63, 94, 0.2); width: 48px; height: 48px; border-radius: 12px;">
            <svg xmlns="http://www.w3.org/2000/svg" class="stat-icon" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2.5" style="color: var(--danger); width: 24px; height: 24px;"><path stroke-linecap="round" stroke-linejoin="round" d="M18.364 18.364A9 9 0 005.636 5.636m12.728 12.728A9 9 0 015.636 5.636m12.728 12.728L5.636 5.636" /></svg>
          </div>
          <div class="active-card-details">
            <div class="active-card-title" style="color: var(--text-secondary);">
              ${slotBadgeHtml}
              <span class="badge unavailable" style="padding: 2px 8px;">未连接</span> ${esc(curSlotName)} 当前未连接 VPN 节点
            </div>
            <div class="active-card-meta" style="margin-top: 4px;">
              在下方列表中选择一个可用代理节点并点击 “切换” 按钮，即可为本地端口 <strong class="mono">${curProxyPort}</strong> (${esc(curTunDev)}) 建立独立通道。
            </div>
          </div>
        </div>
      </div>
    `;
  }

  const shown = getFilteredNodes();
  
  $("total").textContent=nodes.length; 
  $("target").textContent=state.target_valid_nodes||3;
  const activeSlotsCount = (slots && slots.length)
    ? slots.filter(s => !!s.active_openvpn_node_id).length
    : (activeNode ? 1 : 0);
  $("active").textContent = (slots && slots.length > 1) ? `${activeSlotsCount} / ${slots.length}` : String(activeSlotsCount);
  
  const statusMessage = state.last_check_message || "";
  const activeNodeInfo = activeNode ? `<span class="badge available" style="margin-left:8px; padding:2px 8px;">${esc(translateCountry(activeNode.country))} (${activeNode.id})</span>` : `<span class="badge unavailable" style="margin-left:8px; padding:2px 8px;">无</span>`;
  $("status").innerHTML=`<span class="status-dot"></span>${esc(curSlotName)} 本地代理：${esc(curLocalProxy)} (${esc(curTunDev)}) | 活动节点：${activeNodeInfo} | 状态：${esc(statusMessage)}`;
  
  // Update proxy test status card based on background checks
  const pBadge = $("proxy_status_badge");
  const pIpVal = $("proxy_ip_val");
  const pLatVal = $("proxy_latency_val");
  const pBtn = $("btn_test_proxy");
  
  if (state.is_connecting) {
    pBadge.className = "badge";
    pBadge.style.background = "rgba(245, 158, 11, 0.15)";
    pBadge.style.color = "#f59e0b";
    pBadge.style.borderColor = "rgba(245, 158, 11, 0.3)";
    pBadge.innerHTML = `<span class="badge-pulse" style="background: #f59e0b;"></span>正在连接`;
    pIpVal.textContent = state.active_node_latency || "正在连接...";
    pIpVal.style.cursor = "default";
    pLatVal.innerHTML = `<span style="color: var(--text-secondary); font-size: 12px;">${esc(state.last_check_message || "正在与 VPN 节点建立加密隧道，请稍候...")}</span>`;
    pBtn.disabled = true;
    pBtn.style.opacity = "0.5";
    pBtn.style.cursor = "not-allowed";
  } else {
    pBtn.disabled = false;
    pBtn.style.opacity = "";
    pBtn.style.cursor = "";
    pBadge.style.background = "";
    pBadge.style.color = "";
    pBadge.style.borderColor = "";
    if (state.proxy_ok !== undefined) {
      if (state.proxy_ok) {
        pBadge.className = "badge available";
        pBadge.textContent = "可用";
        pIpVal.textContent = state.proxy_ip || "-";
        pIpVal.style.cursor = (state.proxy_ip && state.proxy_ip !== "-") ? "pointer" : "default";
        const latencyClass = getLatencyClass(state.proxy_latency_ms);
        pLatVal.innerHTML = `<span class="latency-val ${latencyClass}" style="margin-left:8px;">${state.proxy_latency_ms} ms</span>`;
      } else {
        pBadge.className = "badge unavailable";
        pBadge.textContent = "不可用";
        pIpVal.textContent = "-";
        pIpVal.style.cursor = "default";
        if (state.last_check_message) {
          pLatVal.innerHTML = `<span style="color: var(--text-secondary); font-size: 12px;">${esc(state.last_check_message)}</span>`;
        } else {
          pLatVal.innerHTML = `<span class="latency-val latency-poor" style="margin-left:8px; font-size:11px;" title="${esc(state.proxy_error)}">${esc(state.proxy_error || "连接失败")}</span>`;
        }
      }
    } else {
      pBadge.className = "badge not_checked";
      pBadge.textContent = "未检测";
      pIpVal.textContent = "-";
      if (state.last_check_message) {
        pLatVal.innerHTML = `<span style="color: var(--text-secondary); font-size: 12px;">${esc(state.last_check_message)}</span>`;
      } else {
        pLatVal.innerHTML = "";
      }
    }
  }

  // Pagination calculation
  const totalPages = Math.ceil(shown.length / pageSize) || 1;
  if (currentPage > totalPages) currentPage = totalPages;
  if (currentPage < 1) currentPage = 1;
  
  const startIndex = (currentPage - 1) * pageSize;
  const endIndex = Math.min(startIndex + pageSize, shown.length);
  currentPageNodes = shown.slice(startIndex, endIndex);

  // Render table rows
  if (currentPageNodes.length === 0) {
    $("rows").innerHTML = `<tr><td colspan="9" style="text-align: center; color: var(--text-secondary); padding: 40px 0;">未找到符合过滤条件的备选节点。</td></tr>`;
  } else {
    $("rows").innerHTML=currentPageNodes.map(n=>{
      const isCurrentlyActive = activeNode && n.id === activeNode.id;
      const otherSlots = Array.isArray(n.used_by_slots)
        ? n.used_by_slots.filter(s => s.id !== currentSlotId)
        : [];
      const otherUsageHtml = otherSlots.length
        ? `<div class="slot-usage-pill">${esc(otherSlots.map(s => s.name).join("/"))} 使用中</div>`
        : "";
      const rowClass = isCurrentlyActive ? 'class="active-row"' : '';
      
      const badgeClass = isCurrentlyActive ? 'available' : (n.probe_status || 'not_checked');
      const badgeText = isCurrentlyActive ? '<span class="badge-pulse"></span>已连接' : translateStatus(n.probe_status);
      const latencyClass = getLatencyClass(n.latency_ms);
      const latencyText = n.latency_ms ? `<span class="latency-val ${latencyClass}">${n.latency_ms} ms</span>` : "-";
      const displayLocation = n.location || translateCountry(n.country) || "-";
      
      const isTesting = testingNodeIds.has(n.id);
      const testSpinner = `<svg style="animation: spin 1s linear infinite; width: 12px; height: 12px; display: inline-block; margin-right: 4px; vertical-align: middle;" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="3"><circle cx="12" cy="12" r="10" stroke="currentColor" stroke-opacity="0.2" fill="none"></circle><path d="M4 12a8 8 0 018-8" stroke="currentColor" fill="none"></path></svg>`;
      const testBtnText = isTesting ? `${testSpinner}检测中` : '检测';
      const testBtn = `<button class="test-btn" data-node-id="${esc(n.id)}" ${isTesting ? 'disabled' : ''} onclick="testNode(this, '${esc(n.id)}', event)">${testBtnText}</button>`;
      
      // Connect button is disabled if probe status is "unavailable" and not already active, or if we are already connecting
      const isUnavailable = n.probe_status === "unavailable";
      const connectBtn = isCurrentlyActive 
        ? `<button class="connect-btn" disabled style="background: var(--success-gradient); color: white; cursor: default; opacity: 1;">已连接</button>`
        : `<button class="connect-btn" ${(isUnavailable || state.is_connecting) ? 'disabled style="opacity:0.3; cursor:not-allowed;"' : ''} onclick="connectNode('${esc(n.id)}')">切换</button>`;
      
      return `<tr ${rowClass}>
        <td><span class="badge ${badgeClass}">${badgeText}</span>${otherUsageHtml}</td>
        <td>${latencyText}</td>
        <td class="mono">${esc(n.ip||n.remote_host)}:${n.remote_port||""}</td>
        <td>${esc(displayLocation)}</td>
        <td class="mono" style="font-size:12px; color:var(--text-secondary);">${esc(n.asn||"-")}</td>
        <td>${esc(n.owner||n.as_name||"-")}</td>
        <td>${esc(translateQuality(n.quality))}</td>
        <td>${esc(translateIpType(n.ip_type))}</td>
        <td>
          <div class="table-actions">
            ${testBtn}
            ${connectBtn}
          </div>
        </td>
      </tr>`;
    }).join("");
  }

  // Render pagination controls
  $("page_start").textContent = shown.length > 0 ? startIndex + 1 : 0;
  $("page_end").textContent = endIndex;
  $("filtered_count").textContent = shown.length;
  $("current_page_val").textContent = currentPage;
  $("total_pages_val").textContent = totalPages;
  
  $("btn_first_page").disabled = currentPage === 1;
  $("btn_prev_page").disabled = currentPage === 1;
  $("btn_next_page").disabled = currentPage === totalPages;
  $("btn_last_page").disabled = currentPage === totalPages;
}

// Hook up page buttons events
$("btn_first_page").onclick = () => { currentPage = 1; render(); };
$("btn_prev_page").onclick = () => { if (currentPage > 1) { currentPage--; render(); } };
$("btn_next_page").onclick = () => {
  const shown = getFilteredNodes();
  const totalPages = Math.ceil(shown.length / pageSize) || 1;
  if (currentPage < totalPages) { currentPage++; render(); }
};
$("btn_last_page").onclick = () => {
  const shown = getFilteredNodes();
  const totalPages = Math.ceil(shown.length / pageSize) || 1;
  currentPage = totalPages;
  render();
};

async function testNode(btn, id, event){
  if (event) event.stopPropagation();
  testingNodeIds.add(id);
  render();
  
  try {
    const response = await fetch("./api/test_node", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ id })
    });
    const result = await response.json();
    if (result.ok && result.node) {
      const idx = nodes.findIndex(n => n.id === id);
      if (idx !== -1) {
        nodes[idx] = result.node;
      }
    }
  } catch (e) {
  } finally {
    testingNodeIds.delete(id);
    render();
  }
}

function startConnectionPolling() {
  if (pollInterval) clearInterval(pollInterval);
  const pollingSlotId = currentSlotId;
  pollInterval = setInterval(async () => {
    if (pollingSlotId !== currentSlotId) {
      clearInterval(pollInterval);
      pollInterval = null;
      return;
    }
    try {
      const resp = await fetch(`./api/nodes?slot_id=${encodeURIComponent(pollingSlotId)}`);
      const data = await resp.json();
      if (pollingSlotId !== currentSlotId) return;
      nodes = data.nodes || [];
      state = data.state || {};
      if (Array.isArray(data.slots)) slots = data.slots;
      stableSortNodes();
      render();
      
      if (!state.is_connecting) {
        clearInterval(pollInterval);
        pollInterval = null;
        try {
          await fetch("./api/test_proxy", {
            method: "POST",
            headers: { "Content-Type": "application/json" },
            body: JSON.stringify({ slot_id: pollingSlotId })
          });
        } catch(pe){}
        load();
      }
    } catch(pe) {
      clearInterval(pollInterval);
      pollInterval = null;
      load();
    }
  }, 1000);
}

async function connectNode(id){
  const targetSlotId = currentSlotId;
  state.is_connecting = true;
  state.active_openvpn_node_id = id;
  state.active_node_latency = "正在连接";
  state.last_check_message = "正在发送连接请求...";
  render();
  
  startConnectionPolling();
  
  try {
    const r = await fetch("./api/connect",{
      method:"POST",
      headers:{"Content-Type":"application/json"},
      body:JSON.stringify({id, slot_id: targetSlotId})
    });
    const result = await r.json();
    if (!result.ok) {
      alert("连接失败: " + (result.error || "未知错误"));
      if (pollInterval) {
        clearInterval(pollInterval);
        pollInterval = null;
      }
      if (targetSlotId === currentSlotId) {
        state.is_connecting = false;
        render();
      }
      return;
    }
    if (Array.isArray(result.slots)) slots = result.slots;
  } catch(e) {
    alert("连接请求错误");
    if (pollInterval) {
      clearInterval(pollInterval);
      pollInterval = null;
    }
    if (targetSlotId === currentSlotId) {
      state.is_connecting = false;
      render();
    }
  }
}

async function disconnectNode(){
  const curName = state.slot_name || "当前节点";
  if (!confirm(`确定要断开 ${curName} 的 VPN 连接吗？`)) return;
  const targetSlotId = currentSlotId;
  try {
    const response = await fetch("./api/disconnect", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ slot_id: targetSlotId })
    });
    const result = await response.json();
    if (result.ok) {
      try {
        await fetch("./api/test_proxy", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({ slot_id: targetSlotId })
        });
      } catch(pe){}
      load();
    } else {
      alert("断开连接失败: " + (result.error || "未知错误"));
    }
  } catch (e) {
    alert("请求断开连接失败");
  }
}

// Batch test button implementation
$("btn_batch_test").onclick = async () => {
  const pageNodes = currentPageNodes || [];
  if (pageNodes.length === 0) {
    alert("当前页面没有可供测试的备选节点");
    return;
  }
  
  const btn = $("btn_batch_test");
  btn.disabled = true;
  btn.innerHTML = `<svg style="animation: spin 1s linear infinite; width: 14px; height: 14px; display: inline-block; margin-right: 6px; vertical-align: middle;" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="3"><circle cx="12" cy="12" r="10" stroke="currentColor" stroke-opacity="0.2" fill="none"></circle><path d="M4 12a8 8 0 018-8" stroke="currentColor" fill="none"></path></svg>测试中...`;
  
  pageNodes.forEach(n => testingNodeIds.add(n.id));
  render();
  
  const testPromises = pageNodes.map(async (n) => {
    const id = n.id;
    try {
      const response = await fetch("./api/test_node", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ id })
      });
      const result = await response.json();
      if (result.ok && result.node) {
        const idx = nodes.findIndex(item => item.id === id);
        if (idx !== -1) {
          nodes[idx] = result.node;
        }
      }
    } catch (e) {
    } finally {
      testingNodeIds.delete(id);
      render();
    }
  });
  
  try {
    await Promise.all(testPromises);
  } catch (e) {
  } finally {
    btn.disabled = false;
    btn.innerHTML = `<svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M9 12l2 2 4-4m6 2a9 9 0 11-18 0 9 9 0 0118 0z" /></svg> 批量测试本页`;
  }
};

async function load(){
  const seq = ++loadSeq;
  const reqSlotId = currentSlotId;
  const r=await fetch(`./api/nodes?slot_id=${encodeURIComponent(reqSlotId)}`); 
  const d=await r.json(); 
  if (seq !== loadSeq || reqSlotId !== currentSlotId) return;
  nodes=d.nodes||[]; 
  state=d.state||{}; 
  if (Array.isArray(d.slots)) {
    slots = d.slots;
  }
  if (state.slot_id && state.slot_id !== currentSlotId) {
    persistCurrentSlotId(state.slot_id);
  }
  
  stableSortNodes();
  updateCountryFilter();
  render();

  if (state.is_connecting) {
    startConnectionPolling();
  }
}

$("search").oninput=()=>{ currentPage = 1; render(); };
$("country_filter").onchange=()=>{ currentPage = 1; render(); };

$("residential_ip_lock").onclick=async()=>{
  const enable = !state.residential_ip_lock_enabled;
  const btn = $("residential_ip_lock");
  btn.disabled = true;
  try {
    const response = await fetch("./api/residential_ip_lock", {
      method: "POST",
      headers: {"Content-Type":"application/json"},
      body: JSON.stringify({enabled: enable, slot_id: currentSlotId})
    });
    const result = await response.json();
    if (!result.ok) {
      alert(result.error || "住宅 IP 锁定设置失败");
      return;
    }
    state = result.state || state;
    render();
  } catch(e) {
    alert("住宅 IP 锁定请求失败");
  } finally {
    btn.disabled = false;
    render();
  }
};

$("location_lock").onclick=async()=>{
  const enable = !state.location_lock_enabled;
  const activeNode = nodes.find(n => n.active || (state.active_openvpn_node_id && n.id === state.active_openvpn_node_id));
  if (enable && !activeNode) {
    alert("请先连接一个节点，再锁定位置");
    return;
  }

  const btn = $("location_lock");
  btn.disabled = true;
  try {
    const response = await fetch("./api/location_lock", {
      method: "POST",
      headers: {"Content-Type":"application/json"},
      body: JSON.stringify({enabled: enable, slot_id: currentSlotId})
    });
    const result = await response.json();
    if (!result.ok) {
      alert(result.error || "位置锁定设置失败");
      return;
    }
    state = result.state || state;
    render();
  } catch(e) {
    alert("位置锁定请求失败");
  } finally {
    btn.disabled = false;
    render();
  }
};

$("anti_disconnect_toggle").onclick=async()=>{
  const current = state.anti_disconnect_enabled !== false;
  const enable = !current;
  const btn = $("anti_disconnect_toggle");
  btn.disabled = true;
  try {
    const response = await fetch("./api/toggle_anti_disconnect", {
      method: "POST",
      headers: {"Content-Type":"application/json"},
      body: JSON.stringify({enabled: enable, slot_id: currentSlotId})
    });
    const result = await response.json();
    if (!result.ok) {
      alert(result.error || "防失联设置失败");
      return;
    }
    state.anti_disconnect_enabled = enable;
    renderAntiDisconnectButton();
    renderSortPriorityButton();
  } catch(e) {
    alert("防失联请求失败");
  } finally {
    btn.disabled = false;
  }
};

let sortPriorityDraft = {
  mode: "location",
  locations: [],
  asns: [],
  defaultLocations: [],
  defaultAsns: [],
};

function renderSortPriorityModalContent() {
  const locCol = $("priority_col_location");
  const asnCol = $("priority_col_asn");
  const locPill = $("priority_pill_location");
  const asnPill = $("priority_pill_asn");
  const isLoc = sortPriorityDraft.mode !== "asn";

  locCol.className = `priority-col ${isLoc ? "is-green" : "is-yellow"}`;
  asnCol.className = `priority-col ${isLoc ? "is-yellow" : "is-green"}`;
  locPill.textContent = isLoc ? "当前启用" : "点击切换启用";
  asnPill.textContent = isLoc ? "点击切换启用" : "当前启用";

  const renderList = (elId, items, type) => {
    const el = $(elId);
    if (!items || items.length === 0) {
      el.innerHTML = `<div style="color: var(--text-secondary); font-size: 13px; text-align: center; padding: 20px 0;">暂无数据</div>`;
      return;
    }
    el.innerHTML = items.map((item, idx) => `
      <div class="priority-item">
        <div class="priority-item-left">
          <span class="priority-rank">${idx + 1}</span>
          <span class="priority-name" title="${esc(item.name)}">${esc(item.name)}</span>
        </div>
        <div class="priority-item-right">
          <span class="priority-count">${item.count} 个</span>
          <button type="button" class="priority-move-btn" title="上移" ${idx === 0 ? "disabled" : ""} onclick="event.stopPropagation(); moveSortPriorityItem('${type}', ${idx}, -1)">↑</button>
          <button type="button" class="priority-move-btn" title="下移" ${idx === items.length - 1 ? "disabled" : ""} onclick="event.stopPropagation(); moveSortPriorityItem('${type}', ${idx}, 1)">↓</button>
        </div>
      </div>
    `).join("");
  };

  renderList("priority_list_location", sortPriorityDraft.locations, "location");
  renderList("priority_list_asn", sortPriorityDraft.asns, "asn");
}

function selectSortPriorityMode(mode) {
  if (mode !== "location" && mode !== "asn") return;
  sortPriorityDraft.mode = mode;
  renderSortPriorityModalContent();
}

function moveSortPriorityItem(type, index, delta) {
  const arr = type === "asn" ? sortPriorityDraft.asns : sortPriorityDraft.locations;
  const targetIdx = index + delta;
  if (targetIdx < 0 || targetIdx >= arr.length) return;
  const temp = arr[index];
  arr[index] = arr[targetIdx];
  arr[targetIdx] = temp;
  renderSortPriorityModalContent();
}

function resetSortPriorityToDefault() {
  sortPriorityDraft.locations = sortPriorityDraft.defaultLocations.map(x => ({...x}));
  sortPriorityDraft.asns = sortPriorityDraft.defaultAsns.map(x => ({...x}));
  renderSortPriorityModalContent();
}

function closeSortPriorityModal() {
  $("sort_priority_modal").style.display = "none";
}

async function saveSortPriority(enable) {
  const errEl = $("sort_priority_error");
  const saveBtn = $("sort_priority_save_btn");
  errEl.style.display = "none";
  saveBtn.disabled = true;
  try {
    const response = await fetch("./api/sort_priority", {
      method: "POST",
      headers: {"Content-Type": "application/json"},
      body: JSON.stringify({
        slot_id: currentSlotId,
        enabled: !!enable,
        mode: sortPriorityDraft.mode,
        locations: sortPriorityDraft.locations.map(x => x.name),
        asns: sortPriorityDraft.asns.map(x => x.name),
      })
    });
    const result = await response.json();
    if (!result.ok) {
      errEl.textContent = result.error || "保存失败";
      errEl.style.display = "block";
      return;
    }
    state = result.state || state;
    render();
    closeSortPriorityModal();
  } catch (e) {
    errEl.textContent = "保存排序优先请求失败";
    errEl.style.display = "block";
  } finally {
    saveBtn.disabled = false;
  }
}

$("sort_priority_btn").onclick=async()=>{
  if (state.anti_disconnect_enabled === false) {
    alert("请先开启防失联保护后再开启排序优先");
    return;
  }
  if (!state.location_lock_enabled) {
    alert("请先点击左侧「锁定国家」锁定目标国家后，再设置排序优先");
    return;
  }

  $("sort_priority_error").style.display = "none";
  $("sort_priority_columns").style.display = "none";
  $("sort_priority_loading").style.display = "block";
  $("sort_priority_country_badge").textContent = getLockDisplayLabel(nodes.find(n => n.active || n.id === state.active_openvpn_node_id)) || "当前国家";
  $("sort_priority_disable_btn").style.display = state.sort_priority_enabled ? "inline-block" : "none";
  $("sort_priority_modal").style.display = "flex";

  try {
    const response = await fetch("./api/sort_priority/scan", {
      method: "POST",
      headers: {"Content-Type": "application/json"},
      body: JSON.stringify({ slot_id: currentSlotId })
    });
    const result = await response.json();
    if (!result.ok) {
      $("sort_priority_loading").style.display = "none";
      $("sort_priority_error").textContent = result.error || "扫描失败";
      $("sort_priority_error").style.display = "block";
      return;
    }
    $("sort_priority_country_badge").textContent = `${result.country_label} · ${result.total_nodes} 个节点`;
    sortPriorityDraft = {
      mode: result.mode || "location",
      locations: result.locations || [],
      asns: result.asns || [],
      defaultLocations: result.default_locations || [],
      defaultAsns: result.default_asns || [],
    };
    $("sort_priority_loading").style.display = "none";
    $("sort_priority_columns").style.display = "grid";
    renderSortPriorityModalContent();
  } catch (e) {
    $("sort_priority_loading").style.display = "none";
    $("sort_priority_error").textContent = "扫描节点位置和 ASN 失败";
    $("sort_priority_error").style.display = "block";
  }
};

$("refresh").onclick=async()=>{ 
  $("refresh").disabled=true; 
  $("refresh").textContent="正在后台更新..."; 
  try{
    await fetch("./api/refresh_nodes",{
      method:"POST",
      headers:{"Content-Type":"application/json"},
      body:JSON.stringify({slot_id: currentSlotId})
    });
    await load();
  } catch(e){}
  setTimeout(()=>{
    $("refresh").disabled=false; 
    $("refresh").textContent="更新节点";
  }, 3000);
};
$("check").onclick=async()=>{ 
  $("check").disabled=true; 
  $("check").textContent="检测中..."; 
  try{
    await fetch("./api/check",{
      method:"POST",
      headers:{"Content-Type":"application/json"},
      body:JSON.stringify({slot_id: currentSlotId})
    });
    await load();
  } finally{$("check").disabled=false; $("check").textContent="立即检测补齐";}
};
$("btn_test_proxy").onclick = async () => {
  const btn = $("btn_test_proxy");
  const badge = $("proxy_status_badge");
  const ipVal = $("proxy_ip_val");
  const latVal = $("proxy_latency_val");
  
  btn.disabled = true;
  btn.innerHTML = `<span class="badge-pulse"></span>测试中...`;
  badge.className = "badge not_checked";
  badge.textContent = "检测中...";
  ipVal.textContent = "-";
  latVal.textContent = "";
  
  try {
    const response = await fetch("./api/test_proxy", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ slot_id: currentSlotId })
    });
    const result = await response.json();
    if (result.ok) {
      badge.className = "badge available";
      badge.textContent = "可用";
      ipVal.textContent = result.ip || "-";
      ipVal.style.cursor = (result.ip && result.ip !== "-") ? "pointer" : "default";
      
      const latencyClass = getLatencyClass(result.latency_ms);
      latVal.innerHTML = `<span class="latency-val ${latencyClass}" style="margin-left:8px;">${result.latency_ms} ms</span>`;
    } else {
      badge.className = "badge unavailable";
      badge.textContent = "不可用";
      ipVal.textContent = "-";
      ipVal.style.cursor = "default";
      latVal.innerHTML = `<span class="latency-val latency-poor" style="margin-left:8px; font-size:11px;" title="${esc(result.error)}">连接失败</span>`;
    }
  } catch (e) {
    badge.className = "badge unavailable";
    badge.textContent = "网络错误";
    ipVal.textContent = "-";
    ipVal.style.cursor = "default";
    latVal.innerHTML = `<span class="latency-val latency-poor" style="margin-left:8px; font-size:11px;">请求出错</span>`;
  } finally {
    btn.disabled = false;
    btn.innerHTML = `<svg xmlns="http://www.w3.org/2000/svg" style="width:16px; height:16px;" fill="none" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2"><path stroke-linecap="round" stroke-linejoin="round" d="M9 12l2 2 4-4m6 2a9 9 0 11-18 0 9 9 0 0118 0z" /></svg> 测试代理`;
  }
};

let proxyIpCopyTimer = null;
$("proxy_ip_val").onclick = async () => {
  const ip = ($("proxy_ip_val").textContent || "").trim();
  if (!ip || ip === "-" || state.is_connecting) return;
  let copied = false;
  if (navigator.clipboard && window.isSecureContext) {
    try {
      await navigator.clipboard.writeText(ip);
      copied = true;
    } catch (e) {}
  }
  if (!copied) {
    try {
      const ta = document.createElement("textarea");
      ta.value = ip;
      ta.style.position = "fixed";
      ta.style.left = "-9999px";
      document.body.appendChild(ta);
      ta.select();
      copied = document.execCommand("copy");
      document.body.removeChild(ta);
    } catch (e) {}
  }
  if (copied) {
    const tip = $("proxy_ip_copied");
    if (tip) {
      tip.style.display = "inline";
      if (proxyIpCopyTimer) clearTimeout(proxyIpCopyTimer);
      proxyIpCopyTimer = setTimeout(() => { tip.style.display = "none"; }, 1500);
    }
  }
};

// Admin dropdown toggle
const adminBtn = $("admin_btn");
const adminDropdown = $("admin_dropdown");
if (adminBtn && adminDropdown) {
  adminBtn.onclick = (e) => {
    e.stopPropagation();
    const isShow = adminDropdown.style.display === "block";
    adminDropdown.style.display = isShow ? "none" : "block";
  };
  document.addEventListener("click", () => {
    adminDropdown.style.display = "none";
  });
}

function openSettingsModal() {
  $("settings_error").style.display = "none";
  $("settings_success").style.display = "none";
  $("settings_form").reset();
  
  if (state) {
    $("settings_port").value = state.port || 8787;
    $("settings_suffix").value = state.secret_path || "EJsW2EeBo9lY";
  }
  
  $("settings_modal").style.display = "flex";
  $("admin_dropdown").style.display = "none";
}

function closeSettingsModal() {
  $("settings_modal").style.display = "none";
}

async function saveSettings(e) {
  e.preventDefault();
  const errorDivEl = $("settings_error");
  const successDiv = $("settings_success");
  const submitBtn = $("settings_submit_btn");
  
  errorDivEl.style.display = "none";
  successDiv.style.display = "none";
  
  const port = parseInt($("settings_port").value);
  const suffix = $("settings_suffix").value.trim();
  const newUsername = $("settings_new_username").value.trim();
  const newPassword = $("settings_new_password").value.trim();
  const currUsername = $("settings_curr_username").value.trim();
  const currPassword = $("settings_curr_password").value.trim();
  
  if (isNaN(port) || port < 1 || port > 65535) {
    errorDivEl.textContent = "端口范围必须在 1 至 65535 之间";
    errorDivEl.style.display = "block";
    return;
  }
  
  if (!/^[A-Za-z0-9]+$/.test(suffix)) {
    errorDivEl.textContent = "登录安全后缀仅能由英文字母和数字组成";
    errorDivEl.style.display = "block";
    return;
  }
  
  submitBtn.disabled = true;
  submitBtn.textContent = "正在保存...";
  
  try {
    const res = await fetch("./api/update_settings", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({
        port: port,
        secret_path: suffix,
        new_username: newUsername,
        new_password: newPassword,
        curr_username: currUsername,
        curr_password: currPassword
      })
    });
    
    const data = await res.json();
    if (res.ok && data.ok) {
      successDiv.textContent = "保存成功！页面将在 4 秒内自动跳转至新地址...";
      successDiv.style.display = "block";
      
      const inputs = $("settings_form").querySelectorAll("input, button");
      inputs.forEach(el => el.disabled = true);
      
      setTimeout(() => {
        const protocol = window.location.protocol;
        const host = window.location.hostname;
        window.location.href = `${protocol}//${host}:${port}/${suffix}/`;
      }, 4000);
    } else {
      errorDivEl.textContent = data.error || "保存失败，请检查输入";
      errorDivEl.style.display = "block";
      submitBtn.disabled = false;
      submitBtn.textContent = "保存修改";
    }
  } catch (err) {
    errorDivEl.textContent = "连接服务器失败，请稍后重试";
    errorDivEl.style.display = "block";
    submitBtn.disabled = false;
    submitBtn.textContent = "保存修改";
  }
}

async function logoutAdmin() {
  try {
    const res = await fetch("./api/logout", { method: "POST" });
    if (res.ok) {
      window.location.reload();
    }
  } catch (err) {
    console.error("退出登录失败", err);
    window.location.reload();
  }
}

// 页面加载时自动初始化数据
load();

// 每 10 秒在前台空闲时自动更新节点与状态，无需手动刷新页面
setInterval(async () => {
  if (typeof state !== "undefined" && !state.is_connecting && (!testingNodeIds || !testingNodeIds.size) && document.visibilityState === "visible") {
    const reqSlotId = currentSlotId;
    try {
      const r = await fetch(`./api/nodes?slot_id=${encodeURIComponent(reqSlotId)}`);
      const d = await r.json();
      if (reqSlotId !== currentSlotId) return;
      nodes = d.nodes || [];
      state = d.state || {};
      if (Array.isArray(d.slots)) slots = d.slots;
      stableSortNodes();
      render();
    } catch(e) {}
  }
}, 10000);
</script>
</body></html>"""

def check_proxy_health(port: int = LOCAL_PROXY_PORT, tun_dev: str = "tun0", host: str = LOCAL_PROXY_HOST) -> dict[str, Any]:
    # 1. 检测代理服务端口是否在监听
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    s.settimeout(1.5)
    try:
        s.connect((host, int(port)))
        s.close()
    except Exception as e:
        return {
            "ok": False,
            "error": f"代理服务未运行 (端口 {port} 连接失败，原因: {e})"
        }

    # 2. 检测虚拟网卡是否存在 (Linux 下)
    tun_path = Path(f"/sys/class/net/{tun_dev}")
    if sys.platform.startswith("linux") and not tun_path.exists():
        return {
            "ok": False,
            "error": f"VPN 虚拟网卡 ({tun_dev}) 未启用，请确保当前已成功连接 VPN 节点"
        }

    # 3. 使用 curl 通过本地 SOCKS5 代理接口测试 IP 与实际延迟
    cmd = [
        "curl", "-4", "-s",
        "-w", "\n%{time_total} %{http_code}",
        "-x", f"socks5h://{host}:{int(port)}",
        "http://ip.sb",
        "--max-time", "5"
    ]
    try:
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=6)
        if res.returncode == 0:
            lines = res.stdout.strip().splitlines()
            if len(lines) >= 2:
                ip = lines[0].strip()
                time_info = lines[1].strip().split()
                if len(time_info) == 2:
                    total_time_str, http_code = time_info
                    if http_code == "200" and ip:
                        latency_ms = int(float(total_time_str) * 1000)
                        return {"ok": True, "ip": ip, "latency_ms": latency_ms}

        # 如果 ip.sb 失败，使用备用地址 http://api.ipify.org
        cmd[7] = "http://api.ipify.org"
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=6)
        if res.returncode == 0:
            lines = res.stdout.strip().splitlines()
            if len(lines) >= 2:
                ip = lines[0].strip()
                time_info = lines[1].strip().split()
                if len(time_info) == 2:
                    total_time_str, http_code = time_info
                    if http_code == "200" and ip:
                        latency_ms = int(float(total_time_str) * 1000)
                        return {"ok": True, "ip": ip, "latency_ms": latency_ms}

        return {"ok": False, "error": f"出口连接测试失败 (curl 返回码: {res.returncode}, stderr: {res.stderr.strip()})"}
    except Exception as e:
        return {"ok": False, "error": f"出口连接测试异常: {e}"}

def _check_single_slot_health(slot: TunnelSlot) -> None:
    if slot.deleted or slot.is_connecting:
        return

    if slot.anti_disconnect_enabled and not slot.manual_disconnected and not slot.is_running():
        print(f"[代理守护:{slot.name}] 检测到当前没有活动的 VPN 连接，触发防失联守护引擎...", flush=True)
        trigger_anti_disconnect_failover("watchdog_no_active_connection", slot=slot)
        return

    if slot.is_running() and slot.active_openvpn_node_id:
        try_recover_original_lock(slot=slot)

    if not slot.active_openvpn_node_id and slot.manual_disconnected:
        return

    res = check_proxy_health(port=slot.port, tun_dev=slot.tun_dev, host=slot.host)
    if res["ok"]:
        set_slot_state(
            slot,
            proxy_ok=True,
            proxy_ip=res["ip"],
            proxy_latency_ms=res["latency_ms"],
            proxy_error=""
        )
        log_to_json("INFO", "Proxy", f"[{slot.name}:{slot.port}] 代理可用，IP: {res['ip']}, 延迟: {res['latency_ms']} ms")
    else:
        error_msg = res.get("error", "未知错误")
        if slot.active_openvpn_node_id:
            print(f"[警告:{slot.name}] {slot.port} 端口本地代理当前不可用！原因: {error_msg}", flush=True)
            log_to_json("WARNING", "Proxy", f"[{slot.name}:{slot.port}] 代理不可用: {error_msg}")
        set_slot_state(
            slot,
            proxy_ok=False,
            proxy_ip="-",
            proxy_latency_ms=0,
            proxy_error=error_msg
        )

        if slot.active_openvpn_node_id:
            failed_nid = slot.active_openvpn_node_id
            with lock:
                nodes = read_json(NODES_FILE, [])
                active_node = next((n for n in nodes if n.get("id") == failed_nid), None)
                if active_node:
                    mark_blacklisted(active_node, f"代理连通性检测失败: {error_msg}")
                    active_node["probe_status"] = "unavailable"
                    write_json(NODES_FILE, nodes)

            trigger_anti_disconnect_failover(f"proxy_health_failed: {error_msg}", slot=slot)

def background_proxy_checker() -> None:
    time.sleep(30)
    while True:
        try:
            for slot in get_all_slots():
                try:
                    _check_single_slot_health(slot)
                except Exception as e:
                    print(f"[错误:{slot.name}] 代理后台检测发生异常: {e}", flush=True)
                    log_to_json("ERROR", "Proxy", f"[{slot.name}] 检测守护线程发生异常: {e}")
        except Exception as e:
            print(f"[错误] 代理后台检测发生异常: {e}", flush=True)
            log_to_json("ERROR", "Proxy", f"检测守护线程发生异常: {e}")
        time.sleep(30)

def active_node_pinger() -> None:
    cached_by_slot: dict[str, tuple[str, str, int, int]] = {}
    while True:
        try:
            slots = get_all_slots()
            live_slot_ids = {s.id for s in slots}
            for sid in list(cached_by_slot.keys()):
                if sid not in live_slot_ids:
                    cached_by_slot.pop(sid, None)

            nodes_cache: Optional[list[dict[str, Any]]] = None
            for slot in slots:
                cur_id = slot.active_openvpn_node_id
                if slot.is_running() and cur_id:
                    info = cached_by_slot.get(slot.id, ("", "", 0, 0))
                    if info[0] != cur_id:
                        if nodes_cache is None:
                            nodes_cache = read_json(NODES_FILE, [])
                        node = next((n for n in nodes_cache if n.get("id") == cur_id), None)
                        if node:
                            info = (
                                cur_id,
                                str(node.get("ip") or node.get("remote_host") or ""),
                                parse_int(node.get("remote_port")),
                                parse_int(node.get("ping")),
                            )
                        else:
                            info = ("", "", 0, 0)
                        cached_by_slot[slot.id] = info
                    _, ip, port, fallback = info
                    if ip:
                        latency = vpn_utils.ping_latency_ms(ip, port, fallback)
                        if latency > 0:
                            slot.last_active_latency = latency
                            set_slot_state(slot, active_node_latency=f"{latency} ms")
                        else:
                            set_slot_state(slot, active_node_latency="检测超时")
                    else:
                        set_slot_state(slot, active_node_latency="检测超时")
                elif slot.is_connecting:
                    cached_by_slot[slot.id] = ("", "", 0, 0)
                    if not slot.active_node_latency or slot.active_node_latency in ("无活动连接", "未连接"):
                        set_slot_state(slot, active_node_latency="测试中...")
                else:
                    cached_by_slot[slot.id] = ("", "", 0, 0)
                    set_slot_state(slot, active_node_latency="无活动连接")
        except Exception as e:
            print(f"[ERROR] active_node_pinger error: {e}", flush=True)
        time.sleep(10)


class Handler(BaseHTTPRequestHandler):
    def get_secret_path(self) -> str:
        auth_file = DATA_DIR / "ui_auth.json"
        if not auth_file.exists():
            try:
                DATA_DIR.mkdir(exist_ok=True)
                auth_file.write_text(json.dumps({"secret_path": "EJsW2EeBo9lY"}), encoding="utf-8")
            except Exception:
                pass
            return "EJsW2EeBo9lY"
        try:
            creds = json.loads(auth_file.read_text(encoding="utf-8"))
            if "secret_path" in creds:
                return creds["secret_path"]
            elif "password" in creds:
                secret_path = creds["password"]
                try:
                    auth_file.write_text(json.dumps({"secret_path": secret_path}), encoding="utf-8")
                except Exception:
                    pass
                return secret_path
            return "EJsW2EeBo9lY"
        except Exception:
            return "EJsW2EeBo9lY"

    def is_authorized(self) -> bool:
        ui_cfg = load_ui_config()
        pwd = ui_cfg.get("password")
        if not pwd:
            return True
        
        cookie_header = self.headers.get("Cookie", "")
        cookies = {}
        if cookie_header:
            for item in cookie_header.split(";"):
                item = item.strip()
                if "=" in item:
                    k, v = item.split("=", 1)
                    cookies[k.strip()] = v.strip()
        
        session_token = cookies.get("session")
        if not session_token:
            return False
            
        with lock:
            exp_time = active_sessions.get(session_token)
            if exp_time is not None and exp_time > time.time():
                return True
        return False

    def validate_path(self) -> str:
        secret_path = self.get_secret_path()
        request_path = urllib.parse.urlsplit(self.path).path
        if not secret_path:
            return request_path
        if request_path == f"/{secret_path}":
            self.send_response(HTTPStatus.FOUND)
            self.send_header("Location", f"/{secret_path}/")
            self.end_headers()
            return ""
        prefix = f"/{secret_path}/"
        if request_path.startswith(prefix):
            return "/" + request_path[len(prefix):]
        self.send_response(HTTPStatus.NOT_FOUND)
        self.end_headers()
        return ""

    def log_message(self, format: str, *args: Any) -> None:
        print(f"[{self.log_date_time_string()}] {format % args}", flush=True)

    def send_bytes(self, body: bytes, content_type: str, status: HTTPStatus = HTTPStatus.OK) -> None:
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def send_json(self, data: Any, status: HTTPStatus = HTTPStatus.OK) -> None:
        self.send_bytes(json.dumps(data, ensure_ascii=False).encode("utf-8"), "application/json; charset=utf-8", status)

    def send_json_with_headers(self, data: Any, headers: dict[str, str], status: HTTPStatus = HTTPStatus.OK) -> None:
        body = json.dumps(data, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        for key, value in headers.items():
            self.send_header(key, value)
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self) -> None:
        effective_path = self.validate_path()
        if effective_path == "": return
        
        if not self.is_authorized():
            if effective_path in ("/", "/index.html"):
                self.send_bytes(LOGIN_HTML.encode("utf-8"), "text/html; charset=utf-8")
                return
            else:
                self.send_json({"error": "Unauthorized"}, HTTPStatus.UNAUTHORIZED)
                return
                
        if effective_path in ("/", "/index.html"):
            self.send_bytes(INDEX_HTML.encode("utf-8"), "text/html; charset=utf-8")
        elif effective_path == "/api/slots":
            nodes = read_json(NODES_FILE, [])
            self.send_json({"ok": True, "slots": get_slots_summary(nodes)})
        elif effective_path == "/api/nodes":
            query_params = urllib.parse.parse_qs(urllib.parse.urlsplit(self.path).query)
            req_slot_id = (query_params.get("slot_id") or [""])[0].strip()
            slot = get_slot(req_slot_id)
            all_slots = get_all_slots()
            nodes = read_json(NODES_FILE, [])
            slot_active_id = slot.active_openvpn_node_id
            active_node = next((n for n in nodes if slot_active_id and n.get("id") == slot_active_id), None)

            usage_map: dict[str, list[dict[str, Any]]] = {}
            for s in all_slots:
                if s.active_openvpn_node_id:
                    usage_map.setdefault(s.active_openvpn_node_id, []).append({
                        "id": s.id,
                        "index": s.index,
                        "name": s.name,
                        "port": s.port,
                    })

            if active_node:
                ip = active_node.get("ip") or active_node.get("remote_host")
                if ip:
                    now = time.time()
                    if now - slot.last_active_ping_time > 15.0:
                        slot.last_active_ping_time = now
                        def bg_ping(target_slot: TunnelSlot, ip_addr: str, port: int, fallback: int) -> None:
                            try:
                                latency = vpn_utils.ping_latency_ms(ip_addr, port, fallback)
                                if latency > 0:
                                    target_slot.last_active_latency = latency
                            except Exception:
                                pass
                        threading.Thread(
                            target=bg_ping,
                            args=(slot, ip, parse_int(active_node.get("remote_port")), parse_int(active_node.get("ping"))),
                            daemon=True
                        ).start()
                    if slot.last_active_latency > 0:
                        active_node["latency_ms"] = slot.last_active_latency

            stripped_nodes = []
            for n in nodes:
                stripped = n.copy()
                if "config_text" in stripped:
                    del stripped["config_text"]
                nid = stripped.get("id", "")
                stripped["active"] = bool(slot_active_id and nid == slot_active_id)
                stripped["used_by_slots"] = usage_map.get(nid, [])
                stripped_nodes.append(stripped)
            self.send_json({
                "nodes": stripped_nodes,
                "state": get_state(slot.id),
                "slots": get_slots_summary(nodes),
            })
        elif effective_path.startswith("/configs/"):
            filename = urllib.parse.unquote(effective_path.removeprefix("/configs/"))
            with lock:
                nodes = read_json(NODES_FILE, [])
                node = next((n for n in nodes if Path(n.get("config_file", "")).name == filename), None)
            cfg_text = get_node_config_text(node) if node else ""
            if cfg_text:
                self.send_bytes(cfg_text.encode("utf-8"), "application/x-openvpn-profile")
            else:
                self.send_json({"error": "not found"}, HTTPStatus.NOT_FOUND)
        else:
            self.send_json({"error": "not found"}, HTTPStatus.NOT_FOUND)

    def do_POST(self) -> None:
        effective_path = self.validate_path()
        if effective_path == "": return
        
        if effective_path == "/api/login":
            try:
                length = parse_int(self.headers.get("Content-Length"))
                payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}")
                input_pwd = str(payload.get("password") or "")
                input_uname = str(payload.get("username") or "")
                
                ui_cfg = load_ui_config()
                expected_pwd = ui_cfg.get("password", "")
                expected_uname = ui_cfg.get("username", "admin")
                
                if expected_pwd and input_pwd == expected_pwd and input_uname == expected_uname:
                    token = uuid.uuid4().hex
                    with lock:
                        active_sessions[token] = time.time() + 30 * 24 * 3600
                    secret_path = self.get_secret_path()
                    cookie_path = f"/{secret_path}/" if secret_path else "/"
                    self.send_json_with_headers(
                        {"ok": True, "redirect": "./"},
                        {"Set-Cookie": f"session={token}; Path={cookie_path}; HttpOnly; SameSite=Lax; Max-Age=2592000"},
                    )
                else:
                    self.send_json({"ok": False, "error": "用户名或密码不正确，请重新输入"}, HTTPStatus.FORBIDDEN)
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
            return

        if effective_path == "/api/logout":
            try:
                cookie_header = self.headers.get("Cookie", "")
                cookies = {}
                if cookie_header:
                    for item in cookie_header.split(";"):
                        item = item.strip()
                        if "=" in item:
                            k, v = item.split("=", 1)
                            cookies[k.strip()] = v.strip()
                session_token = cookies.get("session")
                if session_token:
                    with lock:
                        active_sessions.pop(session_token, None)
                secret_path = self.get_secret_path()
                cookie_path = f"/{secret_path}/" if secret_path else "/"
                self.send_response(HTTPStatus.OK)
                self.send_header("Content-Type", "application/json; charset=utf-8")
                self.send_header("Set-Cookie", f"session=; Path={cookie_path}; HttpOnly; SameSite=Lax; Max-Age=0; Expires=Thu, 01 Jan 1970 00:00:00 GMT")
                self.end_headers()
                self.wfile.write(json.dumps({"ok": True}).encode("utf-8"))
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
            return

        if not self.is_authorized():
            self.send_json({"error": "Unauthorized"}, HTTPStatus.UNAUTHORIZED)
            return

        if effective_path == "/api/update_settings":
            try:
                length = parse_int(self.headers.get("Content-Length"))
                payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}")
                
                curr_username = str(payload.get("curr_username") or "")
                curr_password = str(payload.get("curr_password") or "")
                
                new_port = payload.get("port")
                new_suffix = str(payload.get("secret_path") or "").strip()
                new_username = str(payload.get("new_username") or "").strip()
                new_password = str(payload.get("new_password") or "").strip()
                
                if not curr_username or not curr_password:
                    self.send_json({"ok": False, "error": "请输入当前账号和密码进行安全验证"}, HTTPStatus.FORBIDDEN)
                    return
                
                ui_cfg = load_ui_config()
                expected_uname = ui_cfg.get("username", "admin")
                expected_pwd = ui_cfg.get("password", "")
                
                if curr_username != expected_uname or curr_password != expected_pwd:
                    self.send_json({"ok": False, "error": "当前账号或密码不正确"}, HTTPStatus.FORBIDDEN)
                    return
                
                try:
                    new_port_int = int(new_port)
                    if not (1 <= new_port_int <= 65535):
                        raise ValueError()
                except (TypeError, ValueError):
                    self.send_json({"ok": False, "error": "端口范围必须是 1 至 65535"}, HTTPStatus.BAD_REQUEST)
                    return
                
                if not new_suffix or not re.match(r"^[A-Za-z0-9]+$", new_suffix):
                    self.send_json({"ok": False, "error": "安全后缀仅能由英文字母和数字组成"}, HTTPStatus.BAD_REQUEST)
                    return
                
                ui_cfg["port"] = new_port_int
                ui_cfg["secret_path"] = new_suffix
                if new_username:
                    ui_cfg["username"] = new_username
                if new_password:
                    ui_cfg["password"] = new_password
                
                auth_file = DATA_DIR / "ui_auth.json"
                with lock:
                    DATA_DIR.mkdir(exist_ok=True, parents=True)
                    auth_file.write_text(json.dumps(ui_cfg, ensure_ascii=False, indent=2), encoding="utf-8")
                
                self.send_json({"ok": True, "message": "配置更新成功，系统将在 2 秒内重启..."})
                
                def restart_server():
                    time.sleep(2)
                    print("[系统] 管理后台配置更新，进程即将退出以触发自动重启...", flush=True)
                    os._exit(0)
                
                threading.Thread(target=restart_server, daemon=True).start()
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
            return

        if effective_path == "/api/slots":
            try:
                length = parse_int(self.headers.get("Content-Length"))
                payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}") if length > 0 else {}
                port = payload.get("port")
                name = str(payload.get("name") or "").strip()
                new_slot = create_slot(port=port, name=name)
                nodes = read_json(NODES_FILE, [])
                self.send_json({
                    "ok": True,
                    "slot": new_slot.to_summary_dict({n["id"]: n for n in nodes if n.get("id")}),
                    "state": get_state(new_slot.id),
                    "slots": get_slots_summary(nodes),
                })
            except ValueError as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.BAD_REQUEST)
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
        elif effective_path == "/api/slots/delete":
            try:
                length = parse_int(self.headers.get("Content-Length"))
                payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}") if length > 0 else {}
                slot_id = str(payload.get("slot_id") or "").strip()
                delete_slot(slot_id)
                nodes = read_json(NODES_FILE, [])
                self.send_json({"ok": True, "slots": get_slots_summary(nodes)})
            except ValueError as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.BAD_REQUEST)
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
        elif effective_path == "/api/residential_ip_lock":
            try:
                length = parse_int(self.headers.get("Content-Length"))
                payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}") if length > 0 else {}
                slot = get_slot(payload.get("slot_id"))
                enabled = bool(payload.get("enabled"))
                set_residential_ip_lock(enabled, slot=slot)
                self.send_json({"ok": True, "state": get_state(slot.id)})
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
        elif effective_path == "/api/location_lock":
            try:
                length = parse_int(self.headers.get("Content-Length"))
                payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}") if length > 0 else {}
                slot = get_slot(payload.get("slot_id"))
                enabled = bool(payload.get("enabled"))
                if not enabled:
                    clear_location_lock(slot=slot)
                    self.send_json({"ok": True, "state": get_state(slot.id)})
                    return

                with lock:
                    nodes = read_json(NODES_FILE, [])
                    active_node = next((n for n in nodes if slot.active_openvpn_node_id and n.get("id") == slot.active_openvpn_node_id), None)

                if not active_node:
                    self.send_json({"ok": False, "error": "请先连接一个节点，再锁定位置"}, HTTPStatus.BAD_REQUEST)
                    return

                set_location_lock_from_node(active_node, slot=slot)
                self.send_json({"ok": True, "state": get_state(slot.id)})
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
        elif effective_path == "/api/check":
            try:
                length = parse_int(self.headers.get("Content-Length"))
                payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}") if length > 0 else {}
                slot_id = payload.get("slot_id")
                self.send_json({"ok": True, "message": maintain_valid_nodes(force=True, slot_id=slot_id)})
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
        elif effective_path == "/api/refresh_nodes":
            try:
                length = parse_int(self.headers.get("Content-Length"))
                payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}") if length > 0 else {}
                slot_id = payload.get("slot_id")
                threading.Thread(target=maintain_valid_nodes, args=(False, slot_id), daemon=True).start()
                self.send_json({"ok": True, "message": "已在后台启动节点更新流程"})
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
        elif effective_path == "/api/test_nodes":
            try:
                length = parse_int(self.headers.get("Content-Length"))
                payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}")
                node_ids = payload.get("ids", [])
                tested_nodes = test_multiple_nodes(node_ids)
                self.send_json({"ok": True, "nodes": tested_nodes})
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
        elif effective_path == "/api/disconnect":
            try:
                length = parse_int(self.headers.get("Content-Length"))
                payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}") if length > 0 else {}
                slot_id = payload.get("slot_id")
                disconnect_slot(slot_id=slot_id)
                self.send_json({"ok": True, "state": get_state(slot_id), "slots": get_slots_summary()})
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
        elif effective_path == "/api/connect":
            try:
                length = parse_int(self.headers.get("Content-Length"))
                payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}")
                slot = get_slot(payload.get("slot_id"))
                set_slot_state(slot, manual_disconnected=False)
                msg = connect_node(str(payload.get("id") or ""), update_location_lock=True, slot_id=slot.id)
                self.send_json({"ok": True, "message": msg, "state": get_state(slot.id), "slots": get_slots_summary()})
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
        elif effective_path == "/api/toggle_anti_disconnect":
            try:
                length = parse_int(self.headers.get("Content-Length"))
                payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}") if length > 0 else {}
                slot = get_slot(payload.get("slot_id"))
                current = bool(slot.anti_disconnect_enabled)
                enabled = bool(payload.get("enabled", not current))
                set_slot_state(
                    slot,
                    anti_disconnect_enabled=enabled,
                    last_check_message="已开启防失联保护策略" if enabled else "已关闭防失联保护策略",
                )
                if enabled and not slot.is_running() and not slot.manual_disconnected:
                    trigger_anti_disconnect_failover("user_enabled_anti_disconnect", slot=slot)
                self.send_json({"ok": True, "anti_disconnect_enabled": enabled, "state": get_state(slot.id)})
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
        elif effective_path == "/api/sort_priority/scan":
            try:
                length = parse_int(self.headers.get("Content-Length"))
                payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}") if length > 0 else {}
                slot = get_slot(payload.get("slot_id"))
                result = scan_location_sort_priority(slot=slot)
                self.send_json(result)
            except ValueError as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.BAD_REQUEST)
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
        elif effective_path == "/api/sort_priority":
            try:
                length = parse_int(self.headers.get("Content-Length"))
                payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}") if length > 0 else {}
                slot = get_slot(payload.get("slot_id"))
                enabled = bool(payload.get("enabled"))
                if enabled and slot.anti_disconnect_enabled is False:
                    self.send_json({"ok": False, "error": "请先开启防失联保护后再开启排序优先"}, HTTPStatus.BAD_REQUEST)
                    return
                if enabled and not slot.location_lock_enabled:
                    self.send_json({"ok": False, "error": "请先锁定国家后再开启排序优先"}, HTTPStatus.BAD_REQUEST)
                    return
                mode = str(payload.get("mode") or "location")
                if mode not in ("location", "asn"):
                    mode = "location"
                locations = [str(x).strip() for x in (payload.get("locations") or []) if str(x).strip()]
                asns = [str(x).strip() for x in (payload.get("asns") or []) if str(x).strip()]
                mode_label = "ASN 优先" if mode == "asn" else "位置优先"
                set_slot_state(
                    slot,
                    sort_priority_enabled=enabled,
                    sort_priority_mode=mode,
                    sort_priority_locations=locations,
                    sort_priority_asns=asns,
                    last_check_message=f"已开启防失联排序优先 ({mode_label})" if enabled else "已关闭防失联排序优先",
                )
                self.send_json({"ok": True, "state": get_state(slot.id)})
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
        elif effective_path == "/api/test_node":
            try:
                length = parse_int(self.headers.get("Content-Length"))
                payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}")
                node_id = str(payload.get("id") or "")
                updated_node = test_node_by_id(node_id)
                self.send_json({"ok": True, "node": updated_node})
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
        elif effective_path == "/api/test_proxy":
            try:
                length = parse_int(self.headers.get("Content-Length"))
                payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}") if length > 0 else {}
                slot = get_slot(payload.get("slot_id"))
                result = check_proxy_health(port=slot.port, tun_dev=slot.tun_dev, host=slot.host)
                if result["ok"]:
                    set_slot_state(
                        slot,
                        proxy_ok=True,
                        proxy_ip=result["ip"],
                        proxy_latency_ms=result["latency_ms"],
                        proxy_error=""
                    )
                else:
                    set_slot_state(
                        slot,
                        proxy_ok=False,
                        proxy_ip="-",
                        proxy_latency_ms=0,
                        proxy_error=result.get("error", "未知错误")
                    )
                self.send_json(result)
            except Exception as exc:
                self.send_json({"ok": False, "error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
        else:
            self.send_json({"error": "not found"}, HTTPStatus.NOT_FOUND)

class Tee:
    def __init__(self, file_path: str):
        Path(file_path).parent.mkdir(exist_ok=True, parents=True)
        self.file = open(file_path, "a", encoding="utf-8")
        self.stdout = sys.stdout

    def write(self, data: str) -> None:
        self.stdout.write(data)
        self.file.write(data)
        self.file.flush()

    def flush(self) -> None:
        self.stdout.flush()
        self.file.flush()

def main() -> None:
    ensure_dirs()
    migrate_nodes_file_strip_config_text()
    kill_existing_openvpn_processes()
    cleanup_all_policy_routing()
    previous_state = read_json(STATE_FILE, {})
    
    log_file = DATA_DIR / "vpngate.log"
    tee = Tee(str(log_file))
    sys.stdout = tee
    sys.stderr = tee

    init_slots_on_startup(previous_state)
    _sync_state_file({
        "api_url": API_URL,
        "target_valid_nodes": TARGET_VALID_NODES,
        "us_residential_target": US_RESIDENTIAL_TARGET,
        "us_residential_country_short": US_RESIDENTIAL_COUNTRY_SHORT,
        "fetch_interval_seconds": FETCH_INTERVAL_SECONDS,
        "check_interval_seconds": CHECK_INTERVAL_SECONDS,
        "last_fetch_status": "starting",
        "blacklisted_nodes": 0,
    })

    # Verify default gateway is listening
    print("[网关] 正在验证本地代理网关监听状态...", flush=True)
    gateway_ready = False
    for _ in range(15):
        s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        try:
            s.settimeout(0.5)
            s.connect((LOCAL_PROXY_HOST, LOCAL_PROXY_PORT))
            gateway_ready = True
            break
        except Exception:
            time.sleep(0.3)
        finally:
            try:
                s.close()
            except Exception:
                pass
            
    if gateway_ready:
        print(f"[网关] 代理网关已成功启动监听（共 {len(get_all_slots())} 个本地节点端口），启动同步与检测脚本...", flush=True)
    else:
        print("[警告] 代理网关启动超时，继续执行脚本...", flush=True)

    threading.Thread(target=collector_loop, daemon=True).start()
    threading.Thread(target=background_proxy_checker, daemon=True).start()
    threading.Thread(target=active_node_pinger, daemon=True).start()
    threading.Thread(target=memory_reclaim_loop, daemon=True).start()
    
    ui_cfg = load_ui_config()
    ui_host = ui_cfg.get("host", UI_HOST)
    ui_port = int(ui_cfg.get("port", UI_PORT))
    
    print(f"UI: http://{ui_host}:{ui_port}/", flush=True)
    for slot in get_all_slots():
        print(f"Proxy [{slot.name}]: http://{slot.host}:{slot.port} ({slot.tun_dev}, table {slot.route_table})", flush=True)
    ThreadingHTTPServer((ui_host, ui_port), Handler).serve_forever()

if __name__ == "__main__":
    main()
