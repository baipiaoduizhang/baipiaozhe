import os
import re
import json
import time
import hashlib
import threading
import base64
import sys
import socket
import urllib.request
import urllib.error
import urllib.parse
import ssl
import requests
import ftplib

try:
    from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
except ImportError:
    from http.server import HTTPServer as ThreadingHTTPServer, BaseHTTPRequestHandler

from base.spider import Spider as BaseSpider

_API_B64 = "aHR0cHM6Ly94bi0tcHktNXI1Y3k2MGQudG9wL2dq"
DATA_API = base64.b64decode(_API_B64).decode()

ALLOW_DOMAIN = ""
UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/199.0.0.0 Safari/537.3 6"
PUSH_FLAG = "__TB_PUSH__::"
PLAY_FLAG = "__TB_PLAY__::"
SHARE_FLAG = "__TB_SHARE__::"

LAST_CLASS_NAMES = {"其它", "其他", "其它分类", "其他分类"}

BROWSER_ONLY_NAMES = {"py生直链"}
BROWSER_ONLY_URL_KEYS = ("仓库.php",)

PY_OPS_PIC = "https://files.seeusercontent.com/2026/10/13/g0dS/1791894305322_edit_2712206973539.png"
PY_SOURCE_PIC = "https://files.seeusercontent.com/2026/10/15/Y7lq/p3-flow-imagex-signbyteimgcom_29.png"
GUIDE_IMAGE = "https://s2.loli.net/2025/05/27/WqbTuL3QcxZfRmN.jpg"
UPDATE_API = "https://xn--py-5r5cy60d.top/gx.json"
UPDATE_ENABLED = True
UPDATE_INTERVAL = 600

VERIFY_API = "https://xn--py-5r5cy60d.top/verify.php"
VERIFY_TIMEOUT = 10
VERIFY_CHALLENGE = True
VERIFY_REQUIRE_HTTPS = True
VERIFY_SSL_STRICT = True

RUNNING_FILENAME = "PY助手.py"
UPDATE_INSTALL_MODE = "replace"
UPDATE_INSTALL_TARGET = ""
UPDATE_TIMEOUT = 60

def _build_http_opener():
    try:
        handlers = [urllib.request.ProxyHandler({})]
        if not globals().get("VERIFY_SSL_STRICT", True):
            ctx = ssl.create_default_context()
            ctx.check_hostname = False
            ctx.verify_mode = ssl.CERT_NONE
            handlers.append(urllib.request.HTTPSHandler(context=ctx))
        return urllib.request.build_opener(*handlers)
    except Exception:
        return urllib.request.build_opener(urllib.request.ProxyHandler({}))

SHARE_PORT_START = 8099
SHARE_MAX_TRIES = 20
FILE_CHUNK = 64 * 1024

def _detect_storage_root():
    candidates = []
    external = str(os.environ.get("EXTERNAL_STORAGE", "")).strip()
    if external:
        candidates.append(external)
    candidates.extend(("/sdcard", "/storage/emulated/0", os.path.expanduser("~/storage/shared")))
    seen = set()
    for candidate in candidates:
        path = os.path.abspath(os.path.expanduser(candidate))
        real = os.path.realpath(path)
        if real in seen:
            continue
        seen.add(real)
        if os.path.isdir(path):
            return real
    return os.path.abspath(external or "/sdcard")

def _detect_local_base(storage_root):
    for name in ("tvbox", "TVBox"):
        path = os.path.realpath(os.path.join(storage_root, name))
        if os.path.isdir(path):
            return path
    return os.path.realpath(os.path.join(storage_root, "tvbox"))

STORAGE_ROOT = _detect_storage_root()
LOCAL_BASE = _detect_local_base(STORAGE_ROOT)
DEFAULT_PY_DIR = os.path.join(LOCAL_BASE, "py")
TV_DIR = os.path.join(STORAGE_ROOT, "TV")
ONLINE_UPDATE_JSON = os.path.join(TV_DIR, "py助手更新.json")
FENGLING_PATH = os.path.join(TV_DIR, "丰之玲.json")
SINGLE_PATH = os.path.join(TV_DIR, ".single_config.json")
SETTINGS_PATH = os.path.join(TV_DIR, "py_scan.settings.json")
CHECK_RESULTS_PATH = os.path.join(TV_DIR, "py_check_results.json")
RECV_FOLDER = os.path.join(STORAGE_ROOT, "Download", "PY助手")

class Spider(BaseSpider):

    VERSION = "v2.3.7"
    TID_PY_OPS = "__py_ops__"
    TID_PY_LIST = "__py_list__"

    RESCAN_ID = "__py_scan_rescan__"
    EDIT_DIR_ID = "__py_scan_edit_dir__"
    MANAGE_ID = "__py_scan_manage__"
    CHECK_UPDATE_ID = "__py_check_update__"
    CHECK_ALL_ID = "__py_scan_check_all__"
    VIEW_REPORT_ID = "__py_view_report__"
    FTP_ID = "__py_ftp_manager__"

    ACTION_RESCAN = "py_scan_rescan"
    ACTION_EDIT_DIR = "py_scan_edit_dir"
    ACTION_MANAGE_PY = "py_manage_files"
    ACTION_CHECK_UPDATE = "py_check_update"
    ACTION_PUSH_ONE_PREFIX = "py_push:"
    ACTION_WEB_OPEN_PREFIX = "web_open:"
    ACTION_BROWSER_OPEN_PREFIX = "browser_open:" 
    ACTION_CHECK_ALL = "py_scan_check_all"
    ACTION_VIEW_REPORT = "py_scan_view_report"
    ACTION_CHECK_ONE_PREFIX = "py_check:"
    
    ACTION_SEND = "py_send_file"
    ACTION_RECV = "py_recv_file"
    ACTION_FTP_MANAGER = "py_ftp_manager"

    VID_OPEN_PY = "13"
    ACTION_OPEN_PY = "py_open_file"

    MAX_SCAN_DEPTH = 8
    MAX_SCAN_FILES = 3000
    MAX_SOURCE_SIZE = 5 * 1024 * 1024
    CHECK_TIMEOUT = 5.0

    def getName(self):
        return "Py助手" + self.VERSION

    def isVideoFormat(self, url):
        return False

    def manualVideoCheck(self):
        return False

    def init(self, extend=""):
        if getattr(self, "_inited", False):
            return
        self._inited = True

        self.session = requests.Session()
        self.session.headers.update({"User-Agent": UA})
        self._cache = None
        self._cur_url = ""
        self._cur_name = ""

        self.lock = threading.RLock()
        self.scan_dir = DEFAULT_PY_DIR
        self.py_sources = []
        self._py_status = self._empty_py_status()
        self._dialog_refs = []

        self._last_update_check = 0.0
        self._guide_bytes = None
        self._guide_lock = threading.Lock()
        
        self.check_results = {}
        self.check_state = {
            "status": "idle", "dialog": None, "results": [],
            "total": 0, "done": 0, "current": "",
        }

        self._send_server = None
        self._send_port = 0
        self._send_file_path = ""
        self._send_file_name = ""
        self._last_recv_addr = ""

        self._ftp_conn = None
        self._ftp_op_lock = threading.RLock()
        self._ftp_host = ""
        self._ftp_port = 21
        self._ftp_user = ""
        self._ftp_password = ""
        self._ftp_last_host = ""
        self._ftp_last_port = "21"
        self._ftp_last_user = ""

        self._load_settings()
        self._load_check_results()
        try:
            self._refresh()
        except Exception as exc:
            self._py_status["warnings"].append("启动扫描失败: {}".format(exc))

        try:
            self._check_update()
        except Exception:
            pass

        try:
            threading.Thread(target=self._preload_guide_image).start()
        except Exception:
            pass

    def destroy(self):
        try:
            self._stop_send_server()
        except Exception:
            pass
        try:
            self._ftp_disconnect()
        except Exception:
            pass
        return "destroy"

    def _ensure_inited(self):
        if not getattr(self, "_inited", False):
            self.init("")

    def _preload_guide_image(self):
        try:
            with self._guide_lock:
                if self._guide_bytes:
                    return
            req = urllib.request.Request(GUIDE_IMAGE, headers={"User-Agent": UA})
            opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
            with opener.open(req, timeout=8) as r:
                data = r.read()
            with self._guide_lock:
                self._guide_bytes = data
        except Exception:
            pass

    def _get_guide_bytes(self):
        with self._guide_lock:
            if self._guide_bytes:
                return self._guide_bytes
        try:
            req = urllib.request.Request(GUIDE_IMAGE, headers={"User-Agent": UA})
            opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
            with opener.open(req, timeout=8) as r:
                data = r.read()
            with self._guide_lock:
                self._guide_bytes = data
            return data
        except Exception:
            return None

    def _show_toast(self, msg):
        try:
            from java import dynamic_proxy, jclass
            from java.lang import Runnable
        except Exception:
            return
        try:
            activity = self._current_android_activity(jclass)
        except Exception:
            return

        class UIR(dynamic_proxy(Runnable)):
            def run(self):
                try:
                    Toast = jclass("android.widget.Toast")
                    Toast.makeText(activity, msg, Toast.LENGTH_LONG).show()
                except Exception:
                    pass
        activity.runOnUiThread(UIR())

    def _parse_version(self, v):
        v = str(v or "").strip().lstrip("vV")
        parts = re.split(r"[.\-_]", v)
        nums = []
        for p in parts:
            try:
                nums.append(int(p))
            except Exception:
                m = re.match(r"\d+", p)
                nums.append(int(m.group()) if m else 0)
        return nums or [0]

    def _is_newer(self, remote, local):
        r = self._parse_version(remote)
        l = self._parse_version(local)
        n = max(len(r), len(l))
        r = r + [0] * (n - len(r))
        l = l + [0] * (n - len(l))
        return r > l

    def _check_update(self, force_check=False, is_manual=False):
        if not UPDATE_ENABLED:
            if is_manual:
                self._show_toast("功能未启用")
            return
        if not UPDATE_API or "example.com" in UPDATE_API:
            return
        now = time.time()
        if not force_check and now - getattr(self, "_last_update_check", 0.0) < UPDATE_INTERVAL:
            return
        self._last_update_check = now

        def work():
            try:
                self._auto_apply_online_update()
            except Exception:
                pass
            try:
                req = urllib.request.Request(UPDATE_API, headers={"User-Agent": UA})
                opener = _build_http_opener()
                with opener.open(req, timeout=6) as r:
                    raw = r.read().decode("utf-8", errors="ignore")
                data = json.loads(raw)
                if not isinstance(data, dict):
                    return
                remote_ver = str(data.get("version", "")).strip()
                if not remote_ver:
                    return
                if str(remote_ver).strip() == str(self.VERSION).strip():
                    if is_manual:
                        self._show_toast("当前已是最新版本 ({})".format(self.VERSION))
                    return
                changelog = data.get("changelog") or data.get("content") or data.get("desc") or ""
                force = bool(data.get("force", False))

                def pick(*keys):
                    for k in keys:
                        v = data.get(k)
                        if isinstance(v, dict):
                            for kk in ("url", "value", "code", "link"):
                                if str(v.get(kk, "")).strip():
                                    return str(v.get(kk)).strip()
                        if v is not None and str(v).strip():
                            return str(v).strip()
                    return ""

                image_url = pick("image", "img", "pic", "photo", "banner", "guide")

                self._show_update_dialog(remote_ver, str(changelog), force, image_url)
            except Exception as e:
                pass
        threading.Thread(target=work).start()

    def _show_update_dialog(self, remote_ver, changelog, force=False, image_url=""):
        try:
            if time.time() < getattr(self, "_update_prompt_block_until", 0):
                return
        except Exception:
            pass
        self._update_prompt_block_until = time.time() + 1800
        try:
            from java import dynamic_proxy, jclass
            from java.lang import Runnable
        except Exception as e:
            return
        try:
            activity = self._current_android_activity(jclass)
        except Exception as e:
            return

        owner = self
        VERSION_LOCAL = self.VERSION
        REMOTE_VER = remote_ver
        CHANGELOG = changelog
        FORCE = force
        state = {
            "edit": None,
            "dialog": None,
            "image": None,
            "downloading": False,
            "verifying": False,
        }

        def build_and_show():
            try:
                Dialog = jclass("android.app.Dialog")
                LayoutParams = jclass("android.view.WindowManager$LayoutParams")
                LinearLayout = jclass("android.widget.LinearLayout")
                FrameLayout = jclass("android.widget.FrameLayout")
                TextView = jclass("android.widget.TextView")
                ScrollView = jclass("android.widget.ScrollView")
                EditText = jclass("android.widget.EditText")
                ImageView = jclass("android.widget.ImageView")
                ScaleType = jclass("android.widget.ImageView$ScaleType")
                OnClickListener = jclass("android.view.View$OnClickListener")
                KeyListener = jclass("android.content.DialogInterface$OnKeyListener")
                KeyEvent = jclass("android.view.KeyEvent")
                Toast = jclass("android.widget.Toast")
                Color = jclass("android.graphics.Color")
                GD = jclass("android.graphics.drawable.GradientDrawable")
                CD = jclass("android.graphics.drawable.ColorDrawable")
                Gravity = jclass("android.view.Gravity")
                Typeface = jclass("android.graphics.Typeface")
                InputType = jclass("android.text.InputType")

                dm = activity.getResources().getDisplayMetrics()
                density = dm.density
                sh = dm.heightPixels
                sw = dm.widthPixels

                def dp(v):
                    return int(round(density * v))

                COLOR_PRIMARY = Color.parseColor("#4A90E2")
                COLOR_BG_SOFT = Color.parseColor("#F0F4FA")
                COLOR_TEXT_MAIN = Color.parseColor("#1F2937")
                COLOR_TEXT_SUB = Color.parseColor("#6B7280")
                COLOR_WHITE = Color.parseColor("#FFFFFF")

                def round_bg(color, radius_dp):
                    g = GD()
                    g.setShape(GD.RECTANGLE)
                    g.setColor(color)
                    g.setCornerRadius(float(dp(radius_dp)))
                    return g

                def toast(msg):
                    try:
                        Toast.makeText(activity, str(msg), Toast.LENGTH_SHORT).show()
                    except Exception:
                        pass

                def run_ui(fn):
                    class UR(dynamic_proxy(Runnable)):
                        def run(self):
                            try:
                                fn()
                            except Exception:
                                pass
                    try:
                        activity.runOnUiThread(UR())
                    except Exception:
                        pass

                dialog = Dialog(activity)
                dialog.requestWindowFeature(1)
                w = dialog.getWindow()
                w.setBackgroundDrawable(CD(Color.TRANSPARENT))
                w.setGravity(Gravity.CENTER)
                dialog.setCanceledOnTouchOutside(False)
                dialog.setCancelable(False)
                state["dialog"] = dialog

                card = LinearLayout(activity)
                card.setOrientation(LinearLayout.VERTICAL)
                card.setBackground(round_bg(COLOR_WHITE, 18))
                card.setPadding(dp(22), dp(22), dp(22), dp(18))

                header = LinearLayout(activity)
                header.setOrientation(LinearLayout.HORIZONTAL)
                header.setGravity(Gravity.CENTER_VERTICAL)

                icon_wrap = FrameLayout(activity)
                icon_wrap.setLayoutParams(LinearLayout.LayoutParams(dp(46), dp(46)))
                icon_wrap.setBackground(round_bg(COLOR_PRIMARY, 23))

                icon_tv = TextView(activity)
                icon_tv.setText("↑")
                icon_tv.setTextSize(22)
                icon_tv.setTextColor(COLOR_WHITE)
                icon_tv.setGravity(Gravity.CENTER)
                icon_wrap.addView(icon_tv, FrameLayout.LayoutParams(-1, -1, Gravity.CENTER))
                header.addView(icon_wrap)

                title_box = LinearLayout(activity)
                title_box.setOrientation(LinearLayout.VERTICAL)
                lp = LinearLayout.LayoutParams(0, -2, 1.0)
                lp.setMargins(dp(14), 0, 0, 0)
                title_box.setLayoutParams(lp)

                title_tv = TextView(activity)
                title_tv.setText("发现新版本")
                title_tv.setTextSize(18)
                title_tv.setTextColor(COLOR_TEXT_MAIN)
                try:
                    title_tv.setTypeface(None, Typeface.BOLD)
                except Exception:
                    pass
                title_box.addView(title_tv)

                sub_tv = TextView(activity)
                sub_tv.setText("输入验证码后可升级")
                sub_tv.setTextSize(12)
                sub_tv.setTextColor(COLOR_TEXT_SUB)
                sub_tv.setPadding(0, dp(4), 0, 0)
                title_box.addView(sub_tv)
                header.addView(title_box)
                card.addView(header)

                ver_box = LinearLayout(activity)
                ver_box.setOrientation(LinearLayout.HORIZONTAL)
                ver_box.setGravity(Gravity.CENTER_VERTICAL)
                ver_box.setBackground(round_bg(COLOR_BG_SOFT, 12))
                ver_box.setPadding(dp(16), dp(14), dp(16), dp(14))
                lp = LinearLayout.LayoutParams(-1, -2)
                lp.setMargins(0, dp(18), 0, 0)
                ver_box.setLayoutParams(lp)

                old_tv = TextView(activity)
                old_tv.setText(VERSION_LOCAL)
                old_tv.setTextSize(15)
                old_tv.setTextColor(COLOR_TEXT_SUB)

                arrow_tv = TextView(activity)
                arrow_tv.setText("  →  ")
                arrow_tv.setTextSize(15)
                arrow_tv.setTextColor(COLOR_TEXT_SUB)

                new_tv = TextView(activity)
                new_tv.setText(REMOTE_VER)
                new_tv.setTextSize(15)
                new_tv.setTextColor(COLOR_PRIMARY)
                try:
                    new_tv.setTypeface(None, Typeface.BOLD)
                except Exception:
                    pass

                ver_box.addView(old_tv)
                ver_box.addView(arrow_tv)
                ver_box.addView(new_tv)
                card.addView(ver_box)

                sec_title = TextView(activity)
                sec_title.setText("更新内容")
                sec_title.setTextSize(13)
                sec_title.setTextColor(COLOR_TEXT_MAIN)
                try:
                    sec_title.setTypeface(None, Typeface.BOLD)
                except Exception:
                    pass
                sec_title.setPadding(0, dp(18), 0, dp(8))
                card.addView(sec_title)

                sv = ScrollView(activity)
                lp = LinearLayout.LayoutParams(-1, int(sh * 0.16))
                sv.setLayoutParams(lp)
                sv.setBackground(round_bg(COLOR_BG_SOFT, 10))
                sv.setPadding(dp(14), dp(12), dp(14), dp(12))

                msg_tv = TextView(activity)
                msg_tv.setText(CHANGELOG or "（无更新说明）")
                msg_tv.setTextSize(13)
                msg_tv.setTextColor(COLOR_TEXT_SUB)
                try:
                    msg_tv.setLineSpacing(dp(5), 1.0)
                except Exception:
                    pass
                sv.addView(msg_tv)
                card.addView(sv)

                edit = EditText(activity)
                edit.setSingleLine(True)
                edit.setHint("请输入验证码")
                edit.setTextSize(14)
                edit.setTextColor(COLOR_TEXT_MAIN)
                try:
                    edit.setHintTextColor(COLOR_TEXT_SUB)
                except Exception:
                    pass
                try:
                    edit.setInputType(InputType.TYPE_CLASS_TEXT)
                except Exception:
                    pass
                edit.setBackground(round_bg(COLOR_BG_SOFT, 12))
                edit.setPadding(dp(16), dp(12), dp(16), dp(12))
                lp = LinearLayout.LayoutParams(-1, dp(46))
                lp.setMargins(0, dp(12), 0, 0)
                edit.setLayoutParams(lp)
                card.addView(edit)
                state["edit"] = edit

                tip = TextView(activity)
                tip.setText("验证码请在倒班小程序内搜索「丰之玲福利密码」获取")
                tip.setTextSize(11)
                tip.setTextColor(COLOR_TEXT_SUB)
                tip.setPadding(dp(4), dp(8), 0, 0)
                card.addView(tip)

                def verify_then(callback):
                    try:
                        code = str(edit.getText().toString()).strip()
                    except Exception:
                        code = ""
                    if not code:
                        toast("请先输入验证码")
                        return
                    if state["verifying"]:
                        return
                    state["verifying"] = True

                    progress = [None]

                    def open_progress():
                        try:
                            ProgressDialog = jclass("android.app.ProgressDialog")
                            p = ProgressDialog(activity)
                            p.setTitle("正在验证")
                            p.setMessage("校验验证码…")
                            p.setProgressStyle(ProgressDialog.STYLE_SPINNER)
                            p.setCancelable(False)
                            p.show()
                            progress[0] = p
                        except Exception:
                            pass

                    def close_progress():
                        try:
                            if progress[0] is not None:
                                progress[0].dismiss()
                        except Exception:
                            pass

                    def finish(ok, url, msg):
                        state["verifying"] = False
                        close_progress()
                        if ok:
                            try:
                                callback(url)
                            except Exception:
                                pass
                        else:
                            toast(msg or "验证码不正确")
                            try:
                                edit.requestFocus()
                            except Exception:
                                pass

                    def work():
                        try:
                            ok, url, msg = owner._verify_code_remote(code)
                        except Exception as exc:
                            msg = str(exc)
                            low = msg.lower()
                            if "certificate_verify_failed" in low or "certificate verify failed" in low:
                                msg = ("证书校验失败：域名和主机证书不匹配。"
                                       "请改用主机自带的域名，或把 VERIFY_SSL_STRICT 改成 False")
                            ok, url, msg = False, "", msg
                        run_ui(lambda: finish(ok, url, msg))

                    open_progress()
                    threading.Thread(target=work, daemon=True).start()

                btn_box = LinearLayout(activity)
                btn_box.setOrientation(LinearLayout.HORIZONTAL)
                btn_box.setGravity(Gravity.CENTER_VERTICAL)
                lp = LinearLayout.LayoutParams(-1, -2)
                lp.setMargins(0, dp(16), 0, 0)
                btn_box.setLayoutParams(lp)

                close_tv = TextView(activity)
                close_tv.setText("本地包更新")
                close_tv.setTextSize(15)
                close_tv.setTextColor(COLOR_TEXT_SUB)
                close_tv.setGravity(Gravity.CENTER)
                close_tv.setBackground(round_bg(COLOR_BG_SOFT, 24))
                close_tv.setClickable(True)
                lp = LinearLayout.LayoutParams(0, dp(46), 1.0)
                lp.setMargins(0, 0, dp(6), 0)
                close_tv.setLayoutParams(lp)

                def on_local(url):
                    if not url:
                        toast("验证通过，但接口未返回下载地址")
                        return
                    if state["downloading"]:
                        return
                    owner._start_update_download(url, REMOTE_VER, dialog, state, "replace")

                class CloseClick(dynamic_proxy(OnClickListener)):
                    def onClick(self, v):
                        verify_then(on_local)
                close_tv.setOnClickListener(CloseClick())
                btn_box.addView(close_tv)

                update_tv = TextView(activity)
                update_tv.setText("在线更新")
                update_tv.setTextSize(15)
                update_tv.setTextColor(COLOR_WHITE)
                update_tv.setGravity(Gravity.CENTER)
                try:
                    update_tv.setTypeface(None, Typeface.BOLD)
                except Exception:
                    pass
                update_tv.setBackground(round_bg(COLOR_PRIMARY, 24))
                update_tv.setClickable(True)
                lp = LinearLayout.LayoutParams(0, dp(46), 1.0)
                lp.setMargins(dp(6), 0, 0, 0)
                update_tv.setLayoutParams(lp)

                def on_update(url):
                    if not url:
                        toast("验证通过，但接口未返回下载地址")
                        return
                    if state["downloading"]:
                        return
                    try:
                        dialog.dismiss()
                    except Exception:
                        pass
                    ok, msg = owner._write_online_update_json(url, REMOTE_VER, CHANGELOG)
                    toast(msg)

                class UpdateClick(dynamic_proxy(OnClickListener)):
                    def onClick(self, v):
                        verify_then(on_update)
                update_tv.setOnClickListener(UpdateClick())
                btn_box.addView(update_tv)
                card.addView(btn_box)

                try:
                    class BackBlock(dynamic_proxy(KeyListener)):
                        def onKey(self, dlg, key_code, event):
                            try:
                                if key_code == KeyEvent.KEYCODE_BACK:
                                    toast("请先输入正确的验证码")
                                    return True
                            except Exception:
                                pass
                            return False
                    dialog.setOnKeyListener(BackBlock())
                except Exception:
                    pass

                dialog.setContentView(card)
                target_w = int(sw * 0.88)
                max_w = dp(400)
                if target_w > max_w:
                    target_w = max_w
                w.setLayout(target_w, LayoutParams.WRAP_CONTENT)
                dialog.show()
                owner._dialog_refs.append(dialog)
                owner._dialog_refs = owner._dialog_refs[-8:]

            except Exception as e:
                pass

        class UIR(dynamic_proxy(Runnable)):
            def run(self):
                build_and_show()
        activity.runOnUiThread(UIR())

    def _verify_code_remote(self, code):
        api = str(VERIFY_API or "").strip()
        if not api or "你的" in api:
            return False, "", "未配置校验接口 VERIFY_API"
        if VERIFY_REQUIRE_HTTPS and api.lower().startswith("http://"):
            if "127.0.0.1" not in api and "localhost" not in api:
                return False, "", "接口必须用 HTTPS，请在 VERIFY_API 换成 https 地址"

        def _ascii_url(u):
            u = str(u or "").strip()
            try:
                u.encode("ascii")
                return u
            except Exception:
                return urllib.parse.quote(u, safe=":/?#[]@!$&'()*+,;=%")

        api = _ascii_url(api)

        opener = _build_http_opener()
        headers = {
            "Accept": "application/json",
            "User-Agent": UA,
            "Connection": "close",
        }

        def parse(raw):
            try:
                data = json.loads(raw)
            except Exception:
                return False, "", "接口返回格式错误"
            if not isinstance(data, dict):
                return False, "", "接口返回格式错误"
            ok = data.get("ok")
            if ok is None:
                ok = data.get("success", data.get("valid", False))
            if ok not in (True, 1, "1", "true", "True"):
                msg = str(data.get("msg") or data.get("message") or data.get("error") or "验证码不正确")
                return False, "", msg
            url = ""
            for key in ("url", "download", "download_url", "link"):
                v = data.get(key)
                if isinstance(v, dict):
                    for kk in ("url", "link", "value"):
                        if str(v.get(kk, "")).strip():
                            url = str(v.get(kk)).strip()
                            break
                elif v is not None and str(v).strip():
                    url = str(v).strip()
                if url:
                    break
            if not url.lower().startswith(("http://", "https://")):
                return False, "", "接口未返回有效下载地址"
            return True, url, ""

        if VERIFY_CHALLENGE:
            sep = "&" if "?" in api else "?"
            nonce_url = api + sep + "action=nonce&_t={}".format(int(time.time() * 1000))
            req = urllib.request.Request(nonce_url, headers=headers)
            with opener.open(req, timeout=VERIFY_TIMEOUT) as r:
                raw = r.read().decode("utf-8", errors="ignore")
            try:
                info = json.loads(raw)
            except Exception:
                return False, "", "接口返回格式错误"
            nonce = str(info.get("nonce") or "").strip()
            ts = str(info.get("ts") or "").strip()
            if not nonce or not ts:
                return False, "", "接口未返回挑战值"
            proof = hashlib.sha256(
                "{}|{}|{}".format(nonce, ts, str(code)).encode("utf-8")
            ).hexdigest()
            body = urllib.parse.urlencode({"nonce": nonce, "ts": ts, "proof": proof}).encode("utf-8")
            req = urllib.request.Request(
                api, data=body,
                headers=dict(headers, **{"Content-Type": "application/x-www-form-urlencoded; charset=utf-8"}),
                method="POST",
            )
            with opener.open(req, timeout=VERIFY_TIMEOUT) as r:
                raw = r.read().decode("utf-8", errors="ignore")
            return parse(raw)

        body = urllib.parse.urlencode({"code": str(code)}).encode("utf-8")
        req = urllib.request.Request(
            api, data=body,
            headers=dict(headers, **{"Content-Type": "application/x-www-form-urlencoded; charset=utf-8"}),
            method="POST",
        )
        with opener.open(req, timeout=VERIFY_TIMEOUT) as r:
            raw = r.read().decode("utf-8", errors="ignore")
        return parse(raw)

    def _load_remote_bitmap(self, url, image_view):
        try:
            from java import dynamic_proxy, jclass
            from java.lang import Runnable
        except Exception:
            return
        owner_img = image_view

        def work():
            try:
                req = urllib.request.Request(url, headers={"User-Agent": UA})
                opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
                with opener.open(req, timeout=10) as r:
                    data = r.read()
                BitmapFactory = jclass("android.graphics.BitmapFactory")
                bmp = BitmapFactory.decodeByteArray(data, 0, len(data))
                if bmp is None:
                    class Hide(dynamic_proxy(Runnable)):
                        def run(self):
                            try:
                                owner_img.setVisibility(8)
                            except Exception:
                                pass
                    try:
                        owner_img.post(Hide())
                    except Exception:
                        pass
                    return

                class SetBitmap(dynamic_proxy(Runnable)):
                    def run(self):
                        try:
                            owner_img.setImageBitmap(bmp)
                        except Exception:
                            pass
                try:
                    owner_img.post(SetBitmap())
                except Exception:
                    pass
            except Exception:
                class Hide2(dynamic_proxy(Runnable)):
                    def run(self):
                        try:
                            owner_img.setVisibility(8)
                        except Exception:
                            pass
                try:
                    owner_img.post(Hide2())
                except Exception:
                    pass
        threading.Thread(target=work, daemon=True).start()

    def _resolve_install_target(self):
        target = str(UPDATE_INSTALL_TARGET or "").strip()
        if target:
            return os.path.realpath(os.path.abspath(os.path.expanduser(target)))

        by_name = self._find_py_by_name(RUNNING_FILENAME)
        if by_name:
            return by_name

        cands = []
        try:
            if os.path.isdir(RECV_FOLDER):
                for n in os.listdir(RECV_FOLDER):
                    if not n.lower().endswith(".py"):
                        continue
                    full = os.path.join(RECV_FOLDER, n)
                    try:
                        if not os.path.isfile(full):
                            continue
                        with open(full, "rb") as fp:
                            head = fp.read(120 * 1024)
                        if b"class Spider" in head:
                            cands.append(full)
                    except Exception:
                        continue
        except Exception:
            pass

        best = None
        if cands:
            same = []
            for f in cands:
                try:
                    with open(f, "rb") as fp:
                        head = fp.read(150 * 1024).decode("utf-8", "ignore")
                    if 'VERSION = "{}"'.format(self.VERSION) in head:
                        same.append(f)
                except Exception:
                    continue
            pool = same or cands
            pool.sort(key=lambda p: os.path.getmtime(p), reverse=True)
            best = pool[0]

        if not best:
            try:
                here = os.path.realpath(os.path.abspath(str(__file__)))
                if os.path.isfile(here):
                    best = here
            except Exception:
                best = None

        try:
            os.makedirs(LOCAL_BASE, exist_ok=True)
            with open(os.path.join(LOCAL_BASE, "py_update_locate.txt"), "w") as fp:
                fp.write("目录: {}\n".format(RECV_FOLDER))
                fp.write("候选: {}\n".format("\n".join(cands) if cands else "（无）"))
                fp.write("最终: {}\n".format(best or "（没找到）"))
        except Exception:
            pass

        return os.path.realpath(best) if best else ""

    def _py_roots(self):
        roots = []
        for d in (RECV_FOLDER, DEFAULT_PY_DIR, LOCAL_BASE,
                  os.path.join(STORAGE_ROOT, "Download"), STORAGE_ROOT,
                  "/storage/emulated/0", "/sdcard"):
            try:
                if d and os.path.isdir(d) and d not in roots:
                    roots.append(d)
            except Exception:
                continue
        return roots

    def _find_py_by_name(self, name):
        hits = []
        for root in self._py_roots():
            scanned = 0
            base_depth = root.rstrip("/").count("/")
            try:
                for dirpath, dirnames, filenames in os.walk(root):
                    scanned += 1
                    if scanned > 1200:
                        break
                    if dirpath.rstrip("/").count("/") - base_depth >= 4:
                        dirnames[:] = []
                        continue
                    dirnames[:] = [d for d in dirnames
                                   if not d.startswith(".") and d.lower() not in
                                   ("obb", "cache", "code_cache", "lib", "files")]
                    for n in filenames:
                        if n == name:
                            full = os.path.join(dirpath, n)
                            try:
                                if os.path.getsize(full) > 20000:
                                    hits.append(full)
                            except Exception:
                                continue
            except Exception:
                continue
        if not hits:
            return ""
        hits.sort(key=lambda p: os.path.getmtime(p), reverse=True)
        return os.path.realpath(hits[0])

    def _list_local_py(self, limit=30):
        found = []
        for root in self._py_roots():
            scanned = 0
            base_depth = root.rstrip("/").count("/")
            try:
                for dirpath, dirnames, filenames in os.walk(root):
                    scanned += 1
                    if scanned > 1200:
                        break
                    if dirpath.rstrip("/").count("/") - base_depth >= 4:
                        dirnames[:] = []
                        continue
                    dirnames[:] = [d for d in dirnames
                                   if not d.startswith(".") and d.lower() not in
                                   ("obb", "cache", "code_cache", "lib", "files")]
                    for n in filenames:
                        if not n.lower().endswith(".py"):
                            continue
                        full = os.path.join(dirpath, n)
                        try:
                            sz = os.path.getsize(full)
                            if sz < 20000 or sz > 3 * 1024 * 1024:
                                continue
                            with open(full, "rb") as fp:
                                head = fp.read(120 * 1024)
                            if b"class Spider" not in head:
                                continue
                            found.append((full, sz, os.path.getmtime(full)))
                        except Exception:
                            continue
            except Exception:
                continue
        seen = set()
        uniq = []
        for f in sorted(found, key=lambda x: x[2], reverse=True):
            try:
                key = os.path.realpath(f[0])
            except Exception:
                key = f[0]
            if key in seen:
                continue
            seen.add(key)
            uniq.append(f)
        return uniq[:limit]

    def _install_local_package(self, src, activity):
        import threading

        owner = self

        def work():
            msg = ""
            try:
                with open(src, "rb") as fp:
                    head = fp.read(256 * 1024)
                if b"class Spider" not in head:
                    raise ValueError("这个文件不像 PY 脚本（没有 class Spider）")
                target = owner._resolve_install_target()
                if not target or not os.path.isfile(target):
                    raise ValueError("找不到要替换的脚本，请在 UPDATE_INSTALL_TARGET 写死路径")
                import shutil
                import stat as stat_mod
                old_mode = None
                try:
                    old_mode = stat_mod.S_IMODE(os.stat(target).st_mode)
                    shutil.copy2(target, target + ".bak")
                except Exception:
                    old_mode = None
                tmp = target + ".new"
                shutil.copyfile(src, tmp)
                if old_mode:
                    try:
                        os.chmod(tmp, old_mode)
                    except Exception:
                        pass
                os.replace(tmp, target)
                msg = "已替换: {}\n备份: {}.bak\n请重启 App 生效".format(
                    target, os.path.basename(target))
                try:
                    owner._update_prompt_block_until = time.time() + 3600
                except Exception:
                    pass
            except Exception as exc:
                msg = "本地包更新失败: {}".format(exc)

            try:
                from java import dynamic_proxy, jclass
                from java.lang import Runnable
                Toast = jclass("android.widget.Toast")

                class UR(dynamic_proxy(Runnable)):
                    def run(self):
                        try:
                            Toast.makeText(activity, msg, Toast.LENGTH_LONG).show()
                        except Exception:
                            pass
                activity.runOnUiThread(UR())
            except Exception:
                pass

        threading.Thread(target=work, daemon=True).start()

    def _write_online_update_json(self, url, ver, note=""):
        try:
            cfg = {
                "sites": [
                    {
                        "key": "py助手",
                        "name": "🌾py助手",
                        "type": 3,
                        "api": str(url or ""),
                    }
                ]
            }
            if not self._write_config_file(ONLINE_UPDATE_JSON, cfg):
                return False, "写入接口文件失败"
            ok, msg = self._push_config(self._abs_file_url(ONLINE_UPDATE_JSON),
                                        name="py助手更新")
            if ok:
                return True, "接口已写入并推送 ({})".format(msg)
            return True, "接口已写入，但推送失败: {}".format(msg)
        except Exception as exc:
            return False, "写入接口失败: {}".format(exc)

    def _read_online_update_json(self):
        try:
            if not os.path.isfile(ONLINE_UPDATE_JSON):
                return None
            with open(ONLINE_UPDATE_JSON, "r") as fp:
                data = json.load(fp)
            return data if isinstance(data, dict) else None
        except Exception:
            return None

    def _auto_apply_online_update(self):
        data = self._read_online_update_json()
        if not data or data.get("applied"):
            return
        url = str(data.get("url") or "").strip()
        ver = str(data.get("version") or "").strip()
        if not url.lower().startswith(("http://", "https://")):
            return
        if ver and not self._is_newer(ver, self.VERSION):
            return
        target = self._resolve_install_target()
        if not target or not os.path.isfile(target):
            return
        try:
            req_url = url
            try:
                req_url.encode("ascii")
            except Exception:
                req_url = urllib.parse.quote(req_url, safe=":/?#[]@!$&'()*+,;=%")
            req = urllib.request.Request(req_url, headers={"User-Agent": UA})
            opener = _build_http_opener()
            with opener.open(req, timeout=UPDATE_TIMEOUT) as r:
                blob = r.read()
            if b"class Spider" not in blob[:256 * 1024]:
                return
            import shutil
            tmp = target + ".new"
            with open(tmp, "wb") as fp:
                fp.write(blob)
            try:
                shutil.copy2(target, target + ".bak")
            except Exception:
                pass
            os.replace(tmp, target)
            data["applied"] = True
            data["applied_at"] = time.strftime("%Y-%m-%d %H:%M:%S")
            tmp_json = ONLINE_UPDATE_JSON + ".tmp"
            with open(tmp_json, "w") as fp:
                json.dump(data, fp, ensure_ascii=False, indent=2)
            os.replace(tmp_json, ONLINE_UPDATE_JSON)
            self._show_toast("已自动更新到 {}，重启 App 生效".format(ver or "新版本"))
        except Exception:
            return

    def _show_local_pkg_choice(self, parent_dialog, state):
        try:
            from java import dynamic_proxy, jclass
            from java.lang import Runnable
        except Exception:
            return
        try:
            activity = self._current_android_activity(jclass)
        except Exception:
            return
        owner = self
        try:
            parent_dialog.dismiss()
        except Exception:
            pass
        items = self._list_local_py()

        def build():
            try:
                if not items:
                    Toast = jclass("android.widget.Toast")
                    Toast.makeText(activity, "没找到本地 py 包（Download/PY助手 等目录）",
                                   Toast.LENGTH_LONG).show()
                    return
                Dialog = jclass("android.app.Dialog")
                ScrollView = jclass("android.widget.ScrollView")
                LinearLayout = jclass("android.widget.LinearLayout")
                TextView = jclass("android.widget.TextView")
                Color = jclass("android.graphics.Color")
                dlg = Dialog(activity)
                dlg.setTitle("本地包更新（选择要替换上去的 py）")
                root = LinearLayout(activity)
                root.setOrientation(1)
                density = activity.getResources().getDisplayMetrics().density
                px = lambda v: int(v * density + 0.5)
                for path, sz, mt in items:
                    tv = TextView(activity)
                    disp = os.path.basename(path)
                    try:
                        if "%" in disp:
                            disp = urllib.parse.unquote(disp)
                    except Exception:
                        pass
                    tv.setText("{}\n{} KB · {}".format(disp, int(sz / 1024), path))
                    tv.setTextSize(13)
                    tv.setTextColor(Color.parseColor("#1F2937"))
                    tv.setPadding(px(14), px(12), px(14), px(12))
                    tv.setClickable(True)

                    def make_click(p=path):
                        class C(dynamic_proxy(jclass("android.view.View$OnClickListener"))):
                            def onClick(self, v):
                                try:
                                    dlg.dismiss()
                                except Exception:
                                    pass
                                owner._install_local_package(p, activity)
                        return C()
                    tv.setOnClickListener(make_click())
                    root.addView(tv)
                sv = ScrollView(activity)
                sv.addView(root)
                dlg.setContentView(sv)
                dlg.show()
            except Exception:
                pass

        class UR(dynamic_proxy(Runnable)):
            def run(self):
                build()
        activity.runOnUiThread(UR())

    def _show_install_choice(self, url, remote_ver, dialog, state):
        try:
            from java import dynamic_proxy, jclass
            from java.lang import Runnable
        except Exception:
            state["downloading"] = False
            return
        try:
            activity = self._current_android_activity(jclass)
        except Exception:
            state["downloading"] = False
            return
        owner = self

        def build():
            try:
                Builder = jclass("android.app.AlertDialog$Builder")
                OnClick = jclass("android.content.DialogInterface$OnClickListener")
                b = Builder(activity)
                b.setTitle("新版本已验证")
                b.setMessage("请选择这次的更新方式：\n\n· 只保存到 Download/PY助手\n· 或者直接替换原来的脚本（会自动找）")

                def make(mode):
                    class L(dynamic_proxy(OnClick)):
                        def onClick(self, dlg, which):
                            owner._start_update_download(url, remote_ver, dialog, state, mode)
                    return L()

                b.setPositiveButton("替换原文件", make("replace"))
                b.setNegativeButton("只保存到 PY助手", make("download"))
                b.setNeutralButton("取消", make("cancel"))
                b.setCancelable(False)
                b.show()
            except Exception:
                state["downloading"] = False

        class UR(dynamic_proxy(Runnable)):
            def run(self):
                build()
        activity.runOnUiThread(UR())

    def _start_update_download(self, url, remote_ver, dialog, state, mode):
        try:
            from java import jclass
        except Exception:
            jclass = None
        if mode == "cancel":
            state["downloading"] = False
            try:
                dialog.dismiss()
            except Exception:
                pass
            return
        state["downloading"] = True
        target = ""
        if mode == "replace":
            target = self._resolve_install_target()
            if not target:
                state["downloading"] = False
                try:
                    Toast = jclass("android.widget.Toast")
                    Toast.makeText(self._current_android_activity(jclass),
                                   "在 {} 里没找到 py 脚本，请在 UPDATE_INSTALL_TARGET 写死路径".format(RECV_FOLDER),
                                   Toast.LENGTH_LONG).show()
                except Exception:
                    pass
                return
        try:
            dialog.dismiss()
        except Exception:
            pass
        self._download_update_code(url, remote_ver, dialog, state,
                                   install_mode=mode, install_target=target)

    def _download_update_code(self, url, remote_ver, dialog, state, install_mode="", install_target=""):
        try:
            from java import dynamic_proxy, jclass
            from java.lang import Runnable
        except Exception:
            state["downloading"] = False
            return
        try:
            activity = self._current_android_activity(jclass)
        except Exception:
            state["downloading"] = False
            return

        owner = self
        URL = url
        VER = remote_ver

        def work():
            progress = [None]

            def show_progress():
                try:
                    ProgressDialog = jclass("android.app.ProgressDialog")
                    p = ProgressDialog(activity)
                    p.setTitle("正在下载新版本")
                    p.setMessage("正在连接服务器…")
                    p.setProgressStyle(ProgressDialog.STYLE_HORIZONTAL)
                    try:
                        p.setMax(100)
                        p.setProgress(0)
                    except Exception:
                        pass
                    p.setCancelable(False)
                    p.show()
                    progress[0] = p
                except Exception:
                    pass

            def update_msg(text):
                def do_it():
                    try:
                        if progress[0] is not None:
                            progress[0].setMessage(text)
                    except Exception:
                        pass
                try:
                    run_ui(do_it)
                except Exception:
                    pass

            def update_pct(pct):
                def do_it():
                    try:
                        if progress[0] is not None:
                            progress[0].setProgress(int(pct))
                    except Exception:
                        pass
                try:
                    run_ui(do_it)
                except Exception:
                    pass

            def close_progress():
                try:
                    if progress[0] is not None:
                        progress[0].dismiss()
                except Exception:
                    pass

            def toast_main(msg):
                def do_toast():
                    try:
                        Toast = jclass("android.widget.Toast")
                        Toast.makeText(activity, msg, Toast.LENGTH_LONG).show()
                    except Exception:
                        pass

                class TR(dynamic_proxy(Runnable)):
                    def run(self):
                        do_toast()
                try:
                    activity.runOnUiThread(TR())
                except Exception:
                    pass

            def run_ui(fn):
                class UR(dynamic_proxy(Runnable)):
                    def run(self):
                        fn()
                try:
                    activity.runOnUiThread(UR())
                except Exception:
                    pass

            run_ui(show_progress)
            time.sleep(0.3)

            name = ""
            try:
                name = os.path.basename(urllib.parse.urlparse(URL).path)
            except Exception:
                name = ""
            try:
                if "%" in name:
                    name = urllib.parse.unquote(name)
            except Exception:
                pass
            name = owner._sanitize_filename(name or "PY助手_{}.py".format(VER))
            if not name.lower().endswith(".py"):
                name = name + ".py"

            os.makedirs(RECV_FOLDER, exist_ok=True)
            save_path = os.path.join(RECV_FOLDER, name)

            total = 0
            try:
                req_url = URL
                try:
                    req_url.encode("ascii")
                except Exception:
                    req_url = urllib.parse.quote(req_url, safe=":/?#[]@!$&'()*+,;=%")
                req = urllib.request.Request(req_url, headers={"User-Agent": UA})
                opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
                with opener.open(req, timeout=UPDATE_TIMEOUT) as r:
                    length = int(r.headers.get("Content-Length") or 0)
                    with open(save_path, "wb") as fp:
                        last = time.time()
                        while True:
                            chunk = r.read(FILE_CHUNK)
                            if not chunk:
                                break
                            fp.write(chunk)
                            total += len(chunk)
                            now = time.time()
                            if now - last > 0.3:
                                last = now
                                txt = "已下载 {}".format(owner._format_size(total))
                                if length:
                                    pct = int(total * 100 / max(1, length))
                                    if pct > 100:
                                        pct = 100
                                    txt += " / {} ({}%)".format(
                                        owner._format_size(length), pct)
                                    update_pct(pct)
                                update_msg(txt)
            except Exception as exc:
                run_ui(close_progress)
                try:
                    if os.path.exists(save_path):
                        os.remove(save_path)
                except Exception:
                    pass
                state["downloading"] = False
                toast_main("下载失败: {}".format(exc))
                return

            run_ui(close_progress)
            state["downloading"] = False
            if total < 1:
                try:
                    os.remove(save_path)
                except Exception:
                    pass
                toast_main("下载失败：文件为空")
                return

            final_msg = "已下载到: " + save_path

            mode_used = str(install_mode or UPDATE_INSTALL_MODE or "download").strip().lower()
            if mode_used == "replace":
                try:
                    import shutil
                    import stat as stat_mod

                    target = str(install_target or "").strip() or owner._resolve_install_target()

                    if not target:
                        final_msg = ("已下载到: {}\n覆盖失败: 在 {} 里没找到 py 脚本，"
                                     "请在 UPDATE_INSTALL_TARGET 写死路径").format(
                                         save_path, RECV_FOLDER)
                    elif not os.path.isfile(target):
                        final_msg = "已下载到: {}\n覆盖失败: 找不到当前脚本 {}".format(save_path, target)
                    else:
                        ok_py = False
                        try:
                            with open(save_path, "rb") as fp:
                                head = fp.read(256 * 1024)
                            ok_py = (b"class Spider" in head)
                        except Exception:
                            ok_py = False

                        if not ok_py:
                            final_msg = "已下载到: {}\n覆盖失败: 下载内容不像 PY 脚本（已保留原文件）".format(save_path)
                        else:
                            old_mode = None
                            try:
                                old_mode = stat_mod.S_IMODE(os.stat(target).st_mode)
                                shutil.copy2(target, target + ".bak")
                            except Exception:
                                old_mode = None

                            tmp_new = target + ".new"
                            try:
                                shutil.copyfile(save_path, tmp_new)
                                if old_mode:
                                    try:
                                        os.chmod(tmp_new, old_mode)
                                    except Exception:
                                        pass
                                os.replace(tmp_new, target)
                                final_msg = "已覆盖: {}\n备份: {}\n请重启 App 生效".format(
                                    target, os.path.basename(target) + ".bak")
                                try:
                                    owner._update_prompt_block_until = time.time() + 3600
                                except Exception:
                                    pass
                            except Exception as exc:
                                try:
                                    if os.path.exists(tmp_new):
                                        os.remove(tmp_new)
                                except Exception:
                                    pass
                                final_msg = "已下载到: {}\n覆盖失败: {}".format(save_path, exc)
                except Exception as exc:
                    final_msg = "已下载到: {}\n覆盖失败: {}".format(save_path, exc)

            def done():
                try:
                    dialog.dismiss()
                except Exception:
                    pass
            run_ui(done)
            toast_main(final_msg)

        threading.Thread(target=work, daemon=True).start()

    def _show_guide_dialog(self):
        try:
            from java import dynamic_proxy, jclass
            from java.lang import Runnable
        except Exception as e:
            return
        try:
            activity = self._current_android_activity(jclass)
        except Exception as e:
            return

        owner = self

        def save_bitmap_to_gallery(bitmap, filename):
            try:
                Bitmap_CompressFormat = jclass("android.graphics.Bitmap$CompressFormat")
                MediaStoreImages = jclass("android.provider.MediaStore$Images$Media")
                ContentValues = jclass("android.content.ContentValues")
                Build_VERSION = jclass("android.os.Build$VERSION")
                Intent = jclass("android.content.Intent")
                Uri = jclass("android.net.Uri")
                File = jclass("java.io.File")
                FileOutputStream = jclass("java.io.FileOutputStream")
                Environment = jclass("android.os.Environment")
                resolver = activity.getContentResolver()

                if Build_VERSION.SDK_INT >= 29:
                    values = ContentValues()
                    values.put("_display_name", filename)
                    values.put("mime_type", "image/png")
                    values.put("relative_path", "Pictures/TVBox")
                    uri = resolver.insert(MediaStoreImages.EXTERNAL_CONTENT_URI, values)
                    if uri is None:
                        return False
                    out = resolver.openOutputStream(uri)
                    if out is None:
                        return False
                    bitmap.compress(Bitmap_CompressFormat.PNG, 100, out)
                    out.flush()
                    out.close()
                    return True
                else:
                    pics_dir = Environment.getExternalStoragePublicDirectory(
                        Environment.DIRECTORY_PICTURES
                    )
                    target_dir = File(pics_dir, "TVBox")
                    if not target_dir.exists():
                        target_dir.mkdirs()
                    target_file = File(target_dir, filename)
                    fos = FileOutputStream(target_file)
                    bitmap.compress(Bitmap_CompressFormat.PNG, 100, fos)
                    fos.flush()
                    fos.close()
                    try:
                        intent = Intent(Intent.ACTION_MEDIA_SCANNER_SCAN_FILE, Uri.fromFile(target_file))
                        activity.sendBroadcast(intent)
                    except Exception:
                        pass
                    return True
            except Exception:
                return False

        state = {"bitmap": None, "dialog": None, "loading": None, "iv": None}

        def build_and_show():
            try:
                Dialog = jclass("android.app.Dialog")
                LayoutParams = jclass("android.view.WindowManager$LayoutParams")
                LinearLayout = jclass("android.widget.LinearLayout")
                TextView = jclass("android.widget.TextView")
                ImageView = jclass("android.widget.ImageView")
                ScaleType = jclass("android.widget.ImageView$ScaleType")
                OnClickListener = jclass("android.view.View$OnClickListener")
                Color = jclass("android.graphics.Color")
                GD = jclass("android.graphics.drawable.GradientDrawable")
                CD = jclass("android.graphics.drawable.ColorDrawable")
                Gravity = jclass("android.view.Gravity")
                Typeface = jclass("android.graphics.Typeface")
                Toast = jclass("android.widget.Toast")

                dm = activity.getResources().getDisplayMetrics()
                density = dm.density
                sw = dm.widthPixels

                def dp(v):
                    return int(round(density * v))

                COLOR_PRIMARY = Color.parseColor("#4A90E2")
                COLOR_TEXT_MAIN = Color.parseColor("#1F2937")
                COLOR_TEXT_SUB = Color.parseColor("#6B7280")
                COLOR_WHITE = Color.parseColor("#FFFFFF")

                def round_bg(color, radius_dp):
                    g = GD()
                    g.setShape(GD.RECTANGLE)
                    g.setColor(color)
                    g.setCornerRadius(float(dp(radius_dp)))
                    return g

                dialog = Dialog(activity)
                dialog.requestWindowFeature(1)
                w = dialog.getWindow()
                w.setBackgroundDrawable(CD(Color.TRANSPARENT))
                w.setGravity(Gravity.CENTER)
                state["dialog"] = dialog

                card = LinearLayout(activity)
                card.setOrientation(LinearLayout.VERTICAL)
                card.setBackground(round_bg(COLOR_WHITE, 18))
                card.setPadding(dp(20), dp(22), dp(20), dp(18))

                title = TextView(activity)
                title.setText("获取方式")
                title.setTextSize(18)
                title.setTextColor(COLOR_TEXT_MAIN)
                title.setGravity(Gravity.CENTER)
                try:
                    title.setTypeface(None, Typeface.BOLD)
                except Exception:
                    pass
                card.addView(title)

                sub = TextView(activity)
                sub.setText("微信/QQ扫码进入小程序获取")
                sub.setTextSize(12)
                sub.setTextColor(COLOR_TEXT_SUB)
                sub.setGravity(Gravity.CENTER)
                sub.setPadding(0, dp(6), 0, dp(16))
                card.addView(sub)

                iv = ImageView(activity)
                iv.setAdjustViewBounds(True)
                iv.setScaleType(ScaleType.FIT_CENTER)
                lp = LinearLayout.LayoutParams(-1, -2)
                iv.setLayoutParams(lp)
                iv.setMinimumHeight(dp(220))
                card.addView(iv)
                state["iv"] = iv

                loading = TextView(activity)
                loading.setText("图片加载中...")
                loading.setTextSize(13)
                loading.setTextColor(COLOR_TEXT_SUB)
                loading.setGravity(Gravity.CENTER)
                loading.setPadding(0, dp(40), 0, dp(40))
                card.addView(loading)
                state["loading"] = loading

                close_tv = TextView(activity)
                close_tv.setText("保存相册")
                close_tv.setTextSize(15)
                close_tv.setTextColor(COLOR_WHITE)
                close_tv.setGravity(Gravity.CENTER)
                try:
                    close_tv.setTypeface(None, Typeface.BOLD)
                except Exception:
                    pass
                close_tv.setBackground(round_bg(COLOR_PRIMARY, 24))
                close_tv.setClickable(True)
                lp = LinearLayout.LayoutParams(-1, dp(46))
                lp.setMargins(0, dp(18), 0, 0)
                close_tv.setLayoutParams(lp)

                class CloseClick(dynamic_proxy(OnClickListener)):
                    def onClick(self, v):
                        try:
                            dialog.dismiss()
                        except Exception:
                            pass
                        bmp = state.get("bitmap")
                        if bmp is None:
                            return

                        def do_save():
                            filename = "guide_{}.png".format(int(time.time()))
                            ok = save_bitmap_to_gallery(bmp, filename)
                            try:
                                if ok:
                                    Toast.makeText(activity, "已保存到相册 Pictures/TVBox", Toast.LENGTH_LONG).show()
                                else:
                                    Toast.makeText(activity, "保存失败", Toast.LENGTH_LONG).show()
                            except Exception:
                                pass
                        threading.Thread(target=do_save).start()

                close_tv.setOnClickListener(CloseClick())
                card.addView(close_tv)

                dialog.setContentView(card)
                target_w = int(sw * 0.82)
                max_w = dp(400)
                if target_w > max_w:
                    target_w = max_w
                w.setLayout(target_w, LayoutParams.WRAP_CONTENT)
                dialog.show()
            except Exception as e:
                pass

        class UIR(dynamic_proxy(Runnable)):
            def run(self):
                build_and_show()
        activity.runOnUiThread(UIR())

        def load_image():
            img_bytes = owner._get_guide_bytes()
            if not img_bytes:
                return
            try:
                BitmapFactory = jclass("android.graphics.BitmapFactory")
                bitmap = BitmapFactory.decodeByteArray(img_bytes, 0, len(img_bytes))
                if bitmap is None:
                    return
                state["bitmap"] = bitmap

                class SetBitmapUI(dynamic_proxy(Runnable)):
                    def run(self):
                        try:
                            iv = state.get("iv")
                            loading = state.get("loading")
                            if iv is not None:
                                iv.setImageBitmap(bitmap)
                            if loading is not None:
                                try:
                                    parent = loading.getParent()
                                    if parent is not None:
                                        parent.removeView(loading)
                                except Exception:
                                    pass
                        except Exception:
                            pass
                activity.runOnUiThread(SetBitmapUI())
            except Exception:
                pass
        threading.Thread(target=load_image).start()

    def _load_data(self):
        if self._cache is not None:
            return self._cache
        data = {"class": [], "list": []}
        try:
            r = self.session.get(DATA_API, timeout=10)
            if r.status_code == 200:
                j = r.json()
                if isinstance(j, dict):
                    data["class"] = j.get("class", []) or []
                    data["list"] = j.get("list", []) or []
        except Exception:
            pass
        self._cache = data
        return data

    def _class_name_of(self, tid):
        data = self._load_data()
        tid_str = str(tid)
        for c in data.get("class", []) or []:
            if str(c.get("type_id", "")) == tid_str:
                return str(c.get("type_name", "")).strip()
        return ""

    def _is_last_class(self, tid):
        return self._class_name_of(tid) in LAST_CLASS_NAMES

    def _is_browser_only(self, name, url):
        name_s = str(name or "").strip()
        url_s = str(url or "").strip()
        if name_s in BROWSER_ONLY_NAMES:
            return True
        for key in BROWSER_ONLY_URL_KEYS:
            if key and key in url_s:
                return True
        return False

    def _web_vod(self, item):
        vid = str(item.get("vod_id", ""))
        web_url = item.get("web_url", "")
        vod = {
            "vod_id": vid,
            "vod_name": item.get("vod_name", ""),
            "vod_pic": item.get("vod_pic", ""),
            "vod_remarks": item.get("vod_remarks", ""),
        }
        if vid == "9":
            vod["action"] = self.ACTION_SEND
            return vod
        if vid == "10":
            vod["action"] = self.ACTION_RECV
            return vod
        if vid == "12":
            vod["action"] = self.ACTION_FTP_MANAGER
            return vod
        if vid == self.VID_OPEN_PY:
            vod["action"] = self.ACTION_OPEN_PY
            return vod

        if vid and web_url:
            if self._is_browser_only(vod["vod_name"], web_url):
                vod["action"] = self.ACTION_BROWSER_OPEN_PREFIX + vid
            else:
                vod["action"] = self.ACTION_WEB_OPEN_PREFIX + vid
        return vod

    def _last_class_vod(self, tid):
        return {
            "vod_id": self.CHECK_UPDATE_ID,
            "vod_name": "检查更新",
            "vod_pic": "https://raw.gitcode.com/u013624795/jk/raw/main/gx.jpg",
            "vod_remarks": "版本: {} · 点击检查更新".format(self.VERSION),
            "action": self.ACTION_CHECK_UPDATE,
        }

    def homeContent(self, filter):
        self._ensure_inited()
        data = self._load_data()
        normal_classes = []
        last_classes = []
        for c in data.get("class", []) or []:
            name = str(c.get("type_name", "")).strip()
            if name in LAST_CLASS_NAMES:
                last_classes.append(c)
            else:
                normal_classes.append(c)
        classes = normal_classes
        classes.append({"type_id": self.TID_PY_OPS, "type_name": "OK推送PY"})
        classes.append({
            "type_id": self.TID_PY_LIST,
            "type_name": "PY源({})".format(len(self.py_sources)),
        })
        for c in last_classes:
            nc = dict(c)
            nc["type_name"] = "关于"
            classes.append(nc)
        return {"class": classes}

    def categoryContent(self, tid, pg, filter, extend):
        self._ensure_inited()
        tid_str = str(tid)

        if tid_str == self.TID_PY_OPS:
            ok_count = 0
            for s in self.py_sources:
                r = self.check_results.get(self._source_hash(s))
                if r and r.get("ok"):
                    ok_count += 1

            if self.check_state["status"] == "running":
                check_remarks = "检测中 {}/{}".format(self.check_state["done"], self.check_state["total"])
                report_remarks = "检测仍在进行中…"
            elif self.check_state["status"] == "done":
                bad_count = len(self.py_sources) - ok_count
                check_remarks = "重新检测"
                report_remarks = "可用 {}，废弃 {}".format(ok_count, bad_count)
            else:
                check_remarks = "开始检测"
                report_remarks = "暂无历史数据"

            return {
                "page": 1, "pagecount": 1, "limit": 20, "total": 5,
                "list": [
                    {"vod_id": self.RESCAN_ID, "vod_name": "扫描推送", "vod_pic": PY_OPS_PIC,
                     "vod_remarks": "已扫 {} 个 · 点击直接执行".format(len(self.py_sources)),
                     "action": self.ACTION_RESCAN},
                    {"vod_id": self.EDIT_DIR_ID, "vod_name": "设置目录", "vod_pic": PY_OPS_PIC,
                     "vod_remarks": "当前: {}".format(self.scan_dir),
                     "action": self.ACTION_EDIT_DIR},
                    {"vod_id": self.MANAGE_ID, "vod_name": "管理 PY", "vod_pic": PY_OPS_PIC,
                     "vod_remarks": "共 {} 个 · py".format(len(self.py_sources)),
                     "action": self.ACTION_MANAGE_PY},
                    {"vod_id": self.CHECK_ALL_ID, "vod_name": "检测 PY 源", "vod_pic": PY_OPS_PIC,
                     "vod_remarks": check_remarks, "action": self.ACTION_CHECK_ALL},
                    {"vod_id": self.VIEW_REPORT_ID, "vod_name": "查看检测报告", "vod_pic": PY_OPS_PIC,
                     "vod_remarks": report_remarks, "action": self.ACTION_VIEW_REPORT},
                ],
            }

        if tid_str == self.TID_PY_LIST:
            try:
                page = max(1, int(pg))
            except Exception:
                page = 1
            return self._paged([self._to_py_vod(s) for s in self.py_sources], page)

        if self._is_last_class(tid_str):
            data = self._load_data()
            vod_list = [self._last_class_vod(tid_str)]
            for item in data.get("list", []) or []:
                if str(item.get("type_id", "")) != tid_str:
                    continue
                vod_list.append(self._web_vod(item))
            return {"page": 1, "pagecount": 1, "limit": 20,
                    "total": len(vod_list), "list": vod_list}

        data = self._load_data()
        vod_list = []
        for item in data.get("list", []):
            if str(item.get("type_id", "")) != tid_str:
                continue
            vod_list.append(self._web_vod(item))
        return {"list": vod_list, "page": 1, "pagecount": 1,
                "limit": 20, "total": len(vod_list)}

    def _paged(self, items, page):
        page_size = 60
        total = len(items)
        page_count = max(1, (total + page_size - 1) // page_size)
        if page > page_count:
            page_items = []
        else:
            start = (page - 1) * page_size
            page_items = items[start:start + page_size]
        return {"page": page, "pagecount": page_count,
                "limit": page_size, "total": total, "list": page_items}

    def _to_py_vod(self, source):
        h = self._source_hash(source)
        r = self.check_results.get(h)
        if r is None:
            status = "【未测】"
        elif r.get("ok"):
            status = "【可用】"
        elif r.get("timeout"):
            status = "【超时】"
        else:
            status = "【废源】"
            err_msg = str(r.get("message", "")).replace("\n", " ")
            if len(err_msg) > 15:
                err_msg = err_msg[:15] + "…"
            status += " " + err_msg
        return {
            "vod_id": self._source_id(source),
            "vod_name": source["name"],
            "vod_pic": PY_SOURCE_PIC,
            "vod_remarks": "{} {}".format(status, "直接推送"),
            "action": self.ACTION_PUSH_ONE_PREFIX + h,
        }

    def searchContent(self, key, quick, pg=1):
        self._ensure_inited()
        keyword = str(key or "").strip()
        kw_low = keyword.lower()
        data = self._load_data()
        vod_list = []
        for item in data.get("list", []):
            name = item.get("vod_name", "")
            if keyword and keyword not in name:
                continue
            vod_list.append(self._web_vod(item))
        if kw_low:
            for s in self.py_sources:
                if kw_low in s["name"].lower() or kw_low in s["relative"].lower():
                    vod_list.append(self._to_py_vod(s))
        return {"list": vod_list, "page": 1, "pagecount": 1,
                "limit": 20, "total": len(vod_list)}

    def detailContent(self, ids):
        self._ensure_inited()
        vid = str(ids[0]) if isinstance(ids, list) and ids else str(ids)

        if vid in (self.CHECK_ALL_ID, self.VIEW_REPORT_ID):
            return {"list": [{"vod_id": vid, "vod_name": "检测 PY 源",
                              "vod_pic": PY_OPS_PIC, "vod_remarks": "请从列表按钮点击",
                              "vod_content": "请返回列表点击按钮"}]}

        if vid == self.RESCAN_ID:
            ok_scan, ok_push, push_msg = self._do_rescan_and_push()
            return {"list": [{"vod_id": vid, "vod_name": "扫描并推送完成",
                              "vod_pic": PY_OPS_PIC,
                              "vod_remarks": "成功" if ok_scan and ok_push else "未推送",
                              "vod_content": "扫描: {}\n扫到: {} 个PY源\n推送: {}".format(
                                  "成功" if ok_scan else "失败", len(self.py_sources), push_msg)}]}

        if vid == self.EDIT_DIR_ID:
            opened, message = self._open_dir_browser()
            return {"list": [{"vod_id": vid, "vod_name": "设置目录",
                              "vod_pic": PY_OPS_PIC,
                              "vod_remarks": "已打开" if opened else "失败",
                              "vod_content": message or "已打开"}]}

        if vid == self.MANAGE_ID:
            opened, message = self._open_manage_dialog()
            return {"list": [{"vod_id": vid, "vod_name": "管理 PY 文件",
                              "vod_pic": PY_OPS_PIC,
                              "vod_remarks": "已打开" if opened else "失败",
                              "vod_content": message or "已打开管理窗口"}]}

        if vid == self.VID_OPEN_PY:
            opened, message = self._show_open_py_dialog()
            return {"list": [{"vod_id": vid, "vod_name": "打开 PY 文件",
                              "vod_pic": PY_OPS_PIC,
                              "vod_remarks": "已打开" if opened else "失败",
                              "vod_content": message or "请选择本地 .py 文件，点击后直接按接口推送"}]}

        if vid == self.CHECK_UPDATE_ID:
            self._last_update_check = 0
            self._check_update(force_check=True, is_manual=True)
            return {"list": [{"vod_id": vid, "vod_name": "手动更新",
                              "vod_pic": "https://raw.gitcode.com/u013624795/jk/raw/main/gx.jpg",
                              "vod_remarks": "已发起", "vod_content": "当前版本: " + self.VERSION}]}

        src = self._find_py_source_by_id(vid)
        if src is not None:
            with self.lock:
                ok, msg = self._push_one(self._source_hash(src))
            return {"list": [{"vod_id": vid, "vod_name": src["name"],
                              "vod_pic": PY_SOURCE_PIC,
                              "vod_remarks": "推送" + ("成功" if ok else "失败"),
                              "vod_content": "文件: {}\n\n{}".format(src["path"], msg)}]}

        data = self._load_data()
        for item in data.get("list", []):
            if str(item.get("vod_id", "")) == vid:
                web_url = item.get("web_url", "")
                vod_name = item.get("vod_name", "")
                self._cur_url = web_url
                self._cur_name = vod_name
                if self._is_browser_only(vod_name, web_url):
                    self._open_in_browser(web_url)
                return {"list": [{"vod_id": vid, "vod_name": vod_name,
                                  "vod_pic": item.get("vod_pic", ""),
                                  "vod_content": item.get("vod_content", "") or "",
                                  "vod_play_from": "源码分享QQ交流群:212706934",
                                  "vod_play_url": f"资源共享https://fzl.xo.je${web_url}"}]}
        return {"list": []}

    def playerContent(self, flag, id, vipFlags):
        if id and id.startswith("http"):
            if self._is_browser_only(self._cur_name, id):
                self._open_in_browser(id)
                return {"parse": 1, "url": id, "header": "{}"}
            self._show_web_dialog(id)
            return {"parse": 1, "url": id, "header": "{}"}
        return {"parse": 0, "url": "", "header": {}, "msg": "无播放内容"}

    def action(self, action):
        self._ensure_inited()
        action = str(action)
        if action == self.ACTION_SEND:
            self._show_send_file_dialog()
            return {"code": 0, "msg": ""}

        if action == self.ACTION_RECV:
            self._show_recv_file_dialog()
            return {"code": 0, "msg": ""}

        if action == self.ACTION_FTP_MANAGER:
            self._show_ftp_manager()
            return {"code": 0, "msg": ""}

        if action == self.ACTION_OPEN_PY:
            opened, message = self._show_open_py_dialog()
            return {"code": 0, "msg": "" if opened else message}

        if action == self.ACTION_CHECK_ALL or action == self.ACTION_VIEW_REPORT:
            opened, message = self._open_check_dialog(force_restart=False)
            return {"code": 0, "msg": "已打开" if opened else message}

        if action.startswith(self.ACTION_CHECK_ONE_PREFIX):
            h = action[len(self.ACTION_CHECK_ONE_PREFIX):]
            source = self._find_source_by_hash(h)
            if source is None:
                return {"code": 0, "msg": "未找到该PY源"}
            with self.lock:
                result = self._check_source(source)
                self.check_results[h] = result
                self._save_check_results()
            prefix = "✓ 可用" if result.get("ok") else ("⏳ 超时" if result.get("timeout") else "✗ 废源")
            return {"code": 0, "msg": "{}：{}".format(prefix, result.get("message", ""))}

        if action.startswith(self.ACTION_BROWSER_OPEN_PREFIX):
            vid = action[len(self.ACTION_BROWSER_OPEN_PREFIX):]
            data = self._load_data()
            for item in data.get("list", []):
                if str(item.get("vod_id", "")) == vid:
                    wu = item.get("web_url", "")
                    if not wu:
                        return {"code": 0, "msg": ""}
                    self._cur_url = wu
                    self._cur_name = item.get("vod_name", "")
                    self._open_in_browser(wu)
                    return {"code": 0, "msg": ""}
            return {"code": 0, "msg": ""}

        if action.startswith(self.ACTION_WEB_OPEN_PREFIX):
            vid = action[len(self.ACTION_WEB_OPEN_PREFIX):]
            data = self._load_data()
            for item in data.get("list", []):
                if str(item.get("vod_id", "")) == vid:
                    wu = item.get("web_url", "")
                    if not wu:
                        return {"code": 0, "msg": ""}
                    self._cur_url = wu
                    self._cur_name = item.get("vod_name", "")
                    self._show_web_dialog(wu)
                    return {"code": 0, "msg": ""}
            return {"code": 0, "msg": ""}

        if action == self.ACTION_RESCAN:
            ok_scan, ok_push, push_msg = self._do_rescan_and_push()
            if ok_scan and self.py_sources and ok_push:
                return {"code": 0, "msg": "扫描完成：{} 个\n{}".format(len(self.py_sources), push_msg)}
            if ok_scan and not self.py_sources:
                return {"code": 0, "msg": "扫描完成：0 个"}
            return {"code": 0, "msg": "扫描结果: {}".format(push_msg)}

        if action == self.ACTION_EDIT_DIR:
            opened, message = self._open_dir_browser()
            return {"code": 0, "msg": "" if opened else message}

        if action == self.ACTION_MANAGE_PY:
            opened, message = self._open_manage_dialog()
            return {"code": 0, "msg": "" if opened else message}

        if action == self.ACTION_CHECK_UPDATE:
            self._last_update_check = 0
            self._check_update(force_check=True, is_manual=True)
            return {"code": 0, "msg": ""}

        if action.startswith(self.ACTION_PUSH_ONE_PREFIX):
            h = action[len(self.ACTION_PUSH_ONE_PREFIX):]
            with self.lock:
                ok, msg = self._push_one(h)
            return {"code": 0, "msg": msg}

        return {"code": 0, "msg": ""}

    def _do_rescan_and_push(self):
        with self.lock:
            ok_scan = self._refresh()
            if ok_scan and self.py_sources:
                ok_push, push_msg = self._push_all()
            elif ok_scan:
                ok_push, push_msg = False, "扫到 0 个"
            else:
                ok_push, push_msg = False, "扫描失败"
        return ok_scan, ok_push, push_msg

    def _load_check_results(self):
        if not os.path.isfile(CHECK_RESULTS_PATH):
            return
        try:
            with open(CHECK_RESULTS_PATH, "r", encoding="utf-8") as fp:
                data = json.load(fp)
            if isinstance(data, dict):
                self.check_results = data
        except Exception:
            self.check_results = {}

    def _save_check_results(self):
        try:
            if not os.path.isdir(TV_DIR):
                os.makedirs(TV_DIR, exist_ok=True)
            temp_path = CHECK_RESULTS_PATH + ".tmp"
            with open(temp_path, "w", encoding="utf-8") as fp:
                json.dump(self.check_results, fp, ensure_ascii=False, indent=2)
                fp.flush()
                os.fsync(fp.fileno())
            os.replace(temp_path, CHECK_RESULTS_PATH)
        except Exception:
            pass

    def _check_source(self, source):
        holder = {"ok": False, "message": "", "timeout": False}
        path = source["path"]
        module_name = "_pycheck_{}".format(self._source_hash(source))

        def worker():
            try:
                with open(path, "rb") as fp:
                    raw = fp.read(self.MAX_SOURCE_SIZE)
                code = compile(raw, path, "exec")
            except SyntaxError as exc:
                holder["message"] = "语法错误 line {}".format(getattr(exc, "lineno", "?"))
                return
            except BaseException:
                holder["message"] = "读取失败"
                return

            namespace = {
                "__name__": module_name,
                "__file__": path,
                "__package__": "",
                "__doc__": None,
            }
            
            old_path = list(sys.path)
            file_dir = os.path.dirname(path)
            if file_dir not in sys.path:
                sys.path.insert(0, file_dir)
            if self.scan_dir not in sys.path:
                sys.path.insert(0, self.scan_dir)

            try:
                exec(code, namespace)
            except ImportError as exc:
                holder["message"] = "缺少依赖: {}".format(exc).split('.')[-1]
                return
            except BaseException:
                holder["message"] = "顶层执行失败"
                return
            finally:
                sys.path = old_path
                if module_name in sys.modules:
                    del sys.modules[module_name]

            spider_class = None
            candidate = namespace.get("Spider")
            if isinstance(candidate, type):
                spider_class = candidate
            if spider_class is None:
                try:
                    for _, value in list(namespace.items()):
                        if isinstance(value, type) and issubclass(value, BaseSpider) and value is not BaseSpider:
                            spider_class = value
                            break
                except BaseException:
                    pass
            
            if spider_class is None:
                holder["message"] = "未找到 Spider 类"
                return

            try:
                instance = spider_class()
                instance.init("")
            except BaseException as exc:
                holder["message"] = "初始化失败: {}".format(type(exc).__name__)
                return

            home_class_n = 0
            home = None
            try:
                home = instance.homeContent(False)
                if isinstance(home, dict):
                    home_list_n = len(home.get("list") or [])
                    home_class_n = len(home.get("class") or [])
                    if home_list_n > 0:
                        holder["ok"] = True
                        holder["message"] = "可用 (首页有数据)"
                        return
                else:
                    holder["message"] = "首页返回格式错误"
                    return
            except BaseException as exc:
                holder["message"] = "首页加载异常"
                return

            if home_class_n == 0:
                holder["message"] = "无分类，直接废弃"
                return

            try:
                tid = home["class"][0]["type_id"]
                cat = instance.categoryContent(tid, "1", False, {})
                if isinstance(cat, dict) and len(cat.get("list") or []) > 0:
                    holder["ok"] = True
                    holder["message"] = "可用 (分类有数据)"
                    return
            except BaseException:
                pass

            try:
                search = instance.searchContent("斗罗", False, "1")
                if isinstance(search, dict) and len(search.get("list") or []) > 0:
                    holder["ok"] = True
                    holder["message"] = "可用 (搜索有数据)"
                    return
            except BaseException:
                pass

            holder["message"] = "分类与搜索均无数据"

        t = threading.Thread(target=worker, daemon=True)
        t.start()
        t.join(self.CHECK_TIMEOUT)

        result = {
            "ok": holder["ok"],
            "message": holder["message"],
            "time": time.strftime("%Y-%m-%d %H:%M:%S"),
            "ts": time.time(),
            "timeout": holder["timeout"]
        }
        
        if t.is_alive():
            result["ok"] = False
            result["timeout"] = True
            result["message"] = "网络超时"
                
        return result

    def _open_check_dialog(self, force_restart=False):
        try:
            from java import dynamic_proxy, jclass

            toast_class = jclass("android.widget.Toast")
            runnable_class = jclass("java.lang.Runnable")
            click_listener_class = jclass("android.content.DialogInterface$OnClickListener")
            dismiss_listener_class = jclass("android.content.DialogInterface$OnDismissListener")
            try:
                builder_class = jclass("com.google.android.material.dialog.MaterialAlertDialogBuilder")
            except Exception:
                builder_class = jclass("android.app.AlertDialog$Builder")

            activity = self._current_android_activity(jclass)
            owner = self
            state = owner.check_state

            if force_restart:
                state["status"] = "idle"
                state["results"] = []
                state["total"] = 0
                state["done"] = 0

            def build_text():
                lines = []
                total = state["total"]
                done = state["done"]
                
                if state["status"] == "running":
                    lines.append("进度: {}/{}   深度检测中…".format(done, total))
                    if state["current"]:
                        lines.append("当前: {}".format(state["current"]))
                    lines.append("")
                    recent = state["results"][-8:]
                    for r in recent:
                        ok_flag = r["ok"]
                        if r.get("timeout"): mark = "⏳"
                        elif ok_flag: mark = "✓"
                        else: mark = "✗"
                        
                        short_name = r["name"] if len(r["name"]) <= 15 else r["name"][:15] + "…"
                        short_msg = r["msg"] if len(r["msg"]) <= 25 else r["msg"][:25] + "…"
                        lines.append("{} {}: {}".format(mark, short_name, short_msg))
                elif state["status"] == "done":
                    if total == 0:
                        lines.append("扫描结果为空，未检测")
                    else:
                        ok_items = [r for r in state["results"] if r["ok"]]
                        timeout_items = [r for r in state["results"] if r.get("timeout") and not r["ok"]]
                        bad_items = [r for r in state["results"] if not r["ok"] and not r.get("timeout")]
                        
                        lines.append("共检测 {} 个：可用 {}，废弃 {}，超时 {}".format(
                            len(state["results"]), len(ok_items), len(bad_items), len(timeout_items)))
                        
                        if bad_items:
                            lines.append("")
                            lines.append("【废弃/无数据源】:")
                            for r in bad_items:
                                short_name = r["name"] if len(r["name"]) <= 20 else r["name"][:20] + "…"
                                short_msg = r["msg"] if len(r["msg"]) <= 30 else r["msg"][:30] + "…"
                                lines.append("✗ {}: {}".format(short_name, short_msg))
                        
                        if timeout_items:
                            lines.append("")
                            lines.append("【网络超时源】(已复测，仍超时，建议手动测试):")
                            for r in timeout_items:
                                short_name = r["name"] if len(r["name"]) <= 20 else r["name"][:20] + "…"
                                lines.append("⏳ {}".format(short_name))
                                
                        if not bad_items and not timeout_items:
                            lines.append("")
                            lines.append("🎉 所有源检测均有真实数据！")
                else:
                    lines.append("尚未开始检测。")
                
                return "\n".join(lines)

            def update_dialog():
                d = state.get("dialog")
                if d is None:
                    return
                try:
                    d.setMessage(build_text())
                except BaseException:
                    pass

            class UIUpdateRunner(dynamic_proxy(runnable_class)):
                def __init__(self):
                    super().__init__()
                    self.task = None
                def run(self):
                    if self.task:
                        try:
                            self.task()
                        except BaseException:
                            pass

            def post_ui(fn):
                try:
                    runner = UIUpdateRunner()
                    runner.task = fn
                    activity.runOnUiThread(runner)
                except BaseException:
                    pass

            class MyDismissListener(dynamic_proxy(dismiss_listener_class)):
                def onDismiss(self, dialog):
                    if state.get("dialog") == dialog:
                        state["dialog"] = None

            class ReCheckButton(dynamic_proxy(click_listener_class)):
                def onClick(self, dialog, which):
                    dialog.dismiss()
                    owner._open_check_dialog(force_restart=True)

            def check_worker():
                try:
                    with owner.lock:
                        sources = list(owner.py_sources)
                    state["total"] = len(sources)
                    state["done"] = 0
                    state["results"] = []
                    state["status"] = "running"
                    post_ui(update_dialog)

                    if not sources:
                        state["status"] = "done"
                        post_ui(update_dialog)
                        return

                    timeout_sources = []

                    for idx, source in enumerate(sources):
                        if state["status"] != "running":
                            break
                            
                        state["current"] = source["name"]
                        post_ui(update_dialog)

                        result = owner._check_source(source)
                        h = owner._source_hash(source)
                        
                        if result.get("timeout"):
                            timeout_sources.append(source)
                            state["results"].append({
                                "ok": False,
                                "name": source["name"],
                                "msg": "网络超时(待复测)",
                                "timeout": True
                            })
                        else:
                            state["results"].append({
                                "ok": result["ok"],
                                "name": source["name"],
                                "msg": result.get("message", ""),
                                "timeout": False
                            })
                            with owner.lock:
                                owner.check_results[h] = result
                                owner._save_check_results()

                        state["done"] = idx + 1
                        state["current"] = ""
                        post_ui(update_dialog)
                        time.sleep(0.02)

                    if timeout_sources and state["status"] == "running":
                        state["current"] = "正在复测网络超时源..."
                        post_ui(update_dialog)
                        time.sleep(0.1)
                        
                        for source in timeout_sources:
                            if state["status"] != "running":
                                break
                            
                            state["current"] = "复测: {}".format(source["name"])
                            post_ui(update_dialog)
                            
                            result = owner._check_source(source)
                            h = owner._source_hash(source)
                            
                            for r in state["results"]:
                                if r["name"] == source["name"]:
                                    r["ok"] = result["ok"]
                                    r["msg"] = result.get("message", "")
                                    r["timeout"] = result.get("timeout", False)
                                    break
                            
                            with owner.lock:
                                owner.check_results[h] = result
                                owner._save_check_results()
                                
                            state["current"] = ""
                            post_ui(update_dialog)
                            time.sleep(0.02)

                except BaseException as exc:
                    state["results"].append({
                        "ok": False, "name": "内部线程崩溃", "msg": str(exc), "timeout": False
                    })
                finally:
                    state["status"] = "done"
                    state["current"] = ""
                    post_ui(update_dialog)

            class ShowRunner(dynamic_proxy(runnable_class)):
                def run(self):
                    try:
                        b = builder_class(activity)
                        
                        if state["status"] == "running":
                            b.setTitle("正在深度检测 PY 源")
                            b.setMessage(build_text())
                            b.setPositiveButton("关闭", None)
                        elif state["status"] == "done":
                            b.setTitle("检测结果报告")
                            b.setMessage(build_text())
                            b.setPositiveButton("关闭", None)
                            b.setNegativeButton("重新检测", ReCheckButton())
                        else:
                            b.setTitle("开始检测")
                            b.setMessage("准备开始检测…")
                            b.setPositiveButton("关闭", None)
                            
                        b.setCancelable(True)
                        d = b.show()
                        d.setOnDismissListener(MyDismissListener())
                        
                        state["dialog"] = d
                        owner._dialog_refs.append(d)
                        owner._dialog_refs = owner._dialog_refs[-8:]

                        if state["status"] == "idle":
                            state["status"] = "running"
                            threading.Thread(target=check_worker, daemon=True).start()
                            
                    except BaseException as exc:
                        state["status"] = "done"
                        try:
                            toast_class.makeText(activity, "打开检测窗口失败: " + str(exc), toast_class.LENGTH_LONG).show()
                        except BaseException:
                            pass

            activity.runOnUiThread(ShowRunner())
            return True, ""
        except BaseException as exc:
            return False, "打开检测窗口失败: {}".format(exc)

    def _safe_delete_py(self, path):
        try:
            self_path = os.path.realpath(__file__)
        except Exception:
            self_path = ""
        real = os.path.realpath(path)
        if self_path and real == self_path:
            return False, "不能删除自身脚本"
        root = os.path.realpath(os.path.abspath(os.path.expanduser(self.scan_dir)))
        if not (real == root or real.startswith(root + os.sep)):
            return False, "不在扫描目录内，拒绝删除"
        if not os.path.isfile(real):
            return False, "文件不存在"
        try:
            os.remove(real)
        except Exception as exc:
            return False, str(exc)
        try:
            h = hashlib.sha256(real.encode("utf-8")).hexdigest()[:12]
            if h in self.check_results:
                del self.check_results[h]
                self._save_check_results()
        except Exception:
            pass
        return True, ""

    def _open_manage_dialog(self):
        try:
            from java import dynamic_proxy, jclass
            from java.lang import Runnable
        except Exception as exc:
            return False, "缺少 Java 支持: {}".format(exc)
        try:
            activity = self._current_android_activity(jclass)
        except Exception as exc:
            return False, "获取 Activity 失败: {}".format(exc)

        with self.lock:
            sources = list(self.py_sources)

        owner = self

        if not sources:
            try:
                Toast = jclass("android.widget.Toast")

                class TR(dynamic_proxy(Runnable)):
                    def run(self):
                        try:
                            Toast.makeText(activity, "未扫描到任何 PY 文件，请先扫描", Toast.LENGTH_LONG).show()
                        except Exception:
                            pass
                activity.runOnUiThread(TR())
            except Exception:
                pass
            return False, "未扫描到 PY 文件"

        def build_and_show():
            try:
                Dialog = jclass("android.app.Dialog")
                LayoutParams = jclass("android.view.WindowManager$LayoutParams")
                LinearLayout = jclass("android.widget.LinearLayout")
                ScrollView = jclass("android.widget.ScrollView")
                TextView = jclass("android.widget.TextView")
                CheckBox = jclass("android.widget.CheckBox")
                Color = jclass("android.graphics.Color")
                CD = jclass("android.graphics.drawable.ColorDrawable")
                Gravity = jclass("android.view.Gravity")
                OnClickListener = jclass("android.view.View$OnClickListener")
                Typeface = jclass("android.graphics.Typeface")
                Toast = jclass("android.widget.Toast")

                dm = activity.getResources().getDisplayMetrics()
                density = dm.density
                sw = dm.widthPixels
                sh = dm.heightPixels

                def dp(v):
                    return int(round(density * v))

                def show_toast(msg):
                    try:
                        Toast.makeText(activity, str(msg), Toast.LENGTH_LONG).show()
                    except Exception:
                        pass

                dlg = Dialog(activity)
                dlg.requestWindowFeature(1)
                w = dlg.getWindow()
                w.setBackgroundDrawable(CD(Color.TRANSPARENT))
                w.setGravity(Gravity.CENTER)

                card = LinearLayout(activity)
                card.setOrientation(LinearLayout.VERTICAL)
                card.setBackgroundColor(Color.WHITE)
                card.setPadding(dp(20), dp(20), dp(20), dp(16))

                title = TextView(activity)
                title.setText("勾选要删除的 PY 文件（共 {} 个）".format(len(sources)))
                title.setTextSize(17)
                title.setTextColor(Color.BLACK)
                try:
                    title.setTypeface(None, Typeface.BOLD)
                except Exception:
                    pass
                card.addView(title)

                tip = TextView(activity)
                tip.setText("勾上 = 删除；不勾 = 保留。删除后会自动重新扫描、重写配置并推送。")
                tip.setTextSize(11)
                tip.setTextColor(Color.parseColor("#6B7280"))
                tip.setPadding(0, dp(4), 0, dp(10))
                card.addView(tip)

                sv = ScrollView(activity)
                lp = LinearLayout.LayoutParams(-1, int(sh * 0.55))
                sv.setLayoutParams(lp)

                list_box = LinearLayout(activity)
                list_box.setOrientation(LinearLayout.VERTICAL)
                sv.addView(list_box, LinearLayout.LayoutParams(-1, -2))
                card.addView(sv)

                checkboxes = []
                for s in sources:
                    cb = CheckBox(activity)
                    cb.setText(s["relative"])
                    cb.setTextSize(14)
                    cb.setTextColor(Color.BLACK)
                    cb.setPadding(dp(6), dp(8), dp(6), dp(8))
                    list_box.addView(cb)
                    checkboxes.append(cb)

                btn_row = LinearLayout(activity)
                btn_row.setOrientation(LinearLayout.HORIZONTAL)
                lp2 = LinearLayout.LayoutParams(-1, -2)
                lp2.setMargins(0, dp(14), 0, 0)
                btn_row.setLayoutParams(lp2)

                cancel_btn = TextView(activity)
                cancel_btn.setText("取消")
                cancel_btn.setTextSize(15)
                cancel_btn.setTextColor(Color.parseColor("#6B7280"))
                cancel_btn.setGravity(Gravity.CENTER)
                cancel_btn.setBackgroundColor(Color.parseColor("#F0F4FA"))
                cancel_btn.setPadding(0, dp(12), 0, dp(12))
                cancel_btn.setClickable(True)
                lpc = LinearLayout.LayoutParams(0, -2, 1.0)
                lpc.setMargins(0, 0, dp(6), 0)
                cancel_btn.setLayoutParams(lpc)

                class CancelClick(dynamic_proxy(OnClickListener)):
                    def onClick(self, v):
                        try:
                            dlg.dismiss()
                        except Exception:
                            pass
                cancel_btn.setOnClickListener(CancelClick())
                btn_row.addView(cancel_btn)

                delete_btn = TextView(activity)
                delete_btn.setText("删除选中并推送")
                delete_btn.setTextSize(15)
                delete_btn.setTextColor(Color.WHITE)
                delete_btn.setGravity(Gravity.CENTER)
                delete_btn.setBackgroundColor(Color.parseColor("#EF4444"))
                delete_btn.setPadding(0, dp(12), 0, dp(12))
                delete_btn.setClickable(True)
                delete_btn.setLayoutParams(LinearLayout.LayoutParams(0, -2, 1.0))

                def do_delete():
                    targets = []
                    for i, cb in enumerate(checkboxes):
                        try:
                            if bool(cb.isChecked()):
                                targets.append(sources[i])
                        except Exception:
                            pass

                    if not targets:
                        show_toast("未选择任何文件，请先勾选")
                        return

                    try:
                        dlg.dismiss()
                    except Exception:
                        pass

                    def run_delete():
                        try:
                            ok_cnt = 0
                            fail_msgs = []
                            with owner.lock:
                                for s in targets:
                                    ok, msg = owner._safe_delete_py(s["path"])
                                    if ok:
                                        ok_cnt += 1
                                    else:
                                        fail_msgs.append("{}: {}".format(s["relative"], msg))

                            push_msg = "未推送"
                            if ok_cnt > 0:
                                try:
                                    _, _, push_msg = owner._do_rescan_and_push()
                                except Exception as exc:
                                    push_msg = "重新扫描失败: {}".format(exc)

                            summary = "已删除 {} 个文件 | {}".format(ok_cnt, push_msg)
                            if fail_msgs:
                                summary += " | 失败 {} 个: {}".format(len(fail_msgs), "; ".join(fail_msgs[:3]))

                            class ToastR(dynamic_proxy(Runnable)):
                                def run(self):
                                    try:
                                        Toast.makeText(activity, summary[:220], Toast.LENGTH_LONG).show()
                                    except Exception:
                                        pass
                            activity.runOnUiThread(ToastR())
                        except Exception as exc:
                            err_msg = "删除异常: {}".format(exc)

                            class ToastErr(dynamic_proxy(Runnable)):
                                def run(self):
                                    try:
                                        Toast.makeText(activity, err_msg, Toast.LENGTH_LONG).show()
                                    except Exception:
                                        pass
                            activity.runOnUiThread(ToastErr())

                    threading.Thread(target=run_delete, daemon=True).start()

                class DeleteClick(dynamic_proxy(OnClickListener)):
                    def onClick(self, v):
                        do_delete()
                delete_btn.setOnClickListener(DeleteClick())
                btn_row.addView(delete_btn)

                card.addView(btn_row)

                dlg.setContentView(card)
                tw = int(sw * 0.92)
                w.setLayout(tw, LayoutParams.WRAP_CONTENT)
                dlg.show()
                owner._dialog_refs.append(dlg)
                owner._dialog_refs = owner._dialog_refs[-8:]
            except Exception as exc:
                try:
                    Toast = jclass("android.widget.Toast")
                    msg = "打开管理窗口失败: {}".format(exc)
                    Toast.makeText(activity, msg, Toast.LENGTH_LONG).show()
                except Exception:
                    pass

        class UIR(dynamic_proxy(Runnable)):
            def run(self):
                build_and_show()

        activity.runOnUiThread(UIR())
        return True, ""

    def _empty_py_status(self):
        return {
            "scan_time": "-", "found": 0, "included": 0, "skipped": 0,
            "write_state": "尚未扫描", "error": "", "warnings": [],
        }

    def _load_settings(self):
        if not os.path.isfile(SETTINGS_PATH):
            return
        try:
            with open(SETTINGS_PATH, "r", encoding="utf-8") as fp:
                data = json.load(fp)
            if isinstance(data, dict):
                value = str(data.get("scan_dir", "")).strip()
                if value:
                    self.scan_dir = value
                lh = str(data.get("ftp_host", "")).strip()
                if lh: self._ftp_last_host = lh
                lp = str(data.get("ftp_port", "")).strip()
                if lp: self._ftp_last_port = lp
                lu = str(data.get("ftp_user", "")).strip()
                if lu: self._ftp_last_user = lu
        except Exception:
            pass

    def _save_settings(self):
        try:
            if not os.path.isdir(TV_DIR):
                os.makedirs(TV_DIR, exist_ok=True)
            with open(SETTINGS_PATH, "w", encoding="utf-8") as fp:
                json.dump({
                    "scan_dir": self.scan_dir,
                    "ftp_host": getattr(self, "_ftp_last_host", ""),
                    "ftp_port": getattr(self, "_ftp_last_port", "21"),
                    "ftp_user": getattr(self, "_ftp_last_user", ""),
                }, fp, ensure_ascii=False, indent=2)
        except Exception:
            pass

    def _is_spider_file(self, path):
        try:
            with open(path, "rb") as fp:
                data = fp.read(256 * 1024)
            text = data.decode("utf-8", errors="ignore")
        except Exception:
            return False
        return bool(re.search(r"\bclass\s+Spider\s*(?:\(|:)", text))

    def _scan(self):
        self.py_sources = []
        self._py_status = self._empty_py_status()
        self._py_status["scan_time"] = time.strftime("%Y-%m-%d %H:%M:%S")

        root = os.path.abspath(os.path.expanduser(self.scan_dir))
        if not os.path.isdir(root):
            self._py_status["write_state"] = "目录不存在"
            self._py_status["error"] = "扫描目录不存在: {}".format(root)
            return False

        try:
            self_path = os.path.realpath(__file__)
        except Exception:
            self_path = ""

        found = included = skipped = 0
        for current, dirs, files in os.walk(root, topdown=True, followlinks=False):
            rel = os.path.relpath(current, root)
            depth = 0 if rel == "." else rel.count(os.sep) + 1
            dirs[:] = sorted(
                [d for d in dirs if not d.startswith(".") and d != "__pycache__"],
                key=lambda v: v.lower(),
            )
            if depth >= self.MAX_SCAN_DEPTH:
                dirs[:] = []

            for file_name in sorted(files, key=lambda v: v.lower()):
                if not file_name.lower().endswith(".py"):
                    continue
                if file_name == "__init__.py":
                    continue
                if found >= self.MAX_SCAN_FILES:
                    break
                full_path = os.path.join(current, file_name)
                if os.path.islink(full_path) or not os.path.isfile(full_path):
                    continue
                real_path = os.path.realpath(full_path)
                if self_path and real_path == self_path:
                    continue
                found += 1
                try:
                    stat = os.stat(real_path)
                    if stat.st_size <= 0 or stat.st_size > self.MAX_SOURCE_SIZE:
                        skipped += 1
                        continue
                except Exception:
                    skipped += 1
                    continue
                if not self._is_spider_file(real_path):
                    skipped += 1
                    continue
                relative = os.path.relpath(real_path, root).replace(os.sep, "/")
                self.py_sources.append({
                    "path": real_path,
                    "relative": relative,
                    "base_name": file_name[:-3],
                })
                included += 1

        self._apply_display_names()
        self._py_status["found"] = found
        self._py_status["included"] = included
        self._py_status["skipped"] = skipped
        self._py_status["write_state"] = "扫描完成"
        return True

    def _apply_display_names(self):
        counts = {}
        for source in self.py_sources:
            key = source["base_name"].lower()
            counts[key] = counts.get(key, 0) + 1
        for source in self.py_sources:
            base = source["base_name"]
            if counts.get(base.lower(), 0) > 1:
                folder = os.path.dirname(source["relative"])
                suffix = folder.replace("/", " · ") if folder else "根目录"
                source["name"] = "{} 【{}】┃[py]".format(base, suffix)
            else:
                source["name"] = base + "┃[py]"

    def _file_url(self, path):
        absolute = os.path.realpath(os.path.abspath(path))
        storage_root = os.path.realpath(STORAGE_ROOT)
        try:
            relative = os.path.relpath(absolute, storage_root).replace(os.sep, "/")
        except Exception:
            relative = ""
        if relative and relative != ".." and not relative.startswith("../"):
            return "file://" + relative.lstrip("/")
        return "file://" + absolute

    def _abs_file_url(self, path):
        return "file://" + os.path.realpath(os.path.abspath(path))

    def _source_hash(self, source):
        return hashlib.sha256(source["path"].encode("utf-8")).hexdigest()[:12]

    def _source_id(self, source):
        return "py_src_" + hashlib.sha256(source["path"].encode("utf-8")).hexdigest()[:16]

    def _find_source_by_hash(self, h):
        for s in self.py_sources:
            if self._source_hash(s) == h:
                return s
        return None

    def _find_py_source_by_id(self, sid):
        for s in self.py_sources:
            if self._source_id(s) == sid:
                return s
        return None

    def _build_site(self, source):
        return {
            "key": "local_py_" + self._source_hash(source),
            "name": source["name"],
            "type": 3,
            "api": self._file_url(source["path"]),
            "searchable": 1,
            "quickSearch": 1,
        }

    def _write_config_file(self, path, config):
        try:
            if not os.path.isdir(os.path.dirname(path)):
                os.makedirs(os.path.dirname(path), exist_ok=True)
            content = json.dumps(config, ensure_ascii=False, indent=2) + "\n"
            if os.path.isfile(path):
                try:
                    with open(path, "r", encoding="utf-8") as fp:
                        if fp.read() == content:
                            return True
                except Exception:
                    pass
            temp_path = path + ".tmp"
            with open(temp_path, "w", encoding="utf-8") as fp:
                fp.write(content); fp.flush(); os.fsync(fp.fileno())
            os.replace(temp_path, path)
            return True
        except Exception as exc:
            self._py_status["error"] = "写入配置失败: {}".format(exc)
            return False

    def _write_fengzhiling(self):
        if not self.py_sources:
            self._py_status["error"] = "未扫到任何 PY 源"
            return False
        return self._write_config_file(
            FENGLING_PATH, {"sites": [self._build_site(s) for s in self.py_sources]}
        )

    def _write_single_config(self, source):
        return self._write_config_file(SINGLE_PATH, {"sites": [self._build_site(source)]})

    def _push_config(self, url, name="推送接口"):
        try:
            from java import jclass
            port = int(jclass("com.github.catvod.Proxy").getPort())
            if port < 1:
                return False, "Proxy 端口未就绪"
            config = json.dumps(
                {"type": 0, "url": url, "name": name},
                ensure_ascii=False, separators=(",", ":"),
            )
            body = urllib.parse.urlencode(
                {"config": config, "targets": "[]", "force": "false"}
            ).encode("utf-8")
            req = urllib.request.Request(
                "http://127.0.0.1:{}/action?do=sync&mode=1&type=history".format(port),
                data=body,
                headers={
                    "Content-Type": "application/x-www-form-urlencoded; charset=utf-8",
                    "Connection": "close",
                },
            )
            opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
            with opener.open(req, timeout=5) as r:
                code = r.getcode()
            return True, "已推送 (HTTP {})".format(code)
        except Exception as e:
            return False, "推送失败: {}".format(e)

    def _push_all(self):
        if not self.py_sources:
            return False, "没有扫描到py爬虫，请重新设置目录"
        if not os.path.isfile(FENGLING_PATH):
            return False, "爬虫不存在"
        return self._push_config(self._abs_file_url(FENGLING_PATH), name="全部PY源")

    def _push_one(self, h):
        source = self._find_source_by_hash(h)
        if source is None:
            return False, "未找到该PY源"
        if not self._write_single_config(source):
            return False, "临时配置失败: {}".format(self._py_status.get("error", ""))
        return self._push_config(self._abs_file_url(SINGLE_PATH), name=source["name"])

    def _push_py_file(self, path):
        try:
            real = os.path.realpath(os.path.abspath(os.path.expanduser(str(path or ""))))
        except Exception as exc:
            return False, "路径无效: {}".format(exc)
        if not real or not os.path.isfile(real):
            return False, "文件不存在: {}".format(real)
        if not real.lower().endswith(".py"):
            return False, "只支持推送 .py 文件"
        try:
            size = os.path.getsize(real)
        except Exception:
            return False, "读取文件失败: {}".format(real)
        if size <= 0:
            return False, "文件为空，已跳过"
        if size > self.MAX_SOURCE_SIZE:
            return False, "文件超过 {} 上限".format(self._format_size(self.MAX_SOURCE_SIZE))

        base = os.path.basename(real)[:-3].strip() or "未命名"
        source = {
            "path": real,
            "base_name": base,
            "relative": os.path.basename(real),
            "name": base + "┃[py]",
        }
        with self.lock:
            if not self._write_single_config(source):
                return False, "临时配置失败: {}".format(self._py_status.get("error", ""))
            ok, msg = self._push_config(self._abs_file_url(SINGLE_PATH), name=source["name"])
        if not ok:
            return False, "推送失败\n{}".format(msg)
        if not self._is_spider_file(real):
            msg += "\n⚠ 未检测到 class Spider，若无法加载请检查文件"
        return True, "已推送 {}\n{}".format(source["name"], msg)

    def _refresh(self):
        ok = self._scan()
        if ok and self.py_sources:
            self._write_fengzhiling()
        return ok

    def _current_android_activity(self, jclass):
        app_class = jclass("com.fongmi.android.tv.App")
        activity_class = jclass("android.app.Activity")
        modifier_class = jclass("java.lang.reflect.Modifier")
        app_info = app_class.getClass()
        activity_info = activity_class.getClass()

        for method in app_info.getDeclaredMethods():
            try:
                if not modifier_class.isStatic(method.getModifiers()):
                    continue
                if len(method.getParameterTypes()) != 0:
                    continue
                if not activity_info.isAssignableFrom(method.getReturnType()):
                    continue
                method.setAccessible(True)
                try:
                    activity = method.invoke(None, [])
                except Exception:
                    activity = method.invoke(None)
                if activity is not None:
                    return activity
            except Exception:
                continue

        app = None
        for field in app_info.getDeclaredFields():
            try:
                if not modifier_class.isStatic(field.getModifiers()):
                    continue
                if not app_info.isAssignableFrom(field.getType()):
                    continue
                field.setAccessible(True)
                app = field.get(None)
                if app is not None:
                    break
            except Exception:
                continue
        if app is not None:
            for field in app.getClass().getDeclaredFields():
                try:
                    if modifier_class.isStatic(field.getModifiers()):
                        continue
                    if not activity_info.isAssignableFrom(field.getType()):
                        continue
                    field.setAccessible(True)
                    activity = field.get(app)
                    if activity is not None:
                        return activity
                except Exception:
                    continue
        raise ValueError("未找到当前 Android 页面")

    def _open_in_browser(self, url):
        url = str(url or "").strip()
        if not url:
            return False
        try:
            from java import jclass
            activity = self._current_android_activity(jclass)
            Intent = jclass("android.content.Intent")
            Uri = jclass("android.net.Uri")
            intent = Intent(Intent.ACTION_VIEW)
            intent.setData(Uri.parse(url))
            intent.addFlags(Intent.FLAG_ACTIVITY_NEW_TASK)
            activity.startActivity(intent)
            return True
        except Exception as e:
            self._show_toast("打开浏览器失败: {}".format(e))
            return False

    def _open_dir_browser(self):
        try:
            from java import dynamic_proxy, jclass, jarray
            from java.lang import String as JString
            toast_class = jclass("android.widget.Toast")
            click_listener = jclass("android.content.DialogInterface$OnClickListener")
            runnable_class = jclass("java.lang.Runnable")
            try:
                builder_class = jclass("com.google.android.material.dialog.MaterialAlertDialogBuilder")
            except Exception:
                builder_class = jclass("android.app.AlertDialog$Builder")
            activity = self._current_android_activity(jclass)
            owner = self

            def _can_list(p):
                try:
                    if not p or not os.path.isdir(p):
                        return False
                    os.listdir(p)
                    return True
                except Exception:
                    return False

            anchor = os.path.realpath(STORAGE_ROOT)
            if not _can_list(anchor):
                for _c in ("/storage/emulated/0", "/sdcard"):
                    if _can_list(_c):
                        anchor = _c
                        break

            try:
                candidate = os.path.abspath(os.path.expanduser(owner.scan_dir or ""))
            except Exception:
                candidate = ""
            start = candidate if _can_list(candidate) else anchor

            state = {
                "path": start,
                "showing": False,
                "dialog": None,
                "history": [],
                "anchor": anchor,
            }

            def list_dirs(path):
                try:
                    return sorted([d for d in os.listdir(path)
                                   if os.path.isdir(os.path.join(path, d)) and not d.startswith(".")],
                                  key=lambda v: v.lower())
                except Exception:
                    return []

            def build_items(path):
                dirs = list_dirs(path)
                labels = ["⬆  返回上级"]
                if not dirs:
                    labels.append("🏠  存储根目录")
                else:
                    for d in dirs:
                        labels.append("📁  " + d)
                return labels, dirs

            def dismiss_current():
                d = state.get("dialog")
                if d is not None:
                    try:
                        d.dismiss()
                    except Exception:
                        pass
                state["dialog"] = None

            def schedule_show():
                if state["showing"]:
                    return
                state["showing"] = True
                activity.runOnUiThread(ShowRunner())

            def navigate_to(new_path):
                if new_path and new_path != state["path"]:
                    state["history"].append(state["path"])
                    state["path"] = new_path
                    dismiss_current()
                    schedule_show()

            def go_back():
                while state["history"]:
                    prev = state["history"].pop()
                    if _can_list(prev):
                        state["path"] = prev
                        dismiss_current()
                        schedule_show()
                        return
                cur = state["path"]
                parent = os.path.dirname(cur.rstrip("/")) or "/"
                if parent and parent != cur and _can_list(parent):
                    state["path"] = parent
                    dismiss_current()
                    schedule_show()
                    return
                if cur != state["anchor"] and _can_list(state["anchor"]):
                    state["path"] = state["anchor"]
                    dismiss_current()
                    schedule_show()
                    return
                try:
                    toast_class.makeText(activity, "已到最上层目录", toast_class.LENGTH_SHORT).show()
                except Exception:
                    pass
                dismiss_current()
                schedule_show()

            def use_current():
                path = state["path"]
                with owner.lock:
                    owner.scan_dir = path
                    owner._save_settings()
                    try:
                        owner._refresh()
                    except Exception as exc:
                        try:
                            toast_class.makeText(activity, "扫描失败: " + str(exc), toast_class.LENGTH_LONG).show()
                        except Exception:
                            pass
                        return
                dismiss_current()
                try:
                    n = len(owner.py_sources)
                    if n == 0:
                        toast_class.makeText(activity, "已设置，但该目录下未找到 PY 文件", toast_class.LENGTH_LONG).show()
                    else:
                        toast_class.makeText(activity, "已扫描: {} 个".format(n), toast_class.LENGTH_LONG).show()
                except Exception:
                    pass

            class ItemClick(dynamic_proxy(click_listener)):
                def onClick(self, dialog, which):
                    try:
                        idx = int(which)
                        path = state["path"]
                        labels, dirs = build_items(path)
                        if idx == 0:
                            go_back()
                            return
                        if not dirs:
                            if idx == 1:
                                state["history"] = []
                                if state["path"] != state["anchor"]:
                                    state["path"] = state["anchor"]
                                dismiss_current()
                                schedule_show()
                            return
                        di = idx - 1
                        if 0 <= di < len(dirs):
                            navigate_to(os.path.join(path, dirs[di]))
                    except Exception:
                        pass

            class UseButton(dynamic_proxy(click_listener)):
                def onClick(self, dialog, which):
                    try:
                        use_current()
                    except Exception:
                        pass

            class ShowRunner(dynamic_proxy(runnable_class)):
                def run(self):
                    try:
                        path = state["path"]
                        labels, _ = build_items(path)
                        arr = jarray(JString)(labels)
                        b = builder_class(activity)
                        b.setTitle(path)
                        b.setItems(arr, ItemClick())
                        b.setPositiveButton("使用此目录", UseButton())
                        b.setNegativeButton("取消", None)
                        d = b.show()
                        state["dialog"] = d
                        owner._dialog_refs.append(d)
                        owner._dialog_refs = owner._dialog_refs[-8:]
                    except Exception:
                        pass
                    finally:
                        state["showing"] = False

            schedule_show()
            return True, ""
        except Exception as exc:
            return False, str(exc)

    def _read_clip_and_push(self):
        def work():
            try:
                from java import jclass
                ctx = jclass("android.app.ActivityThread").currentApplication()
                cm = ctx.getSystemService(ctx.CLIPBOARD_SERVICE)
                clip = cm.getPrimaryClip()
                if not clip or clip.getItemCount() < 1:
                    return
                text = str(clip.getItemAt(0).coerceToText(ctx)).strip()
                try:
                    ClipData = jclass("android.content.ClipData")
                    cm.setPrimaryClip(ClipData.newPlainText("", ""))
                except Exception:
                    pass
                if text.startswith(PLAY_FLAG):
                    raw = text[len(PLAY_FLAG):].strip()
                    if "||" in raw:
                        url, title = raw.split("||", 1)
                    else:
                        url, title = raw.strip(), "播放"
                    if url.startswith(("http://", "https://")):
                        self._play_url_native(url.strip(), title.strip())
                    return
                if not text.startswith(PUSH_FLAG):
                    return
                url = text[len(PUSH_FLAG):].strip()
                if url.startswith(("http://", "https://")):
                    self._push_config(url, name="推送")
            except Exception:
                pass
        threading.Thread(target=work).start()

    def _play_url_native(self, url, title="播放"):
        try:
            from java import jclass
        except Exception:
            return False
        try:
            activity = self._current_android_activity(jclass)
        except Exception:
            return False
        Intent = jclass("android.content.Intent")
        Uri = jclass("android.net.Uri")
        try:
            intent = Intent(Intent.ACTION_SEND)
            intent.setType("text/plain")
            intent.putExtra(Intent.EXTRA_TEXT, url)
            try:
                intent.setPackage(activity.getPackageName())
            except Exception:
                pass
            activity.startActivity(intent)
            return True
        except Exception:
            pass
        try:
            vi = Intent(Intent.ACTION_VIEW)
            vi.setDataAndType(Uri.parse(url), "video/*")
            activity.startActivity(vi)
            return True
        except Exception:
            pass
        return False

    def _show_web_dialog(self, url=""):
        title_text = self._cur_name or "网页浏览"

        def launch():
            try:
                from java import jclass, dynamic_proxy
                from java.lang import Runnable
            except Exception:
                return

            try:
                JClass = jclass("java.lang.Class")
                AT = JClass.forName("android.app.ActivityThread")
                currentAT = AT.getMethod("currentActivityThread").invoke(None)
                mActivities = AT.getDeclaredField("mActivities")
                mActivities.setAccessible(True)
                values = mActivities.get(currentAT).values()
                try:
                    records = values.toArray()
                except Exception:
                    records = values.getClass().getMethod("toArray").invoke(values)

                act = None
                for record in records:
                    try:
                        rc = record.getClass()
                        pf = rc.getDeclaredField("paused")
                        pf.setAccessible(True)
                        if not pf.getBoolean(record):
                            af = rc.getDeclaredField("activity")
                            af.setAccessible(True)
                            act = af.get(record)
                            break
                    except Exception:
                        continue
                if not act:
                    return

                self_ref = self

                class UIR(dynamic_proxy(Runnable)):
                    def __init__(self, fn):
                        super().__init__()
                        self.fn = fn
                    def run(self):
                        try:
                            self.fn()
                        except Exception:
                            pass

                def build():
                    Dialog = jclass("android.app.Dialog")
                    TextView = jclass("android.widget.TextView")
                    LinearLayout = jclass("android.widget.LinearLayout")
                    WebView = jclass("android.webkit.WebView")
                    WebViewClient = jclass("android.webkit.WebViewClient")
                    WebChromeClient = jclass("android.webkit.WebChromeClient")
                    DownloadListener = jclass("android.webkit.DownloadListener")
                    GD = jclass("android.graphics.drawable.GradientDrawable")
                    CD = jclass("android.graphics.drawable.ColorDrawable")
                    Color = jclass("android.graphics.Color")
                    Gravity = jclass("android.view.Gravity")
                    LayoutParams = jclass("android.view.WindowManager$LayoutParams")

                    try:
                        R_style = jclass("android.R$style")
                        field = R_style.getField("Theme_Black_NoTitleBar_Fullscreen")
                        theme_id = int(field.getInt(None))
                        dialog = Dialog(act, theme_id)
                    except Exception:
                        dialog = Dialog(act)

                    w = dialog.getWindow()
                    try:
                        w.setBackgroundDrawable(CD(Color.TRANSPARENT))
                    except Exception:
                        pass
                    try:
                        w.getDecorView().setPadding(0, 0, 0, 0)
                    except Exception:
                        pass

                    try:
                        flags = (
                            LayoutParams.FLAG_LAYOUT_NO_LIMITS |
                            LayoutParams.FLAG_LAYOUT_IN_SCREEN |
                            LayoutParams.FLAG_FULLSCREEN |
                            LayoutParams.FLAG_DRAWS_SYSTEM_BAR_BACKGROUNDS
                        )
                        w.setFlags(flags, flags)
                    except Exception:
                        pass

                    try:
                        lp = w.getAttributes()
                        lp.layoutInDisplayCutoutMode = 1
                        w.setAttributes(lp)
                    except Exception:
                        pass

                    try:
                        View = jclass("android.view.View")
                        ui = (
                            View.SYSTEM_UI_FLAG_LAYOUT_STABLE |
                            View.SYSTEM_UI_FLAG_LAYOUT_FULLSCREEN |
                            View.SYSTEM_UI_FLAG_LAYOUT_HIDE_NAVIGATION |
                            View.SYSTEM_UI_FLAG_FULLSCREEN |
                            View.SYSTEM_UI_FLAG_HIDE_NAVIGATION |
                            View.SYSTEM_UI_FLAG_IMMERSIVE_STICKY
                        )
                        w.getDecorView().setSystemUiVisibility(ui)
                    except Exception:
                        pass

                    dialog.setCanceledOnTouchOutside(False)

                    root = LinearLayout(act)
                    root.setOrientation(LinearLayout.VERTICAL)
                    try:
                        root.setBackgroundColor(Color.WHITE)
                    except Exception:
                        pass
                    root.setPadding(0, 0, 0, 0)
                    try:
                        root.setFitsSystemWindows(False)
                    except Exception:
                        pass

                    title = TextView(act)
                    title.setText(title_text)
                    title.setTextSize(16)
                    title.setTextColor(Color.BLACK)
                    title.setGravity(Gravity.CENTER)
                    title.setPadding(0, 40, 0, 16)
                    root.addView(title)

                    try:
                        web = WebView(act)
                    except Exception as e:
                        return
                    web.setLayoutParams(LinearLayout.LayoutParams(-1, 0, 1.0))

                    try:
                        s = web.getSettings()
                        s.setJavaScriptEnabled(True)
                        s.setDomStorageEnabled(True)
                        s.setAllowFileAccess(True)
                        s.setLoadWithOverviewMode(True)
                        s.setUseWideViewPort(True)
                        s.setJavaScriptCanOpenWindowsAutomatically(False)
                        s.setSupportMultipleWindows(False)
                        if UA:
                            s.setUserAgentString(UA)
                        try:
                            s.setMixedContentMode(0)
                        except Exception:
                            pass
                    except Exception:
                        pass

                    try:
                        JSBridge = jclass("android.webkit.JavascriptInterface")
                        class Bridge(dynamic_proxy(JSBridge)):
                            def closeDialog(self):
                                try:
                                    dialog.dismiss()
                                except Exception:
                                    pass
                                return "ok"
                        web.addJavascriptInterface(Bridge(), "TB")
                    except Exception:
                        pass

                    try:
                        class ClientCls(dynamic_proxy(WebViewClient)):
                            def shouldOverrideUrlLoading(self, view, u):
                                try:
                                    s_url = str(u.toString())
                                    if not (s_url.startswith("http://") or
                                            s_url.startswith("https://")):
                                        return True
                                    if ALLOW_DOMAIN and not s_url.startswith(ALLOW_DOMAIN):
                                        return True
                                    view.loadUrl(s_url)
                                    return True
                                except Exception:
                                    return True
                            def onReceivedSslError(self, view, handler, error):
                                handler.proceed()
                        web.setWebViewClient(ClientCls())
                    except Exception:
                        pass

                    try:
                        class ChromeCls(dynamic_proxy(WebChromeClient)):
                            def onCreateWindow(self, view, isDialog, isUserGesture, resultMsg):
                                return False
                        web.setWebChromeClient(ChromeCls())
                    except Exception:
                        pass

                    try:
                        class DL(dynamic_proxy(DownloadListener)):
                            def onDownloadStart(self, u, ua, cd, mime, length):
                                return
                        web.setDownloadListener(DL())
                    except Exception:
                        pass

                    try:
                        web.loadUrl(url)
                    except Exception:
                        pass

                    root.addView(web)
                    dialog.setContentView(root)

                    try:
                        class DismissListener(dynamic_proxy(
                            jclass("android.content.DialogInterface$OnDismissListener")
                        )):
                            def onDismiss(self, dlg):
                                self_ref._read_clip_and_push()
                        dialog.setOnDismissListener(DismissListener())
                    except Exception:
                        pass

                    try:
                        w.setGravity(Gravity.TOP | Gravity.START)
                    except Exception:
                        pass
                    try:
                        w.setLayout(LayoutParams.MATCH_PARENT, LayoutParams.MATCH_PARENT)
                    except Exception:
                        try:
                            w.setLayout(-1, -1)
                        except Exception:
                            pass

                    dialog.show()

                    try:
                        View = jclass("android.view.View")
                        ui = (
                            View.SYSTEM_UI_FLAG_LAYOUT_STABLE |
                            View.SYSTEM_UI_FLAG_LAYOUT_FULLSCREEN |
                            View.SYSTEM_UI_FLAG_LAYOUT_HIDE_NAVIGATION |
                            View.SYSTEM_UI_FLAG_FULLSCREEN |
                            View.SYSTEM_UI_FLAG_HIDE_NAVIGATION |
                            View.SYSTEM_UI_FLAG_IMMERSIVE_STICKY
                        )
                        w.getDecorView().setSystemUiVisibility(ui)
                    except Exception:
                        pass

                    try:
                        w.setLayout(LayoutParams.MATCH_PARENT, LayoutParams.MATCH_PARENT)
                    except Exception:
                        pass

                act.runOnUiThread(UIR(build))
            except Exception as e:
                pass

        threading.Thread(target=launch).start()

    def _get_local_ip(self):
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            try:
                s.connect(("8.8.8.8", 80))
                ip = s.getsockname()[0]
            finally:
                s.close()
            if ip and not ip.startswith("127."):
                return ip
        except Exception:
            pass
        try:
            ip = socket.gethostbyname(socket.gethostname())
            if ip and not ip.startswith("127."):
                return ip
        except Exception:
            pass
        return "127.0.0.1"

    def _get_ip_prefix(self):
        ip = self._get_local_ip()
        if not ip or ip.startswith("127."):
            return ""
        parts = ip.split(".")
        if len(parts) != 4:
            return ""
        return ".".join(parts[:3]) + "."

    def _sanitize_filename(self, name):
        name = str(name or "file")
        for ch in '\\/:*?"<>|':
            name = name.replace(ch, '_')
        name = name.strip() or "file"
        if len(name) > 200:
            name = name[:200]
        return name

    def _format_size(self, size):
        try:
            size = int(size)
        except Exception:
            return "?"
        if size < 1024:
            return "{} B".format(size)
        elif size < 1024 * 1024:
            return "{:.1f} KB".format(size / 1024)
        elif size < 1024 * 1024 * 1024:
            return "{:.1f} MB".format(size / 1024 / 1024)
        return "{:.2f} GB".format(size / 1024 / 1024 / 1024)

    def _normalize_addr(self, user_input, default_port=SHARE_PORT_START):
        s = str(user_input or "").strip()
        if not s:
            return ""
        if s.startswith(SHARE_FLAG):
            s = s[len(SHARE_FLAG):].strip()
        if s.startswith(("http://", "https://")):
            return s.rstrip("/")
        s = s.replace("http://", "").replace("https://", "").strip("/")

        if re.match(r"^\d{1,3}(?:\.\d{1,3}){3}", s):
            if ":" not in s:
                s += ":" + str(default_port)
            return "http://" + s

        prefix = self._get_ip_prefix()
        if prefix:
            m = re.match(r"^(\d{1,3})(?::(\d{1,5}))?$", s)
            if m:
                last = m.group(1)
                port = m.group(2) or str(default_port)
                return "http://{}{}:{}".format(prefix, last, port)

        return "http://" + s

    def _copy_to_clipboard(self, text):
        try:
            from java import jclass
            ctx = jclass("android.app.ActivityThread").currentApplication()
            cm = ctx.getSystemService(ctx.CLIPBOARD_SERVICE)
            ClipData = jclass("android.content.ClipData")
            cm.setPrimaryClip(ClipData.newPlainText("", text))
            return True
        except Exception:
            return False

    def _list_received_files(self):
        results = []
        if not os.path.isdir(RECV_FOLDER):
            return results
        try:
            for name in os.listdir(RECV_FOLDER):
                if name.startswith("."):
                    continue
                full = os.path.join(RECV_FOLDER, name)
                if not os.path.isfile(full):
                    continue
                try:
                    stat = os.stat(full)
                    results.append({"name": name, "path": full,
                                    "size": stat.st_size, "mtime": stat.st_mtime})
                except Exception:
                    continue
        except Exception:
            pass
        results.sort(key=lambda x: x["mtime"], reverse=True)
        return results

    def _guess_mime(self, filename):
        ext = os.path.splitext(str(filename))[1].lower()
        mimes = {
            ".jpg": "image/jpeg", ".jpeg": "image/jpeg", ".png": "image/png",
            ".gif": "image/gif", ".webp": "image/webp", ".bmp": "image/bmp",
            ".mp4": "video/mp4", ".mkv": "video/x-matroska", ".avi": "video/x-msvideo",
            ".mov": "video/quicktime", ".flv": "video/x-flv", ".ts": "video/mp2t",
            ".mp3": "audio/mpeg", ".wav": "audio/wav", ".flac": "audio/flac",
            ".m4a": "audio/mp4", ".ogg": "audio/ogg",
            ".txt": "text/plain", ".json": "application/json",
            ".pdf": "application/pdf", ".zip": "application/zip",
            ".py": "text/x-python", ".apk": "application/vnd.android.package-archive",
            ".html": "text/html", ".htm": "text/html",
        }
        return mimes.get(ext, "*/*")

    def _open_received_file(self, activity, item):
        try:
            from java import jclass
            toast_class = jclass("android.widget.Toast")
            path = item.get("path", "")
            if not path or not os.path.isfile(path):
                try:
                    toast_class.makeText(activity, "文件不存在", toast_class.LENGTH_SHORT).show()
                except Exception:
                    pass
                return
            try:
                StrictMode = jclass("android.os.StrictMode")
                VmPolicyBuilder = jclass("android.os.StrictMode$VmPolicy$Builder")
                StrictMode.setVmPolicy(VmPolicyBuilder().build())
            except Exception:
                pass
            Intent = jclass("android.content.Intent")
            Uri = jclass("android.net.Uri")
            File = jclass("java.io.File")
            mime = self._guess_mime(path)
            try:
                intent = Intent(Intent.ACTION_VIEW)
                intent.setDataAndType(Uri.fromFile(File(path)), mime)
                intent.addFlags(Intent.FLAG_ACTIVITY_NEW_TASK)
                try:
                    intent.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
                except Exception:
                    pass
                activity.startActivity(intent)
                return
            except Exception:
                pass
            try:
                intent2 = Intent(Intent.ACTION_VIEW)
                intent2.setDataAndType(Uri.fromFile(File(path)), "*/*")
                intent2.addFlags(Intent.FLAG_ACTIVITY_NEW_TASK)
                activity.startActivity(intent2)
                return
            except Exception:
                pass
            try:
                toast_class.makeText(activity, "无法打开\n" + path, toast_class.LENGTH_LONG).show()
            except Exception:
                pass
        except Exception:
            pass

    def _stop_send_server(self):
        if self._send_server is not None:
            try:
                self._send_server.shutdown()
                self._send_server.server_close()
            except Exception:
                pass
            self._send_server = None
            self._send_port = 0
            self._send_file_path = ""
            self._send_file_name = ""

    def _build_send_handler(self):
        owner = self

        class Handler(BaseHTTPRequestHandler):
            def do_GET(self):
                try:
                    self._handle()
                except Exception as e:
                    try:
                        self._send_simple(500, "text/plain; charset=utf-8",
                                          "Error: {}".format(e).encode("utf-8"))
                    except Exception:
                        pass

            def _handle(self):
                path = urllib.parse.unquote(
                    urllib.parse.urlparse(self.path).path.strip("/")
                )
                if path == "info":
                    try:
                        size = os.path.getsize(owner._send_file_path)
                    except Exception:
                        size = 0
                    payload = json.dumps({
                        "py_helper_file": True,
                        "name": owner._send_file_name,
                        "size": size,
                        "version": owner.VERSION,
                    }, ensure_ascii=False).encode("utf-8")
                    self._send_simple(200, "application/json; charset=utf-8", payload)
                    return
                if path in ("", "index.html"):
                    self._send_index()
                    return
                if path == "download":
                    fp = owner._send_file_path
                    if not os.path.isfile(fp):
                        self._send_simple(404, "text/plain; charset=utf-8", b"File not found")
                        return
                    try:
                        size = os.path.getsize(fp)
                    except Exception:
                        size = 0
                    fn = owner._send_file_name
                    encoded = urllib.parse.quote(fn)
                    self.send_response(200)
                    self.send_header("Content-Type", "application/octet-stream")
                    self.send_header("Content-Length", str(size))
                    self.send_header(
                        "Content-Disposition",
                        'attachment; filename="{}"; filename*=UTF-8\'\'{}'.format(encoded, encoded)
                    )
                    self.send_header("Access-Control-Allow-Origin", "*")
                    self.end_headers()
                    with open(fp, "rb") as f:
                        while True:
                            chunk = f.read(FILE_CHUNK)
                            if not chunk:
                                break
                            self.wfile.write(chunk)
                    return
                self._send_simple(404, "text/plain; charset=utf-8", b"Not Found")

            def _send_simple(self, code, ctype, data):
                self.send_response(code)
                self.send_header("Content-Type", ctype)
                self.send_header("Content-Length", str(len(data)))
                self.send_header("Access-Control-Allow-Origin", "*")
                self.send_header("Cache-Control", "no-store")
                self.end_headers()
                self.wfile.write(data)

            def _send_index(self):
                ip = owner._get_local_ip()
                port = owner._send_port
                base = "http://{}:{}".format(ip, port)
                try:
                    size_str = owner._format_size(os.path.getsize(owner._send_file_path))
                except Exception:
                    size_str = "?"
                name = owner._send_file_name
                html = (
                    '<!DOCTYPE html><html><head><meta charset="utf-8">'
                    '<meta name="viewport" content="width=device-width,initial-scale=1">'
                    '<title>PY助手 · 发送</title>'
                    '<style>*{margin:0;padding:0;box-sizing:border-box}'
                    'body{font-family:-apple-system,sans-serif;background:#f0f4fa;padding:16px;line-height:1.6}'
                    '.wrap{max-width:600px;margin:0 auto}'
                    '.head{background:linear-gradient(135deg,#4A90E2,#6BA8E8);color:#fff;'
                    'padding:22px;border-radius:16px;margin-bottom:14px}'
                    '.head h1{font-size:20px;margin-bottom:4px}'
                    '.head .s{font-size:12px;opacity:.9;word-break:break-all}'
                    '.card{background:#fff;border-radius:16px;padding:20px}'
                    '.file{display:flex;align-items:center;gap:12px;background:#F0F4FA;'
                    'padding:14px;border-radius:12px;margin-bottom:14px}'
                    '.file .ico{font-size:30px}'
                    '.file .t{flex:1}'
                    '.file .nm{font-weight:600;font-size:15px;word-break:break-all}'
                    '.file .sz{font-size:12px;color:#6B7280;margin-top:2px}'
                    '.file a{background:#10B981;color:#fff;text-decoration:none;'
                    'padding:10px 20px;border-radius:10px;font-weight:600;font-size:14px}'
                    '</style></head><body><div class="wrap">'
                    '<div class="head"><h1>📤 PY助手 · 发送</h1>'
                    '<div class="s">' + base + '</div></div>'
                    '<div class="card"><div class="file">'
                    '<div class="ico">📄</div><div class="t">'
                    '<div class="nm">' + name + '</div>'
                    '<div class="sz">' + size_str + '</div></div>'
                    '<a href="/download">下载</a></div>'
                    '</div></div></body></html>'
                )
                self._send_simple(200, "text/html; charset=utf-8", html.encode("utf-8"))

            def log_message(self, fmt, *args):
                pass
        return Handler

    def _start_send_server_for_file(self, file_path):
        if not os.path.isfile(file_path):
            self._show_toast("文件不存在")
            return
        try:
            size = os.path.getsize(file_path)
            if size <= 0:
                self._show_toast("空文件")
                return
            if size > 2 * 1024 * 1024 * 1024:
                self._show_toast("文件过大 (>2GB)")
                return
        except Exception as e:
            self._show_toast("读取失败: " + str(e))
            return

        if self._send_server is not None:
            self._stop_send_server()

        self._send_file_path = os.path.abspath(file_path)
        self._send_file_name = os.path.basename(file_path)

        try:
            handler = self._build_send_handler()
        except Exception as e:
            self._show_toast("构建失败: " + str(e))
            return

        last_err = ""
        for i in range(SHARE_MAX_TRIES):
            port = SHARE_PORT_START + i
            try:
                server = ThreadingHTTPServer(("0.0.0.0", port), handler)
                server.daemon_threads = True
                th = threading.Thread(target=server.serve_forever, daemon=True)
                th.start()
                self._send_server = server
                self._send_port = port
                ip = self._get_local_ip()
                url = "http://{}:{}".format(ip, port)
                print(">>> 文件分享启动:", url)
                self._show_send_url_dialog(url)
                return
            except OSError as e:
                last_err = str(e)
                continue
            except Exception as e:
                last_err = str(e)
                continue
        self._show_toast("端口全被占用: " + last_err)

    def _build_pretty_dialog(self, activity, title, subtitle, content_builder, buttons):
        try:
            from java import dynamic_proxy, jclass
            from java.lang import Runnable
        except Exception as e:
            return

        def build():
            try:
                Dialog = jclass("android.app.Dialog")
                LayoutParams = jclass("android.view.WindowManager$LayoutParams")
                LinearLayout = jclass("android.widget.LinearLayout")
                TextView = jclass("android.widget.TextView")
                Color = jclass("android.graphics.Color")
                GD = jclass("android.graphics.drawable.GradientDrawable")
                CD = jclass("android.graphics.drawable.ColorDrawable")
                Gravity = jclass("android.view.Gravity")
                Typeface = jclass("android.graphics.Typeface")
                OnClickListener = jclass("android.view.View$OnClickListener")

                dm = activity.getResources().getDisplayMetrics()
                density = dm.density
                sw = dm.widthPixels

                def dp(v):
                    return int(round(density * v))

                colors = {
                    "primary": Color.parseColor("#4A90E2"),
                    "bg_soft": Color.parseColor("#F0F4FA"),
                    "text_main": Color.parseColor("#1F2937"),
                    "text_sub": Color.parseColor("#6B7280"),
                    "white": Color.parseColor("#FFFFFF"),
                    "green": Color.parseColor("#10B981"),
                    "danger": Color.parseColor("#EF4444"),
                }

                def rbg(color, radius_dp):
                    g = GD()
                    g.setShape(GD.RECTANGLE)
                    g.setColor(color)
                    g.setCornerRadius(float(dp(radius_dp)))
                    return g

                dlg = Dialog(activity)
                dlg.requestWindowFeature(1)
                w = dlg.getWindow()
                w.setBackgroundDrawable(CD(Color.TRANSPARENT))
                w.setGravity(Gravity.CENTER)

                card = LinearLayout(activity)
                card.setOrientation(LinearLayout.VERTICAL)
                card.setBackground(rbg(colors["white"], 18))
                card.setPadding(dp(22), dp(22), dp(22), dp(18))

                t = TextView(activity)
                t.setText(title or "")
                t.setTextSize(18)
                t.setTextColor(colors["text_main"])
                try:
                    t.setTypeface(None, Typeface.BOLD)
                except Exception:
                    pass
                card.addView(t)

                if subtitle:
                    s = TextView(activity)
                    s.setText(subtitle)
                    s.setTextSize(12)
                    s.setTextColor(colors["text_sub"])
                    s.setPadding(0, dp(4), 0, dp(14))
                    try:
                        s.setLineSpacing(dp(3), 1.0)
                    except Exception:
                        pass
                    card.addView(s)

                content = content_builder(dp, colors, rbg)
                if content is not None:
                    card.addView(content)

                if buttons:
                    btn_box = LinearLayout(activity)
                    btn_box.setOrientation(LinearLayout.HORIZONTAL)
                    btn_box.setPadding(0, dp(16), 0, 0)

                    btn_count = len(buttons)
                    for idx, spec in enumerate(buttons):
                        btext = spec.get("text", "")
                        bprimary = spec.get("primary", False)
                        bcb = spec.get("on_click")
                        bdanger = spec.get("danger", False)

                        btn = TextView(activity)
                        btn.setText(btext)
                        btn.setTextSize(15)
                        btn.setTextColor(colors["white"] if bprimary else colors["text_sub"])
                        btn.setGravity(Gravity.CENTER)
                        if bprimary:
                            bg = colors["danger"] if bdanger else colors["primary"]
                            btn.setBackground(rbg(bg, 24))
                            try:
                                btn.setTypeface(None, Typeface.BOLD)
                            except Exception:
                                pass
                        else:
                            btn.setBackground(rbg(colors["bg_soft"], 24))
                        btn.setClickable(True)

                        lp = LinearLayout.LayoutParams(0, dp(46), 1.0)
                        lm = dp(4) if idx > 0 else 0
                        rm = dp(4) if idx < btn_count - 1 else 0
                        lp.setMargins(lm, 0, rm, 0)
                        btn.setLayoutParams(lp)

                        if bcb:
                            class BtnClick(dynamic_proxy(OnClickListener)):
                                def __init__(self, cb):
                                    super().__init__()
                                    self.cb = cb

                                def onClick(self, v):
                                    try:
                                        self.cb(dlg)
                                    except Exception as e:
                                        pass
                            btn.setOnClickListener(BtnClick(bcb))

                        btn_box.addView(btn)
                    card.addView(btn_box)

                dlg.setContentView(card)
                tw = int(sw * 0.86)
                mw = dp(420)
                if tw > mw:
                    tw = mw
                w.setLayout(tw, LayoutParams.WRAP_CONTENT)
                dlg.show()
                self._dialog_refs.append(dlg)
                self._dialog_refs = self._dialog_refs[-8:]
            except Exception as e:
                pass

        class UIR(dynamic_proxy(Runnable)):
            def run(self):
                build()

        activity.runOnUiThread(UIR())

    def _show_send_file_dialog(self):
        try:
            from java import dynamic_proxy, jclass, jarray
            from java.lang import String as JString
            from java.lang import Runnable
        except Exception as e:
            return
        try:
            activity = self._current_android_activity(jclass)
        except Exception as e:
            return

        owner = self
        toast_class = jclass("android.widget.Toast")
        click_listener = jclass("android.content.DialogInterface$OnClickListener")
        runnable_class = jclass("java.lang.Runnable")
        try:
            builder_class = jclass("com.google.android.material.dialog.MaterialAlertDialogBuilder")
        except Exception:
            builder_class = jclass("android.app.AlertDialog$Builder")

        start = STORAGE_ROOT
        state = {"path": start, "showing": False, "dialog": None}

        def list_dir(path):
            try:
                entries = sorted(os.listdir(path), key=lambda v: v.lower())
            except Exception:
                return [], []
            dirs, files = [], []
            for e in entries:
                if e.startswith("."):
                    continue
                full = os.path.join(path, e)
                try:
                    if os.path.isdir(full):
                        dirs.append(e)
                    elif os.path.isfile(full):
                        files.append(e)
                except Exception:
                    continue
            return dirs, files

        def dismiss_current():
            d = state.get("dialog")
            if d is not None:
                try:
                    d.dismiss()
                except Exception:
                    pass
            state["dialog"] = None

        def schedule_show():
            if state["showing"]:
                return
            state["showing"] = True
            activity.runOnUiThread(ShowRunner())

        def navigate_to(new_path):
            state["path"] = new_path
            dismiss_current()
            schedule_show()

        class ItemClick(dynamic_proxy(click_listener)):
            def onClick(self, dialog, which):
                try:
                    idx = int(which)
                    path = state["path"]
                    dirs, files = list_dir(path)
                    has_parent = os.path.dirname(path) != path
                    offset = 1 if has_parent else 0
                    if has_parent and idx == 0:
                        navigate_to(os.path.dirname(path))
                        return
                    di = idx - offset
                    if 0 <= di < len(dirs):
                        navigate_to(os.path.join(path, dirs[di]))
                        return
                    fi = di - len(dirs)
                    if 0 <= fi < len(files):
                        full = os.path.join(path, files[fi])
                        dismiss_current()
                        owner._start_send_server_for_file(full)
                except Exception as e:
                    try:
                        toast_class.makeText(activity, "错误: " + str(e),
                                             toast_class.LENGTH_LONG).show()
                    except Exception:
                        pass

        class ShowRunner(dynamic_proxy(runnable_class)):
            def run(self):
                try:
                    path = state["path"]
                    dirs, files = list_dir(path)
                    labels = []
                    if os.path.dirname(path) != path:
                        labels.append("⬆  返回上级")
                    if not dirs and not files:
                        labels.append("（空目录 / 无权限）")
                    else:
                        for d in dirs:
                            labels.append("📁  " + d)
                        for f in files:
                            try:
                                sz = os.path.getsize(os.path.join(path, f))
                                labels.append("📄  {} ({})".format(f, owner._format_size(sz)))
                            except Exception:
                                labels.append("📄  " + f)
                    arr = jarray(JString)(labels)
                    b = builder_class(activity)
                    b.setTitle("选文件发送\n" + path)
                    b.setItems(arr, ItemClick())
                    b.setNegativeButton("取消", None)
                    d = b.show()
                    state["dialog"] = d
                    owner._dialog_refs.append(d)
                    owner._dialog_refs = owner._dialog_refs[-8:]
                except Exception as e:
                    try:
                        toast_class.makeText(activity, "打开失败: " + str(e),
                                             toast_class.LENGTH_LONG).show()
                    except Exception:
                        pass
                finally:
                    state["showing"] = False

        schedule_show()

    def _show_open_py_dialog(self):
        try:
            from java import dynamic_proxy, jclass, jarray
            from java.lang import String as JString
            from java.lang import Runnable
        except Exception as exc:
            return False, "缺少 Java 支持: {}".format(exc)
        try:
            activity = self._current_android_activity(jclass)
        except Exception as exc:
            return False, "获取 Activity 失败: {}".format(exc)

        owner = self
        toast_class = jclass("android.widget.Toast")
        click_listener = jclass("android.content.DialogInterface$OnClickListener")
        runnable_class = jclass("java.lang.Runnable")
        try:
            builder_class = jclass("com.google.android.material.dialog.MaterialAlertDialogBuilder")
        except Exception:
            builder_class = jclass("android.app.AlertDialog$Builder")

        def can_list(p):
            try:
                return bool(p) and os.path.isdir(p) and os.listdir(p) is not None
            except Exception:
                return False

        anchor = os.path.realpath(STORAGE_ROOT)
        if not can_list(anchor):
            for candidate_root in ("/storage/emulated/0", "/sdcard"):
                if can_list(candidate_root):
                    anchor = candidate_root
                    break

        try:
            start_dir = os.path.abspath(os.path.expanduser(self.scan_dir or ""))
        except Exception:
            start_dir = ""
        if not can_list(start_dir):
            start_dir = anchor

        state = {"path": start_dir, "showing": False, "dialog": None, "items": []}

        def list_entries(path):
            try:
                names = sorted(os.listdir(path), key=lambda v: v.lower())
            except Exception:
                names = []
            dirs, py_files = [], []
            for name in names:
                if name.startswith(".") or name == "__pycache__":
                    continue
                full = os.path.join(path, name)
                try:
                    if os.path.isdir(full):
                        dirs.append({"label": "📁  " + name, "path": full, "is_dir": True})
                    elif os.path.isfile(full) and name.lower().endswith(".py"):
                        py_files.append({
                            "label": "🐍  {} ({})".format(
                                name, owner._format_size(os.path.getsize(full))),
                            "path": full,
                            "is_dir": False,
                        })
                except Exception:
                    continue
            return dirs + py_files

        def dismiss_current():
            d = state.get("dialog")
            if d is not None:
                try:
                    d.dismiss()
                except Exception:
                    pass
            state["dialog"] = None

        def schedule_show():
            if state["showing"]:
                return
            state["showing"] = True
            activity.runOnUiThread(ShowRunner())

        def navigate_to(new_path):
            state["path"] = new_path
            dismiss_current()
            schedule_show()

        def do_push(path):
            class PushToastRunner(dynamic_proxy(runnable_class)):
                def __init__(self, text):
                    super().__init__()
                    self.text = text

                def run(self):
                    try:
                        toast_class.makeText(activity, self.text, toast_class.LENGTH_LONG).show()
                    except Exception:
                        pass

            def toast(text):
                try:
                    activity.runOnUiThread(PushToastRunner(str(text)))
                except Exception:
                    pass

            toast("正在推送 {} …".format(os.path.basename(path)))

            def worker():
                try:
                    ok, msg = owner._push_py_file(path)
                except Exception as exc:
                    ok, msg = False, "推送异常: {}".format(exc)
                toast(("✅ " if ok else "❌ ") + msg)

            threading.Thread(target=worker, daemon=True).start()

        class ItemClick(dynamic_proxy(click_listener)):
            def onClick(self, dialog, which):
                try:
                    idx = int(which)
                    has_parent = os.path.dirname(state["path"]) != state["path"]
                    offset = 1 if has_parent else 0
                    if has_parent and idx == 0:
                        navigate_to(os.path.dirname(state["path"]))
                        return
                    ti = idx - offset
                    items = state.get("items") or []
                    if 0 <= ti < len(items):
                        item = items[ti]
                        if item["is_dir"]:
                            navigate_to(item["path"])
                        else:
                            dismiss_current()
                            do_push(item["path"])
                except Exception as exc:
                    try:
                        toast_class.makeText(activity, "错误: " + str(exc),
                                             toast_class.LENGTH_LONG).show()
                    except Exception:
                        pass

        class ShowRunner(dynamic_proxy(runnable_class)):
            def run(self):
                try:
                    path = state["path"]
                    items = list_entries(path)
                    state["items"] = items
                    labels = []
                    if os.path.dirname(path) != path:
                        labels.append("⬆  返回上级")
                    for item in items:
                        labels.append(item["label"])
                    if not items:
                        labels.append("（没有子目录和 .py 文件）")
                    b = builder_class(activity)
                    b.setTitle("选择 PY（点击即打开）\n" + path)
                    b.setItems(jarray(JString)(labels), ItemClick())
                    b.setNegativeButton("取消", None)
                    d = b.show()
                    state["dialog"] = d
                    owner._dialog_refs.append(d)
                    owner._dialog_refs = owner._dialog_refs[-8:]
                except Exception as exc:
                    try:
                        toast_class.makeText(activity, "打开失败: " + str(exc),
                                             toast_class.LENGTH_LONG).show()
                    except Exception:
                        pass
                finally:
                    state["showing"] = False

        schedule_show()
        return True, ""

    def _show_send_url_dialog(self, url):
        try:
            from java import dynamic_proxy, jclass
            from java.lang import Runnable
        except Exception:
            return
        try:
            activity = self._current_android_activity(jclass)
        except Exception:
            return

        owner = self
        ADDR = url.replace("http://", "")
        NAME = self._send_file_name
        TOAST = jclass("android.widget.Toast")

        def content_builder(dp, colors, rbg):
            from java import jclass as jc
            LinearLayout = jc("android.widget.LinearLayout")
            TextView = jc("android.widget.TextView")
            Typeface = jc("android.graphics.Typeface")

            box = LinearLayout(activity)
            box.setOrientation(LinearLayout.VERTICAL)
            box.setBackground(rbg(colors["bg_soft"], 12))
            box.setPadding(dp(16), dp(14), dp(16), dp(14))

            row1 = LinearLayout(activity)
            row1.setOrientation(LinearLayout.HORIZONTAL)
            row1.setPadding(0, dp(2), 0, dp(2))
            l1 = TextView(activity); l1.setText("文件"); l1.setTextSize(13)
            l1.setTextColor(colors["text_sub"])
            l1.setLayoutParams(LinearLayout.LayoutParams(0, -2, 1.0))
            row1.addView(l1)
            v1 = TextView(activity); v1.setText(NAME); v1.setTextSize(13)
            v1.setTextColor(colors["text_main"])
            try:
                v1.setTypeface(None, Typeface.BOLD)
            except Exception:
                pass
            row1.addView(v1)
            box.addView(row1)

            row2 = LinearLayout(activity)
            row2.setOrientation(LinearLayout.HORIZONTAL)
            row2.setPadding(0, dp(2), 0, dp(2))
            l2 = TextView(activity); l2.setText("地址"); l2.setTextSize(13)
            l2.setTextColor(colors["text_sub"])
            l2.setLayoutParams(LinearLayout.LayoutParams(0, -2, 1.0))
            row2.addView(l2)
            v2 = TextView(activity); v2.setText(ADDR); v2.setTextSize(13)
            v2.setTextColor(colors["primary"])
            try:
                v2.setTypeface(None, Typeface.BOLD)
            except Exception:
                pass
            row2.addView(v2)
            box.addView(row2)

            tip = TextView(activity)
            try:
                ip_part, port_part = ADDR.split(":")
                last_ip = ip_part.split(".")[-1]
                if port_part == str(SHARE_PORT_START):
                    short_tip = last_ip
                else:
                    short_tip = "{}:{}".format(last_ip, port_part)
                tip.setText("💡 接收端直接输入：{}".format(short_tip))
            except Exception:
                tip.setText("💡 接收端直接输入下方地址")
            tip.setTextSize(12)
            tip.setTextColor(colors["text_sub"])
            tip.setPadding(0, dp(12), 0, 0)
            try:
                tip.setLineSpacing(dp(3), 1.0)
            except Exception:
                pass
            box.addView(tip)

            return box

        def stop_click(dlg):
            owner._stop_send_server()
            try:
                TOAST.makeText(activity, "已停止分享", TOAST.LENGTH_SHORT).show()
            except Exception:
                pass
            try:
                dlg.dismiss()
            except Exception:
                pass

        def close_click(dlg):
            try:
                dlg.dismiss()
            except Exception:
                pass

        buttons = [
            {"text": "停止分享", "primary": False, "on_click": stop_click},
            {"text": "关闭", "primary": False, "on_click": close_click},
        ]

        self._build_pretty_dialog(activity, "📤 文件已就绪",
                                  "局域网内其他设备可接收", content_builder, buttons)

    def _show_recv_file_dialog(self):
        try:
            from java import dynamic_proxy, jclass
            from java.lang import Runnable
        except Exception as e:
            return
        try:
            activity = self._current_android_activity(jclass)
        except Exception as e:
            return

        owner = self
        history = self._list_received_files()
        MAX_INLINE = 5
        my_ip = self._get_local_ip()
        prefix = self._get_ip_prefix()
        last_addr = getattr(self, "_last_recv_addr", "")

        state = {
            "check_box": None,
            "edit": None,
            "prog_bar": None,
            "prog_tv": None,
        }

        def render_top_input(dp, colors, rbg, wrapper):
            from java import jclass as jc
            LinearLayout = jc("android.widget.LinearLayout")
            TextView = jc("android.widget.TextView")
            EditText = jc("android.widget.EditText")
            InputType = jc("android.text.InputType")
            Typeface = jc("android.graphics.Typeface")
            Gravity = jc("android.view.Gravity")
            
            tip = TextView(activity)
            if prefix:
                tip.setText("未发现本机分享。\n请输入发送 地址 最后一段（如 100）：")
            else:
                tip.setText("未发现本机分享。请输入对方完整地址：")
            tip.setTextSize(12)
            tip.setTextColor(colors["text_sub"])
            tip.setPadding(0, 0, 0, dp(8))
            try: tip.setLineSpacing(dp(3), 1.0)
            except: pass
            wrapper.addView(tip)

            input_row = LinearLayout(activity)
            input_row.setOrientation(LinearLayout.HORIZONTAL)
            input_row.setGravity(Gravity.CENTER_VERTICAL)
            input_row.setBackground(rbg(colors["bg_soft"], 10))
            input_row.setPadding(dp(14), dp(10), dp(14), dp(10))

            if prefix:
                pre_tv = TextView(activity)
                pre_tv.setText(prefix)
                pre_tv.setTextSize(16)
                pre_tv.setTextColor(colors["text_main"])
                try: pre_tv.setTypeface(None, Typeface.BOLD)
                except: pass
                input_row.addView(pre_tv)

            edit = EditText(activity)
            if prefix:
                edit.setHint("100")
            else:
                edit.setHint("192.168.1.100:8099")
            edit.setTextSize(16)
            edit.setSingleLine(True)
            edit.setInputType(InputType.TYPE_CLASS_TEXT)
            edit.setBackground(None)
            edit.setPadding(dp(4), 0, 0, 0)
            try:
                edit.setTextColor(colors["primary"])
                edit.setHintTextColor(colors["text_sub"])
                edit.setTypeface(None, Typeface.BOLD)
            except: pass
            edit.setLayoutParams(LinearLayout.LayoutParams(0, -2, 1.0))
            input_row.addView(edit)
            state["edit"] = edit
            
            if last_addr:
                try:
                    last_ip = last_addr.split(":")[0].split(".")[-1]
                    edit.setText(last_ip)
                except Exception:
                    pass
            
            wrapper.addView(input_row)
            
            btn_row = LinearLayout(activity)
            btn_row.setOrientation(LinearLayout.HORIZONTAL)
            btn_row.setPadding(0, dp(10), 0, 0)
            
            dl_btn = TextView(activity)
            dl_btn.setText("下载")
            dl_btn.setTextSize(14)
            dl_btn.setTextColor(colors["white"])
            dl_btn.setGravity(Gravity.CENTER)
            dl_btn.setBackground(rbg(colors["primary"], 20))
            dl_btn.setPadding(0, dp(10), 0, dp(10))
            lp = LinearLayout.LayoutParams(-1, -2)
            btn_row.addView(dl_btn, lp)
            
            def manual_dl(v):
                raw = ""
                if state["edit"] is not None:
                    try: raw = str(state["edit"].getText()).strip()
                    except Exception: pass
                if not raw:
                    try:
                        from java import jclass as jc
                        T = jc("android.widget.Toast")
                        T.makeText(activity, "请输入地址", T.LENGTH_SHORT).show()
                    except Exception: pass
                    return
                full_url = owner._normalize_addr(raw)
                owner._do_download_inline(activity, full_url, state, dp, colors)
                
            from java import dynamic_proxy
            OnClickListener = jc("android.view.View$OnClickListener")
            class DLClick(dynamic_proxy(OnClickListener)):
                def onClick(self, v):
                    manual_dl(v)
            dl_btn.setOnClickListener(DLClick())
            
            wrapper.addView(btn_row)

        def render_top_found(dp, colors, rbg, wrapper, found):
            from java import jclass as jc
            LinearLayout = jc("android.widget.LinearLayout")
            TextView = jc("android.widget.TextView")
            Typeface = jc("android.graphics.Typeface")
            OnClickListener = jc("android.view.View$OnClickListener")
            Gravity = jc("android.view.Gravity")

            box = LinearLayout(activity)
            box.setOrientation(LinearLayout.HORIZONTAL)
            box.setGravity(Gravity.CENTER_VERTICAL)
            box.setBackground(rbg(colors["bg_soft"], 12))
            box.setPadding(dp(16), dp(14), dp(16), dp(14))

            info_box = LinearLayout(activity)
            info_box.setOrientation(LinearLayout.VERTICAL)
            info_box.setLayoutParams(LinearLayout.LayoutParams(0, -2, 1.0))

            t1 = TextView(activity)
            t1.setText(found["name"])
            t1.setTextSize(14)
            t1.setTextColor(colors["text_main"])
            try: t1.setTypeface(None, Typeface.BOLD)
            except: pass
            info_box.addView(t1)

            t2 = TextView(activity)
            t2.setText("大小: " + self._format_size(found["size"]))
            t2.setTextSize(12)
            t2.setTextColor(colors["text_sub"])
            t2.setPadding(0, dp(4), 0, 0)
            info_box.addView(t2)

            box.addView(info_box)

            btn = TextView(activity)
            btn.setText("接收")
            btn.setTextSize(14)
            btn.setTextColor(colors["white"])
            btn.setGravity(Gravity.CENTER)
            btn.setBackground(rbg(colors["primary"], 20))
            btn.setPadding(dp(16), dp(8), dp(16), dp(8))
            btn.setClickable(True)

            from java import dynamic_proxy
            def download_found(v=None):
                owner._do_download_inline(activity, found["addr"], state, dp, colors)

            class FClick(dynamic_proxy(OnClickListener)):
                def onClick(self, v):
                    download_found()
            btn.setOnClickListener(FClick())
            
            box.addView(btn)

            wrapper.addView(box)

        def render_top_checking(dp, colors, rbg, wrapper):
            from java import jclass as jc
            LinearLayout = jc("android.widget.LinearLayout")
            TextView = jc("android.widget.TextView")
            
            box = LinearLayout(activity)
            box.setOrientation(LinearLayout.VERTICAL)
            box.setBackground(rbg(colors["bg_soft"], 12))
            box.setPadding(dp(16), dp(14), dp(16), dp(14))

            t1 = TextView(activity)
            t1.setText("🔄 正在搜索本机分享的文件...")
            t1.setTextSize(13)
            t1.setTextColor(colors["text_sub"])
            t1.setGravity(0x11)
            t1.setPadding(0, dp(10), 0, dp(10))
            box.addView(t1)
            wrapper.addView(box)

        def content_builder(dp, colors, rbg):
            from java import jclass as jc
            LinearLayout = jc("android.widget.LinearLayout")
            TextView = jc("android.widget.TextView")
            ProgressBar = jc("android.widget.ProgressBar")
            Typeface = jc("android.graphics.Typeface")
            OnClickListener = jc("android.view.View$OnClickListener")
            Gravity = jc("android.view.Gravity")

            wrapper = LinearLayout(activity)
            wrapper.setOrientation(LinearLayout.VERTICAL)

            check_box = LinearLayout(activity)
            check_box.setOrientation(LinearLayout.VERTICAL)
            state["check_box"] = check_box
            render_top_checking(dp, colors, rbg, check_box)
            wrapper.addView(check_box)

            prog_tv = TextView(activity)
            prog_tv.setTextSize(12)
            prog_tv.setTextColor(colors["primary"])
            prog_tv.setPadding(0, dp(12), 0, dp(4))
            prog_tv.setVisibility(8)
            state["prog_tv"] = prog_tv
            
            try:
                prog_bar = ProgressBar(activity, None, jc("android.R$attr").progressBarStyleHorizontal)
                prog_bar.setMax(100)
                prog_bar.setProgress(0)
                prog_bar.setVisibility(8)
                state["prog_bar"] = prog_bar
            except Exception:
                prog_bar = None
            
            wrapper.addView(prog_tv)
            if prog_bar:
                wrapper.addView(prog_bar, LinearLayout.LayoutParams(-1, dp(4)))

            if history:
                sep = TextView(activity)
                sep.setText("📂 历史接收的文件")
                sep.setTextSize(12)
                sep.setTextColor(colors["text_sub"])
                sep.setPadding(0, dp(16), 0, dp(8))
                wrapper.addView(sep)

                for f in history[:MAX_INLINE]:
                    item = LinearLayout(activity)
                    item.setOrientation(LinearLayout.HORIZONTAL)
                    item.setGravity(Gravity.CENTER_VERTICAL)
                    item.setBackground(rbg(colors["bg_soft"], 10))
                    item.setPadding(dp(12), dp(10), dp(12), dp(10))
                    lp = LinearLayout.LayoutParams(-1, -2)
                    lp.setMargins(0, 0, 0, dp(6))
                    item.setLayoutParams(lp)
                    item.setClickable(True)

                    ico = TextView(activity)
                    ico.setText("📄")
                    ico.setTextSize(16)
                    ico.setPadding(0, 0, dp(10), 0)
                    item.addView(ico)

                    tb = LinearLayout(activity)
                    tb.setOrientation(LinearLayout.VERTICAL)
                    tb.setLayoutParams(LinearLayout.LayoutParams(0, -2, 1.0))

                    t1 = TextView(activity)
                    t1.setText(f["name"])
                    t1.setTextSize(13)
                    t1.setTextColor(colors["text_main"])
                    tb.addView(t1)

                    t2 = TextView(activity)
                    t2.setText(owner._format_size(f["size"]))
                    t2.setTextSize(11)
                    t2.setTextColor(colors["text_sub"])
                    tb.addView(t2)

                    item.addView(tb)

                    def make_cb(it):
                        def cb():
                            owner._open_received_file(activity, it)
                        return cb

                    class IC(dynamic_proxy(OnClickListener)):
                        def __init__(self, cb):
                            super().__init__()
                            self.cb = cb
                        def onClick(self, v):
                            try: self.cb()
                            except: pass
                    
                    item.setOnClickListener(IC(make_cb(f)))
                    wrapper.addView(item)

            return wrapper

        def close_click(dlg):
            try: dlg.dismiss()
            except: pass

        buttons = [{"text": "关闭", "primary": False, "on_click": close_click}]

        title = "📥 接收文件"
        subtitle = "您的 IP: {}".format(my_ip) if my_ip else ""
        
        self._build_pretty_dialog(activity, title, subtitle, content_builder, buttons)

        def check_worker():
            time.sleep(0.1)
            local_ip = owner._get_local_ip()
            ips = ["127.0.0.1"]
            if local_ip and local_ip not in ips:
                ips.append(local_ip)

            found = None
            for ip in ips:
                try:
                    url = "http://{}:{}/info".format(ip, SHARE_PORT_START)
                    req = urllib.request.Request(url, headers={"User-Agent": UA})
                    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
                    with opener.open(req, timeout=0.8) as r:
                        info = json.loads(r.read().decode("utf-8", errors="ignore"))
                    if info.get("py_helper_file"):
                        found = {
                            "addr": "{}:{}".format(ip, SHARE_PORT_START),
                            "name": info.get("name", "file"),
                            "size": info.get("size", 0)
                        }
                        break
                except Exception:
                    pass

            def update_ui():
                box = state["check_box"]
                if box is None:
                    return
                box.removeAllViews()
                
                from java import jclass as jc
                try:
                    Color = jc("android.graphics.Color")
                    GD = jc("android.graphics.drawable.GradientDrawable")
                    dm = activity.getResources().getDisplayMetrics()
                    density = dm.density
                    
                    def dp(v):
                        return int(round(density * v))
                        
                    colors = {
                        "primary": Color.parseColor("#4A90E2"),
                        "bg_soft": Color.parseColor("#F0F4FA"),
                        "text_main": Color.parseColor("#1F2937"),
                        "text_sub": Color.parseColor("#6B7280"),
                        "white": Color.parseColor("#FFFFFF"),
                    }
                    
                    def rbg(color, radius_dp):
                        g = GD()
                        g.setShape(GD.RECTANGLE)
                        g.setColor(color)
                        g.setCornerRadius(float(dp(radius_dp)))
                        return g
                        
                    if found:
                        render_top_found(dp, colors, rbg, box, found)
                    else:
                        render_top_input(dp, colors, rbg, box)
                except Exception as e:
                    pass

            class UpdateUI(dynamic_proxy(Runnable)):
                def run(self):
                    update_ui()

            try:
                    activity.runOnUiThread(UpdateUI())
            except Exception:
                pass

        threading.Thread(target=check_worker, daemon=True).start()

    def _do_download_inline(self, activity, raw_url, state, dp, colors):
        from java import dynamic_proxy
        from java.lang import Runnable
        
        url = self._normalize_addr(raw_url)
        if not url:
            return

        prog_tv = state.get("prog_tv")
        prog_bar = state.get("prog_bar")

        if state.get("is_downloading", False):
            return
        state["is_downloading"] = True

        def set_prog(text, percent=None):
            from java import dynamic_proxy
            from java.lang import Runnable
            def ui():
                if prog_tv:
                    prog_tv.setVisibility(0)
                    prog_tv.setText(text)
                if prog_bar and percent is not None:
                    prog_bar.setVisibility(0)
                    prog_bar.setProgress(int(percent))
            class UIR(dynamic_proxy(Runnable)):
                def run(self):
                    ui()
            activity.runOnUiThread(UIR())

        set_prog("正在连接服务器...", 0)

        def work():
            opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
            try:
                req = urllib.request.Request(url + "/info", headers={"User-Agent": UA})
                with opener.open(req, timeout=8) as r:
                    info = json.loads(r.read().decode("utf-8", errors="ignore"))
                if not info.get("py_helper_file"):
                    set_prog("✗ 目标不是 PY助手 分享端")
                    state["is_downloading"] = False
                    return
                name = self._sanitize_filename(info.get("name", "file"))
                total_size = info.get("size", 0)
            except Exception as e:
                set_prog("✗ 连接失败: {}".format(e))
                state["is_downloading"] = False
                return

            os.makedirs(RECV_FOLDER, exist_ok=True)
            save_path = os.path.join(RECV_FOLDER, name)
            if os.path.exists(save_path):
                base, ext = os.path.splitext(name)
                ts = time.strftime("%Y%m%d_%H%M%S")
                save_path = os.path.join(RECV_FOLDER, "{}_{}{}".format(base, ts, ext))

            total = 0
            try:
                req = urllib.request.Request(url + "/download", headers={"User-Agent": UA})
                with opener.open(req, timeout=120) as r:
                    with open(save_path, "wb") as fp:
                        last_update = time.time()
                        while True:
                            chunk = r.read(FILE_CHUNK)
                            if not chunk:
                                break
                            fp.write(chunk)
                            total += len(chunk)
                            
                            now = time.time()
                            if now - last_update > 0.2:
                                last_update = now
                                percent = (total / total_size * 100) if total_size > 0 else 0
                                size_str = self._format_size(total)
                                tot_str = self._format_size(total_size) if total_size > 0 else "?"
                                set_prog("下载中: {} / {}".format(size_str, tot_str), percent)
                                
            except Exception as e:
                set_prog("✗ 下载失败: {}".format(e))
                try:
                    if os.path.exists(save_path):
                        os.remove(save_path)
                except Exception:
                    pass
                state["is_downloading"] = False
                return

            if total < 1:
                set_prog("✗ 接收的文件为空")
                try: os.remove(save_path)
                except: pass
                state["is_downloading"] = False
                return

            self._last_recv_addr = url.replace("http://", "")
            self._save_settings()

            set_prog("✓ 下载完成，已保存到: Download/PY助手", 100)
            state["is_downloading"] = False

        threading.Thread(target=work, daemon=True).start()

    def _ftp_disconnect(self):
        with self._ftp_op_lock:
            if self._ftp_conn is not None:
                try:
                    self._ftp_conn.quit()
                except Exception:
                    pass
                try:
                    self._ftp_conn.close()
                except Exception:
                    pass
                self._ftp_conn = None

    def _ftp_connect(self, host, port, user, password):
        self._ftp_disconnect()
        try:
            port_int = int(port) if str(port).strip() else 21
        except Exception:
            port_int = 21
        conn = ftplib.FTP()
        conn.encoding = "utf-8"
        conn.connect(host, port_int, timeout=12)
        try:
            conn.login(user or "anonymous", password or "")
        except ftplib.error_perm as exc:
            try: conn.close()
            except Exception: pass
            raise RuntimeError("登录被拒: {}".format(exc))
        try: conn.set_pasv(True)
        except Exception: pass
        with self._ftp_op_lock:
            self._ftp_conn = conn
            self._ftp_host = host
            self._ftp_port = port_int
            self._ftp_user = user or "anonymous"
            self._ftp_password = password or ""
            self._ftp_last_host = host
            self._ftp_last_port = str(port_int)
            self._ftp_last_user = self._ftp_user
        self._save_settings()

    def _ftp_list(self, path):
        with self._ftp_op_lock:
            conn = self._ftp_conn
            if conn is None:
                raise RuntimeError("未连接 FTP")
            target = path or "/"
            entries = []
            try:
                for name, facts in conn.mlsd(target):
                    if name in (".", ".."): continue
                    try: size = int(facts.get("size", 0) or 0)
                    except Exception: size = 0
                    entries.append({"name": name, "is_dir": facts.get("type") == "dir", "size": size})
                return entries
            except Exception:
                pass
            
            lines = []
            try:
                conn.retrlines("LIST " + target, lines.append)
            except Exception as e:
                raise RuntimeError("获取列表失败: " + str(e))
                
            for line in lines:
                m = re.match(r"^([\-dl])[rwxstST\-]{9}.*?\s+(\d+)\s+\w+\s+\w+\s+\d+\s+.+?\s+(.+)$", line)
                if m:
                    entries.append({"name": m.group(3), "is_dir": m.group(1) == "d", "size": int(m.group(2)) if m.group(2).isdigit() else 0})
                    continue
                m = re.match(r"^\d{2}-\d{2}-\d{2,4}\s+\d{2}:\d{2}(?:AM|PM)?\s+(<DIR>|\d+)\s+(.+)$", line, re.IGNORECASE)
                if m:
                    raw = m.group(1)
                    entries.append({"name": m.group(2), "is_dir": raw.upper() == "<DIR>", "size": 0 if raw.upper() == "<DIR>" else (int(raw) if raw.isdigit() else 0)})
            return entries

    def _ftp_download(self, remote_path):
        with self._ftp_op_lock:
            conn = self._ftp_conn
            if conn is None: raise RuntimeError("未连接 FTP")
            filename = os.path.basename(remote_path) or "download"
            os.makedirs(RECV_FOLDER, exist_ok=True)
            local_path = os.path.join(RECV_FOLDER, self._sanitize_filename(filename))
            if os.path.exists(local_path):
                base, ext = os.path.splitext(local_path)
                ts = time.strftime("%Y%m%d_%H%M%S")
                local_path = "{}_{}{}".format(base, ts, ext)
            with open(local_path, "wb") as fp:
                conn.retrbinary("RETR " + remote_path, fp.write, blocksize=FILE_CHUNK)
            return local_path

    def _ftp_upload(self, local_path, remote_dir):
        with self._ftp_op_lock:
            conn = self._ftp_conn
            if conn is None: raise RuntimeError("未连接 FTP")
            filename = os.path.basename(local_path)
            base = (remote_dir or "/").rstrip("/")
            remote_path = (base + "/" + filename) if base else ("/" + filename)
            with open(local_path, "rb") as fp:
                conn.storbinary("STOR " + remote_path, fp, blocksize=FILE_CHUNK)
            return remote_path

    def _ftp_delete(self, remote_path, is_dir=False):
        with self._ftp_op_lock:
            conn = self._ftp_conn
            if conn is None: raise RuntimeError("未连接 FTP")
            if is_dir: conn.rmd(remote_path)
            else: conn.delete(remote_path)

    def _ftp_rename(self, old_path, new_path):
        with self._ftp_op_lock:
            conn = self._ftp_conn
            if conn is None: raise RuntimeError("未连接 FTP")
            conn.rename(old_path, new_path)
            return new_path

    def _ftp_mkdir(self, remote_path):
        with self._ftp_op_lock:
            conn = self._ftp_conn
            if conn is None: raise RuntimeError("未连接 FTP")
            conn.mkd(remote_path)
            return remote_path

    def _ftp_read_text(self, remote_path, max_bytes=2 * 1024 * 1024):
        with self._ftp_op_lock:
            conn = self._ftp_conn
            if conn is None: raise RuntimeError("未连接 FTP")
            buf = bytearray()
            def _collect(chunk):
                buf.extend(chunk)
                if len(buf) > max_bytes:
                    raise RuntimeError("文件超过 {}，无法在线编辑".format(self._format_size(max_bytes)))
            conn.retrbinary("RETR " + remote_path, _collect, blocksize=FILE_CHUNK)
        for enc in ("utf-8", "utf-8-sig", "gbk", "latin-1"):
            try: return bytes(buf).decode(enc), enc
            except UnicodeDecodeError: continue
        raise RuntimeError("二进制文件，无法在线编辑")

    def _ftp_write_text(self, remote_path, content):
        with self._ftp_op_lock:
            conn = self._ftp_conn
            if conn is None: raise RuntimeError("未连接 FTP")
            import io
            bio = io.BytesIO(content.encode("utf-8"))
            conn.storbinary("STOR " + remote_path, bio, blocksize=FILE_CHUNK)

    def _ftp_is_text_ext(self, path):
        ext = os.path.splitext(str(path))[1].lower()
        binary = {
            ".jpg", ".jpeg", ".png", ".gif", ".webp", ".bmp", ".ico",
            ".mp4", ".mkv", ".avi", ".mov", ".flv", ".ts", ".rmvb",
            ".mp3", ".wav", ".flac", ".m4a", ".ogg", ".aac",
            ".zip", ".rar", ".7z", ".gz", ".tar", ".bz2",
            ".apk", ".apks", ".exe", ".dll", ".so", ".bin", ".iso",
            ".pdf", ".doc", ".docx", ".xls", ".xlsx", ".ppt", ".pptx",
            ".pyc", ".class", ".jar",
        }
        if not ext: return True
        return ext not in binary

    def _show_ftp_manager(self):
        try:
            from java import jclass
            activity = self._current_android_activity(jclass)
        except Exception:
            return
        try:
            if self._ftp_conn is not None:
                self._show_ftp_browser("/")
            else:
                self._show_ftp_login_dialog()
        except Exception as exc:
            self._show_toast("FTP 打开失败: {}".format(exc))

    def _show_ftp_login_dialog(self):
        try:
            from java import dynamic_proxy, jclass
            from java.lang import Runnable
        except Exception:
            return
        try:
            activity = self._current_android_activity(jclass)
        except Exception:
            return

        owner = self
        try:
            builder_class = jclass("com.google.android.material.dialog.MaterialAlertDialogBuilder")
        except Exception:
            builder_class = jclass("android.app.AlertDialog$Builder")

        state = {}
        progress = {"dialog": None}

        def post_ui(fn):
            try:
                class _UR(dynamic_proxy(Runnable)):
                    def run(self):
                        try: fn()
                        except Exception: pass
                activity.runOnUiThread(_UR())
            except Exception: pass

        def show_alert(title, message):
            def do_show():
                try:
                    b = builder_class(activity)
                    b.setTitle(title); b.setMessage(message); b.setPositiveButton("确定", None); b.show()
                except Exception: pass
            post_ui(do_show)

        def show_progress(text):
            try:
                b = builder_class(activity)
                b.setTitle("FTP"); b.setMessage(text); b.setCancelable(False)
                progress["dialog"] = b.show()
            except Exception: pass

        def close_progress():
            def do_close():
                d = progress.get("dialog")
                if d is not None:
                    try: d.dismiss()
                    except Exception: pass
                progress["dialog"] = None
            post_ui(do_close)

        def content_builder(dp, colors, rbg):
            from java import jclass as jc
            LinearLayout = jc("android.widget.LinearLayout")
            TextView = jc("android.widget.TextView")
            EditText = jc("android.widget.EditText")
            InputType = jc("android.text.InputType")

            wrapper = LinearLayout(activity)
            wrapper.setOrientation(LinearLayout.VERTICAL)

            def field(label, hint, default="", is_pwd=False):
                lbl = TextView(activity)
                lbl.setText(label); lbl.setTextSize(12); lbl.setTextColor(colors["text_sub"]); lbl.setPadding(0, dp(6), 0, dp(2))
                wrapper.addView(lbl)
                edit = EditText(activity)
                edit.setHint(hint); edit.setTextSize(14); edit.setSingleLine(True)
                edit.setBackground(rbg(colors["bg_soft"], 8)); edit.setPadding(dp(10), dp(8), dp(10), dp(8))
                if default: edit.setText(default)
                if is_pwd:
                    try: edit.setInputType(InputType.TYPE_CLASS_TEXT | InputType.TYPE_TEXT_VARIATION_PASSWORD)
                    except Exception: pass
                wrapper.addView(edit)
                return edit

            state["host"] = field("主机地址", "如 ftp.example.com 或 192.168.1.10", owner._ftp_last_host)
            state["port"] = field("端口", "21", owner._ftp_last_port or "21")
            state["user"] = field("用户名", "匿名登录留空", owner._ftp_last_user)
            state["pwd"] = field("密码", "匿名登录留空", "", True)

            tip = TextView(activity)
            tip.setText("💡 常用于虚拟主机、网站空间、NAS、监控录像机的远程文件管理")
            tip.setTextSize(11); tip.setTextColor(colors["text_sub"]); tip.setPadding(0, dp(12), 0, 0)
            wrapper.addView(tip)
            return wrapper

        def connect_click(dlg):
            try:
                host = str(state["host"].getText()).strip()
                port = str(state["port"].getText()).strip() or "21"
                user = str(state["user"].getText()).strip()
                pwd = str(state["pwd"].getText())
            except Exception as exc:
                show_alert("读取输入失败", str(exc)); return
            if not host:
                show_alert("提示", "请输入主机地址"); return

            try: dlg.dismiss()
            except Exception: pass

            show_progress("正在连接 {}:{}\n\n请稍候，最多等待 12 秒…".format(host, port))

            def worker():
                err_msg = None
                try: owner._ftp_connect(host, port, user, pwd)
                except Exception as exc: err_msg = "{}: {}".format(type(exc).__name__, str(exc) or "未知错误")

                def done():
                    close_progress()
                    if err_msg is not None:
                        show_alert("❌ 连接失败", "主机: {}\n端口: {}\n\n原因:\n{}".format(host, port, err_msg))
                    else:
                        try: owner._show_ftp_browser("/")
                        except Exception as exc2: show_alert("打开浏览失败", str(exc2))
                post_ui(done)
            threading.Thread(target=worker, daemon=True).start()

        def close_click(dlg):
            try: dlg.dismiss()
            except Exception: pass

        self._build_pretty_dialog(
            activity, "🌐 FTP 连接", "输入远程 FTP 服务器信息",
            content_builder,
            [
                {"text": "取消", "primary": False, "on_click": close_click},
                {"text": "连接", "primary": True, "on_click": connect_click},
            ],
        )

    def _show_ftp_browser(self, path):
        try:
            from java import dynamic_proxy, jclass, jarray
            from java.lang import String as JString, Runnable
        except Exception:
            return
        try:
            activity = self._current_android_activity(jclass)
        except Exception:
            return

        dm = activity.getResources().getDisplayMetrics()
        density = dm.density
        def dp(v): return int(round(density * v))

        try: builder_class = jclass("com.google.android.material.dialog.MaterialAlertDialogBuilder")
        except Exception: builder_class = jclass("android.app.AlertDialog$Builder")
        click_listener = jclass("android.content.DialogInterface$OnClickListener")
        toast_class = jclass("android.widget.Toast")
        owner = self

        state = {"path": path or "/", "entries": [], "loading": True, "dialog": None}

        def toast(msg):
            try: toast_class.makeText(activity, str(msg), toast_class.LENGTH_SHORT).show()
            except Exception: pass

        def join(base, name):
            if not base: base = "/"
            if base.endswith("/"): return base + name
            return base + "/" + name

        def parent(p):
            p = (p or "/").rstrip("/")
            if not p: return "/"
            idx = p.rfind("/")
            return "/" if idx <= 0 else p[:idx]

        def show_dialog():
            b = builder_class(activity)
            b.setTitle("🌐 FTP: " + state["path"])
            labels = []
            if state["loading"]:
                labels.append("⏳ 加载中...")
                arr = jarray(JString)(labels)
                b.setItems(arr, None)
            else:
                if state["path"] not in ("/", ""): labels.append("⬆  返回上级目录")
                for e in state["entries"]:
                    if e["is_dir"]: labels.append("📁  " + e["name"])
                    else: labels.append("📄  {} ({})".format(e["name"], owner._format_size(e.get("size", 0))))
                labels.append("📁  新建文件夹")
                labels.append("⬆️  上传文件到此目录")
                labels.append("🔌  断开连接")
                if not state["entries"]:
                    try: b.setMessage("（此目录为空）")
                    except Exception: pass
                arr = jarray(JString)(labels)
                b.setItems(arr, ItemClick())
            b.setNegativeButton("关闭", None)
            d = b.show()
            state["dialog"] = d
            owner._dialog_refs.append(d)
            owner._dialog_refs = owner._dialog_refs[-8:]

        def do_mkdir(current_path):
            from java import jclass as jc
            LinearLayout = jc("android.widget.LinearLayout")
            TextView = jc("android.widget.TextView")
            EditText = jc("android.widget.EditText")

            box = LinearLayout(activity)
            box.setOrientation(LinearLayout.VERTICAL)

            lbl = TextView(activity)
            lbl.setText("新文件夹名称"); lbl.setTextSize(12); lbl.setTextColor(0xFF6B7280); lbl.setPadding(0, 0, 0, 6)
            box.addView(lbl)

            edit = EditText(activity)
            edit.setHint("例如: new_folder"); edit.setTextSize(14); edit.setSingleLine(True)
            edit.setPadding(dp(10), dp(8), dp(10), dp(8)); edit.setBackgroundColor(0xFFF0F4FA)
            box.addView(edit)

            def submit(dlg):
                try: name = str(edit.getText()).strip()
                except Exception: return
                if not name:
                    try: dlg.dismiss()
                    except Exception: pass
                    return
                base = (current_path or "/").rstrip("/")
                full = (base + "/" + name) if base else "/" + name
                try: dlg.dismiss()
                except Exception: pass
                toast("正在创建...")

                def worker():
                    try:
                        owner._ftp_mkdir(full)
                        def ok():
                            toast("✓ 已创建: " + name)
                            try: state["dialog"].dismiss()
                            except Exception: pass
                            load()
                        class UR(dynamic_proxy(Runnable)):
                            def run(self): ok()
                        activity.runOnUiThread(UR())
                    except Exception as exc:
                        def err(): owner._show_alert(activity, "创建失败", str(exc))
                        class UR2(dynamic_proxy(Runnable)):
                            def run(self): err()
                        activity.runOnUiThread(UR2())
                threading.Thread(target=worker, daemon=True).start()

            def close_click(dlg):
                try: dlg.dismiss()
                except Exception: pass

            owner._build_pretty_dialog(
                activity, "📁 新建文件夹", current_path, lambda dp_, c_, r_: box,
                [
                    {"text": "取消", "primary": False, "on_click": close_click},
                    {"text": "创建", "primary": True, "on_click": submit},
                ],
            )

        def load():
            state["loading"] = True
            show_dialog()

            def worker():
                try:
                    entries = owner._ftp_list(state["path"])
                    entries.sort(key=lambda e: (not e["is_dir"], e["name"].lower()))
                    state["entries"] = entries
                except Exception as exc:
                    state["entries"] = []
                    def err(): owner._show_alert(activity, "读取目录失败", str(exc))
                    class UR2(dynamic_proxy(Runnable)):
                        def run(self): err()
                    activity.runOnUiThread(UR2())
                state["loading"] = False

                def refresh():
                    if state["dialog"] is not None:
                        try: state["dialog"].dismiss()
                        except Exception: pass
                    show_dialog()

                class UR(dynamic_proxy(Runnable)):
                    def run(self): refresh()
                activity.runOnUiThread(UR())
            threading.Thread(target=worker, daemon=True).start()

        class ItemClick(dynamic_proxy(click_listener)):
            def onClick(self, dialog, which):
                try:
                    idx = int(which)
                    p = state["path"]
                    entries = state["entries"]
                    has_parent = p not in ("/", "")
                    offset = 1 if has_parent else 0
                    n = len(entries)
                    if has_parent and idx == 0:
                        state["path"] = parent(p); dialog.dismiss(); load(); return
                    ei = idx - offset
                    if 0 <= ei < n:
                        entry = entries[ei]
                        full = join(p, entry["name"])
                        if entry["is_dir"]:
                            state["path"] = full; dialog.dismiss(); load()
                        else:
                            dialog.dismiss(); show_file_actions(full, entry)
                        return
                    if idx == n + offset:
                        dialog.dismiss(); do_mkdir(p); return
                    if idx == n + offset + 1:
                        dialog.dismiss(); owner._show_ftp_upload_picker(p); return
                    if idx == n + offset + 2:
                        dialog.dismiss(); owner._ftp_disconnect(); toast("已断开 FTP"); return
                except Exception as exc: owner._show_alert(activity, "错误", str(exc))

        def show_file_actions(remote_path, entry):
            is_dir = entry["is_dir"]
            try:
                LinearLayout = jclass("android.widget.LinearLayout")
                TextView = jclass("android.widget.TextView")
                Gravity = jclass("android.view.Gravity")
                OnClickListener = jclass("android.view.View$OnClickListener")
                Color = jclass("android.graphics.Color")
                TypedValue = jclass("android.util.TypedValue")

                b = builder_class(activity)
                b.setTitle(entry["name"] + ("" if is_dir else " (大小: " + owner._format_size(entry.get("size", 0)) + ")"))

                box = LinearLayout(activity)
                box.setOrientation(LinearLayout.VERTICAL)
                box.setPadding(dp(10), dp(10), dp(10), dp(10))

                def make_row(text, act_func):
                    row = TextView(activity)
                    row.setText(text); row.setTextSize(16); row.setTextColor(Color.parseColor("#1F2937"))
                    row.setPadding(dp(16), dp(16), dp(16), dp(16)); row.setClickable(True)
                    try:
                        tv = TypedValue()
                        activity.getTheme().resolveAttribute(jclass("android.R$attr").selectableItemBackground, tv, True)
                        row.setBackgroundResource(tv.resourceId)
                    except Exception: pass

                    class Click(dynamic_proxy(OnClickListener)):
                        def onClick(self, v):
                            dialog.dismiss(); act_func()
                    row.setOnClickListener(Click())
                    box.addView(row)

                b.setView(box)
                b.setNegativeButton("取消", None)
                dialog = b.show()

                if not is_dir:
                    make_row("✏️  编辑内容", lambda: do_edit(remote_path, entry))
                    make_row("⬇️  下载到本机", lambda: do_download(remote_path, entry))
                make_row("📝  重命名", lambda: do_rename(remote_path, entry))
                make_row("🗑  删除", lambda: do_delete(remote_path, entry["is_dir"]))

                owner._dialog_refs.append(dialog)
                owner._dialog_refs = owner._dialog_refs[-8:]
            except Exception as e: owner._show_alert(activity, "菜单构建失败", str(e))

        def do_download(remote_path, entry):
            toast("正在下载: " + entry["name"])
            def worker():
                try:
                    local = owner._ftp_download(remote_path)
                    def ok(): owner._show_alert(activity, "下载成功", "已保存到:\nDownload/PY助手/" + os.path.basename(local))
                    class UR(dynamic_proxy(Runnable)):
                        def run(self): ok()
                    activity.runOnUiThread(UR())
                except Exception as exc:
                    def err(): owner._show_alert(activity, "下载失败", str(exc))
                    class UR2(dynamic_proxy(Runnable)):
                        def run(self): err()
                    activity.runOnUiThread(UR2())
            threading.Thread(target=worker, daemon=True).start()

        def do_delete(remote_path, is_dir):
            def worker():
                try:
                    owner._ftp_delete(remote_path, is_dir)
                    def ok():
                        toast("✓ 已删除")
                        if state["dialog"] is not None:
                            try: state["dialog"].dismiss()
                            except Exception: pass
                        load()
                    class UR(dynamic_proxy(Runnable)):
                        def run(self): ok()
                    activity.runOnUiThread(UR())
                except Exception as exc:
                    def err(): owner._show_alert(activity, "删除失败", str(exc))
                    class UR2(dynamic_proxy(Runnable)):
                        def run(self): err()
                    activity.runOnUiThread(UR2())
            threading.Thread(target=worker, daemon=True).start()

        def do_edit(remote_path, entry):
            if not owner._ftp_is_text_ext(remote_path):
                owner._show_alert(activity, "无法编辑", "该文件类型不支持在线编辑，请先下载。")
                return
            
            progress = {"dialog": None}
            def show_prog(text):
                try:
                    b = builder_class(activity)
                    b.setTitle("FTP"); b.setMessage(text); b.setCancelable(False)
                    progress["dialog"] = b.show()
                except Exception: pass
            def close_prog():
                d = progress.get("dialog")
                if d is not None:
                    try: d.dismiss()
                    except Exception: pass
                progress["dialog"] = None

            def run_ui(fn):
                try:
                    class UR(dynamic_proxy(Runnable)):
                        def run(self):
                            try: fn()
                            except Exception as ex: owner._show_alert(activity, "UI错误", str(ex))
                    activity.runOnUiThread(UR())
                except: pass

            run_ui(lambda: show_prog("正在读取文件内容..."))

            def worker():
                try:
                    content, enc = owner._ftp_read_text(remote_path)
                    run_ui(close_prog)
                    run_ui(lambda: show_editor(remote_path, entry, content, enc))
                except Exception as exc:
                    run_ui(close_prog)
                    run_ui(lambda: owner._show_alert(activity, "读取文件失败", str(exc)))
            threading.Thread(target=worker, daemon=True).start()

        def show_editor(remote_path, entry, content, enc):
            from java import jclass as jc
            try:
                Dialog = jc("android.app.Dialog")
                LinearLayout = jc("android.widget.LinearLayout")
                TextView = jc("android.widget.TextView")
                EditText = jc("android.widget.EditText")
                Color = jc("android.graphics.Color")
                InputType = jc("android.text.InputType")
                Gravity = jc("android.view.Gravity")
                OnClickListener = jc("android.view.View$OnClickListener")

                dlg = Dialog(activity)
                dlg.requestWindowFeature(1)

                box = LinearLayout(activity)
                box.setOrientation(LinearLayout.VERTICAL); box.setBackgroundColor(Color.WHITE)
                box.setPadding(dp(20), dp(20), dp(20), dp(20))

                title = TextView(activity)
                title.setText("编辑: " + entry["name"] + " (" + enc + ")")
                title.setTextSize(16); title.setTextColor(Color.BLACK); box.addView(title)

                edit = EditText(activity)
                edit.setText(content); edit.setTextSize(14); edit.setTextColor(Color.BLACK)
                edit.setBackgroundColor(Color.parseColor("#F0F4FA")); edit.setPadding(dp(10), dp(10), dp(10), dp(10))
                edit.setGravity(Gravity.TOP | Gravity.START)
                edit.setInputType(InputType.TYPE_CLASS_TEXT | InputType.TYPE_TEXT_FLAG_MULTI_LINE)
                edit.setSingleLine(False); edit.setMinLines(15); edit.setMaxLines(25)
                try: edit.setTypeface(jc("android.graphics.Typeface").MONOSPACE)
                except: pass
                box.addView(edit, LinearLayout.LayoutParams(-1, -2))

                btn_row = LinearLayout(activity)
                btn_row.setOrientation(LinearLayout.HORIZONTAL); btn_row.setPadding(0, dp(16), 0, 0)

                def save_click(v):
                    new_text = str(edit.getText()); dlg.dismiss()
                    
                    prog = {"d": None}
                    def do_show():
                        try:
                            b = builder_class(activity)
                            b.setTitle("FTP"); b.setMessage("正在保存..."); b.setCancelable(False)
                            prog["d"] = b.show()
                        except: pass
                    def do_close():
                        d = prog.get("d")
                        if d:
                            try: d.dismiss()
                            except: pass
                    
                    class UIShow(dynamic_proxy(Runnable)):
                        def run(self): do_show()
                    activity.runOnUiThread(UIShow())

                    def sw():
                        try:
                            owner._ftp_write_text(remote_path, new_text)
                            class UIOk(dynamic_proxy(Runnable)):
                                def run(self):
                                    do_close()
                                    owner._show_alert(activity, "保存成功", "文件已覆盖: " + entry["name"])
                                    load()
                            activity.runOnUiThread(UIOk())
                        except Exception as exc:
                            class UIFail(dynamic_proxy(Runnable)):
                                def run(self):
                                    do_close()
                                    owner._show_alert(activity, "保存失败", "服务器拒绝写入:\n" + str(exc))
                            activity.runOnUiThread(UIFail())
                    threading.Thread(target=sw, daemon=True).start()

                def close_click(v): dlg.dismiss()

                class SaveClick(dynamic_proxy(OnClickListener)):
                    def onClick(self, v): save_click(v)
                class CloseClick(dynamic_proxy(OnClickListener)):
                    def onClick(self, v): close_click(v)

                btn_close = TextView(activity)
                btn_close.setText("取消"); btn_close.setTextSize(15); btn_close.setGravity(Gravity.CENTER)
                btn_close.setPadding(0, dp(10), 0, dp(10))
                btn_close.setOnClickListener(CloseClick())
                lp1 = LinearLayout.LayoutParams(0, -2, 1.0); lp1.setMargins(0, 0, dp(8), 0)
                btn_row.addView(btn_close, lp1)

                btn_save = TextView(activity)
                btn_save.setText("保存"); btn_save.setTextSize(15); btn_save.setTextColor(Color.parseColor("#4A90E2"))
                btn_save.setGravity(Gravity.CENTER); btn_save.setPadding(0, dp(10), 0, dp(10))
                btn_save.setOnClickListener(SaveClick())
                btn_row.addView(btn_save, LinearLayout.LayoutParams(0, -2, 1.0))
                box.addView(btn_row)

                dlg.setContentView(box)
                win = dlg.getWindow()
                win.setBackgroundDrawable(jc("android.graphics.drawable.ColorDrawable")(Color.WHITE))
                win.setLayout(int(activity.getResources().getDisplayMetrics().widthPixels * 0.95), -2)
                dlg.show()

                try:
                    edit.requestFocus()
                    imm = activity.getSystemService(jc("android.content.Context").INPUT_METHOD_SERVICE)
                    imm.showSoftInput(edit, 0)
                except: pass

                owner._dialog_refs.append(dlg)
                owner._dialog_refs = owner._dialog_refs[-8:]
            except Exception as e:
                owner._show_alert(activity, "编辑器崩溃", str(e))

        def do_rename(remote_path, entry):
            from java import jclass as jc
            LinearLayout = jc("android.widget.LinearLayout")
            TextView = jc("android.widget.TextView")
            EditText = jc("android.widget.EditText")

            box = LinearLayout(activity)
            box.setOrientation(LinearLayout.VERTICAL)

            lbl = TextView(activity)
            lbl.setText("新名称（可包含路径，如 sub/newname.txt）"); lbl.setTextSize(12); lbl.setTextColor(0xFF6B7280); lbl.setPadding(0, 0, 0, 6)
            box.addView(lbl)

            edit = EditText(activity)
            edit.setText(entry["name"]); edit.setTextSize(14); edit.setSingleLine(True)
            edit.setPadding(dp(10), dp(8), dp(10), dp(8)); edit.setBackgroundColor(0xFFF0F4FA)
            box.addView(edit)

            def submit(dlg):
                try: new_name = str(edit.getText()).strip()
                except Exception: return
                if not new_name or new_name == entry["name"]:
                    try: dlg.dismiss()
                    except Exception: pass
                    return
                parent_dir = remote_path[:remote_path.rfind("/")] or "/"
                if parent_dir.endswith("/"): new_path = parent_dir + new_name
                else: new_path = parent_dir + "/" + new_name
                try: dlg.dismiss()
                except Exception: pass
                toast("正在重命名...")

                def worker():
                    try:
                        owner._ftp_rename(remote_path, new_path)
                        def ok():
                            toast("✓ 已重命名")
                            try: state["dialog"].dismiss()
                            except Exception: pass
                            load()
                        class UR(dynamic_proxy(Runnable)):
                            def run(self): ok()
                        activity.runOnUiThread(UR())
                    except Exception as exc:
                        def err(): owner._show_alert(activity, "重命名失败", str(exc))
                        class UR2(dynamic_proxy(Runnable)):
                            def run(self): err()
                        activity.runOnUiThread(UR2())
                threading.Thread(target=worker, daemon=True).start()

            def close_click(dlg):
                try: dlg.dismiss()
                except Exception: pass

            owner._build_pretty_dialog(
                activity, "📝 重命名", remote_path, lambda dp_, c_, r_: box,
                [
                    {"text": "取消", "primary": False, "on_click": close_click},
                    {"text": "确定", "primary": True, "on_click": submit},
                ],
            )

        load()

    def _show_ftp_upload_picker(self, remote_dir):
        try:
            from java import dynamic_proxy, jclass, jarray
            from java.lang import String as JString, Runnable
        except Exception:
            return
        try:
            activity = self._current_android_activity(jclass)
        except Exception:
            return

        try: builder_class = jclass("com.google.android.material.dialog.MaterialAlertDialogBuilder")
        except Exception: builder_class = jclass("android.app.AlertDialog$Builder")
        click_listener = jclass("android.content.DialogInterface$OnClickListener")
        toast_class = jclass("android.widget.Toast")
        owner = self

        state = {"path": STORAGE_ROOT, "entries": []}

        def list_dir(p):
            try:
                entries = []
                for name in sorted(os.listdir(p), key=lambda v: v.lower()):
                    if name.startswith("."): continue
                    full = os.path.join(p, name)
                    if os.path.isdir(full): entries.append({"name": name, "is_dir": True, "path": full, "size": 0})
                    elif os.path.isfile(full):
                        try: size = os.path.getsize(full)
                        except Exception: size = 0
                        entries.append({"name": name, "is_dir": False, "path": full, "size": size})
                return entries
            except Exception: return []

        def do_upload(local_path):
            try: toast_class.makeText(activity, "正在上传...", toast_class.LENGTH_SHORT).show()
            except Exception: pass

            def worker():
                try:
                    remote = owner._ftp_upload(local_path, remote_dir)
                    def ok():
                        owner._show_alert(activity, "上传成功", "文件已上传到:\n" + remote)
                        owner._show_ftp_browser(remote_dir)
                    class UR(dynamic_proxy(Runnable)):
                        def run(self): ok()
                    activity.runOnUiThread(UR())
                except Exception as exc:
                    def err(): owner._show_alert(activity, "上传失败", str(exc))
                    class UR2(dynamic_proxy(Runnable)):
                        def run(self): err()
                    activity.runOnUiThread(UR2())
            threading.Thread(target=worker, daemon=True).start()

        class ItemClick(dynamic_proxy(click_listener)):
            def onClick(self, dialog, which):
                try:
                    idx = int(which)
                    p = state["path"]
                    entries = state["entries"]
                    has_parent = os.path.dirname(p) != p
                    offset = 1 if has_parent else 0
                    if has_parent and idx == 0:
                        state["path"] = os.path.dirname(p); dialog.dismiss(); show(); return
                    ei = idx - offset
                    if 0 <= ei < len(entries):
                        entry = entries[ei]
                        if entry["is_dir"]:
                            state["path"] = entry["path"]; dialog.dismiss(); show()
                        else:
                            dialog.dismiss(); do_upload(entry["path"])
                except Exception: pass

        def show():
            entries = list_dir(state["path"])
            state["entries"] = entries
            labels = []
            if os.path.dirname(state["path"]) != state["path"]: labels.append("⬆  返回上级")
            for e in entries:
                if e["is_dir"]: labels.append("📁  " + e["name"])
                else: labels.append("📄  {} ({})".format(e["name"], owner._format_size(e["size"])))
            if not labels: labels.append("（空目录）")

            b = builder_class(activity)
            b.setTitle("选本地文件上传到:\n" + remote_dir)
            b.setItems(jarray(JString)(labels), ItemClick())
            b.setNegativeButton("取消", None)
            b.show()

        show()
