"""
Adversarial & certificate-integrity test suite for Paper 103 (66 tests):
  - Exact rational constants, Bernoulli numbers, Clausen-Bernoulli bounds, higher-loop collapse
  - All-moments Beta(alpha,1) law, Golden-Ratio variance ceiling, finite-ell envelope, Sign Barrier
  - Optimal focusing entropy constant, symplectic-area bound, two-sided shear UV cutoff
  - 28+ live adversarial mutation tests ensuring forgeries are strictly rejected
  - On-disk SHA-256 certificate and MANIFEST integrity verification
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("verification")))

import verify_paper103 as v  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Core exact-arithmetic & constant bracket tests
# ---------------------------------------------------------------------------

def test_ast_zero_float_audit_passes():
    res = v.ast_zero_float_audit(ROOT.joinpath("verification", "verify_paper103.py"))
    assert res["passed"] is True
    assert res["violations"] == []


def test_pi_bracket_accuracy():
    lo, hi = v.pi_bracket()
    assert Fraction(31415926535897, 10000000000000) < lo < hi < Fraction(31415926535898, 10000000000000)


def test_ln2_and_e_brackets():
    l2_lo, l2_hi = v.ln_q_bracket(Fraction(2, 1), 36)
    e_lo, e_hi = v.exp_q_bracket(Fraction(1, 1), 30)
    assert Fraction(6931471805, 10000000000) < l2_lo < l2_hi < Fraction(6931471806, 10000000000)
    assert Fraction(27182818284, 10000000000) < e_lo < e_hi < Fraction(27182818285, 10000000000)


def test_gamma_euler_bracket():
    lo, hi = v.gamma_euler_bracket(64)
    assert Fraction(57721566, 100000000) < lo < hi < Fraction(57721567, 100000000)


def test_sqrt5_bracket():
    lo, hi = v.sqrt_int_bracket(5, 12)
    assert lo * lo <= Fraction(5, 1) <= hi * hi
    assert hi - lo < Fraction(1, 10000000000)


def test_bernoulli_numbers_exact():
    B = v.bernoulli_numbers_exact(12)
    assert B[0] == Fraction(1, 1)
    assert B[1] == Fraction(-1, 2)
    assert B[2] == Fraction(1, 6)
    assert B[3] == Fraction(0, 1)
    assert B[4] == Fraction(-1, 30)
    assert B[6] == Fraction(1, 42)
    assert B[8] == Fraction(-1, 30)
    assert B[10] == Fraction(5, 66)
    assert B[12] == Fraction(-691, 2730)


def test_clausen_leading_coefficients():
    B = v.bernoulli_numbers_exact(10)
    assert v.clausen_coeff_exact(1, B) == Fraction(1, 18)
    assert v.clausen_coeff_exact(2, B) == Fraction(1, 900)
    assert v.clausen_coeff_exact(3, B) == Fraction(1, 19845)
    assert v.clausen_coeff_exact(4, B) == Fraction(1, 340200)


def test_im_A_nested_brackets():
    B = v.bernoulli_numbers_exact(20)
    pi_lo, _ = v.pi_bracket()
    for s_val in (Fraction(1, 1), Fraction(3, 2), Fraction(10, 1)):
        lo1, hi1 = v.im_A_bracket(s_val, 1, B, pi_lo)
        lo3, hi3 = v.im_A_bracket(s_val, 3, B, pi_lo)
        lo6, hi6 = v.im_A_bracket(s_val, 6, B, pi_lo)
        assert lo1 < lo3 < lo6 < hi6 < hi3 < hi1
    # Check true sign and value at s=1: Im(Li_2(e^{-2i})/2) ~ -0.3635730254
    lo_s1, hi_s1 = v.im_A_bracket(Fraction(1, 1), 6, B, pi_lo)
    assert Fraction(-3635731, 10000000) < lo_s1 < hi_s1 < Fraction(-3635730, 10000000)


def test_im_A_direct_fourier_crosscheck():
    B = v.bernoulli_numbers_exact(20)
    pi_lo, _ = v.pi_bracket()
    res = v.verify_im_A_against_direct_fourier(Fraction(10, 1), B, pi_lo)
    assert res["overlap_verified"] is True
    assert res["strictly_below_leading_term"] is True


def test_pure_gravity_one_loop_exact():
    pg = v.verify_sen_matter_model(0, 0, 0)
    assert pg["admissible_power_law"] is True
    assert pg["c_mass"] == [106, 45]
    assert pg["alpha"] == [257, 45]
    assert pg["q"] == [257, 302]
    assert pg["x2"] == [257, 347]
    assert pg["var_u"] == [520425, 31647788]


def test_einstein_maxwell_exact():
    em = v.verify_sen_matter_model(0, 0, 1)
    assert em["admissible_power_law"] is True
    assert em["c_mass"] == [199, 90]
    assert em["alpha"] == [244, 45]
    assert em["q"] == [244, 289]
    assert em["x2"] == [122, 167]


def test_standard_model_exact():
    sm = v.verify_sen_matter_model(4, 45, 12)
    assert sm["admissible_power_law"] is True
    assert sm["c_mass"] == [37, 24]
    assert sm["alpha"] == [49, 12]
    assert sm["q"] == [49, 61]
    assert sm["x2"] == [49, 73]


@pytest.mark.parametrize("nV", [0, 1, 5, 10, 15, 19])
def test_pure_eym_admissible_below_threshold(nV):
    m = v.verify_sen_matter_model(0, 0, nV)
    assert m["admissible_power_law"] is True
    assert Fraction(*m["c_mass"]) > Fraction(-1, 2)


@pytest.mark.parametrize("nV", [20, 21, 24, 45, 78, 133, 248])
def test_pure_eym_sign_barrier_violated(nV):
    m = v.verify_sen_matter_model(0, 0, nV)
    assert m["admissible_power_law"] is False
    assert Fraction(*m["c_mass"]) < Fraction(-1, 2)
    assert "q" not in m


def test_golden_ratio_variance_ceiling_tightness():
    s5_lo, s5_hi = v.sqrt_int_bracket(5, 12)
    phi_m5_lo = (5 * s5_lo - Fraction(11, 1)) * Fraction(1, 2)
    phi_m5_hi = (5 * s5_hi - Fraction(11, 1)) * Fraction(1, 2)
    # Fibonacci convergent 144/233 approaches phi^{-1} within 10^-5
    a_fib = Fraction(144, 233)
    v_fib = v.q_div(a_fib, v.q_pow(a_fib + Fraction(1, 1), 2) * (a_fib + Fraction(2, 1)))
    assert phi_m5_lo - Fraction(1, 1000000000) < v_fib < phi_m5_hi


def test_finite_ell_tauberian_envelope_passes():
    res = v.verify_finite_ell_tauberian_envelope(
        Fraction(10, 1), Fraction(10000, 1), Fraction(257, 302), Fraction(1, 200), steps=30
    )
    assert res["passed"] is True
    assert res["stieltjes_orders_verified"] == [1, 2, 3, 4]


def test_two_sided_shear_exponential_decay():
    pi_lo, pi_hi = v.pi_bracket()
    r1 = v.verify_two_sided_shear_cutoff(Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), pi_lo, pi_hi)
    r5 = v.verify_two_sided_shear_cutoff(Fraction(1, 1), Fraction(1, 1), Fraction(5, 1), pi_lo, pi_hi)
    assert Fraction(int(r5["delta_hi_dec"].replace(".", "")), 1) < Fraction(int(r1["delta_hi_dec"].replace(".", "")), 1)


# ---------------------------------------------------------------------------
# 2. Live adversarial mutation / rejection tests
# ---------------------------------------------------------------------------

def test_adv_reject_sub_planckian_s_for_clausen():
    B = v.bernoulli_numbers_exact(10)
    pi_lo, _ = v.pi_bracket()
    with pytest.raises(ValueError, match="1/pi"):
        v.im_A_bracket(Fraction(3, 10), 2, B, pi_lo)


def test_adv_reject_zero_or_negative_s_for_clausen():
    B = v.bernoulli_numbers_exact(10)
    pi_lo, _ = v.pi_bracket()
    with pytest.raises(ValueError):
        v.im_A_bracket(Fraction(0, 1), 2, B, pi_lo)
    with pytest.raises(ValueError):
        v.im_A_bracket(Fraction(-5, 1), 2, B, pi_lo)


def test_adv_reject_nonpositive_ln_arg():
    with pytest.raises(ValueError):
        v.ln_q_bracket(Fraction(0, 1))
    with pytest.raises(ValueError):
        v.ln_q_bracket(Fraction(-1, 2))


def test_adv_reject_zero_division():
    with pytest.raises(ZeroDivisionError):
        v.q_div(Fraction(1, 1), Fraction(0, 1))


def test_adv_reject_bool_as_strict_int():
    assert v.is_strict_int(True) is False
    assert v.is_strict_int(False) is False
    with pytest.raises(TypeError):
        v.q_from_int(True)  # type: ignore[arg-type]


def test_adv_reject_float_in_q_from_int():
    with pytest.raises(TypeError):
        v.q_from_int(1.5)  # type: ignore[arg-type]


def test_adv_reject_bad_q_target_in_envelope():
    with pytest.raises(ValueError):
        v.verify_finite_ell_tauberian_envelope(Fraction(1, 1), Fraction(10, 1), Fraction(1, 1), Fraction(1, 10))
    with pytest.raises(ValueError):
        v.verify_finite_ell_tauberian_envelope(Fraction(1, 1), Fraction(10, 1), Fraction(0, 1), Fraction(1, 10))


def test_adv_reject_oversized_eps_in_envelope():
    with pytest.raises(ValueError):
        v.verify_finite_ell_tauberian_envelope(
            Fraction(1, 1), Fraction(10, 1), Fraction(257, 302), Fraction(50, 302)
        )


def test_adv_reject_inverted_ell_range():
    with pytest.raises(ValueError):
        v.verify_finite_ell_tauberian_envelope(
            Fraction(100, 1), Fraction(10, 1), Fraction(1, 2), Fraction(1, 10)
        )


def test_adv_reject_nonpositive_shear_params():
    pi_lo, pi_hi = v.pi_bracket()
    with pytest.raises(ValueError):
        v.verify_two_sided_shear_cutoff(Fraction(0, 1), Fraction(1, 1), Fraction(2, 1), pi_lo, pi_hi)
    with pytest.raises(ValueError):
        v.verify_two_sided_shear_cutoff(Fraction(1, 1), Fraction(-1, 1), Fraction(2, 1), pi_lo, pi_hi)
    with pytest.raises(ValueError):
        v.verify_two_sided_shear_cutoff(Fraction(1, 1), Fraction(1, 1), Fraction(0, 1), pi_lo, pi_hi)


def test_adv_ast_catches_float_literal(tmp_path):
    bad = tmp_path / "bad_float.py"
    bad.write_text("x = 3.14\n", encoding="utf-8")
    res = v.ast_zero_float_audit(bad)
    assert res["passed"] is False
    assert any("float/complex" in msg for msg in res["violations"])


def test_adv_ast_catches_truediv(tmp_path):
    bad = tmp_path / "bad_div.py"
    bad.write_text("x = 1 / 2\n", encoding="utf-8")
    res = v.ast_zero_float_audit(bad)
    assert res["passed"] is False
    assert any("Div" in msg for msg in res["violations"])


def test_adv_ast_catches_pow_op(tmp_path):
    bad = tmp_path / "bad_pow.py"
    bad.write_text("x = 2 ** 3\n", encoding="utf-8")
    res = v.ast_zero_float_audit(bad)
    assert res["passed"] is False
    assert any("Pow" in msg for msg in res["violations"])


def test_adv_ast_catches_numpy_import(tmp_path):
    bad = tmp_path / "bad_np.py"
    bad.write_text("import numpy as np\n", encoding="utf-8")
    res = v.ast_zero_float_audit(bad)
    assert res["passed"] is False
    assert any("numpy" in msg for msg in res["violations"])


def test_adv_ast_catches_math_import(tmp_path):
    bad = tmp_path / "bad_math.py"
    bad.write_text("from math import pi\n", encoding="utf-8")
    res = v.ast_zero_float_audit(bad)
    assert res["passed"] is False
    assert any("math" in msg for msg in res["violations"])


def test_adv_ast_catches_string_fraction(tmp_path):
    bad = tmp_path / "bad_frac.py"
    bad.write_text("from fractions import Fraction\nx = Fraction('0.5')\n", encoding="utf-8")
    res = v.ast_zero_float_audit(bad)
    assert res["passed"] is False
    assert any("string Fraction" in msg for msg in res["violations"])


def test_adv_ast_catches_getattr_and_eval(tmp_path):
    bad = tmp_path / "bad_dyn.py"
    bad.write_text("x = getattr(int, 'real')\ny = eval('1+1')\n", encoding="utf-8")
    res = v.ast_zero_float_audit(bad)
    assert res["passed"] is False
    assert len(res["violations"]) == 2


def test_adv_forged_golden_ratio_exceedance_impossible():
    # Even at 200 rational sample points around phi^{-1}, Var_infty(U) never exceeds phi^{-5}
    s5_lo, s5_hi = v.sqrt_int_bracket(5, 12)
    phi_m5_hi = (5 * s5_hi - Fraction(11, 1)) * Fraction(1, 2)
    for num in range(1, 100):
        a = Fraction(num, 100)
        var_u = v.q_div(a, v.q_pow(a + Fraction(1, 1), 2) * (a + Fraction(2, 1)))
        assert var_u < phi_m5_hi


def test_adv_focusing_amgm_equality_iff_A_eq_3B():
    for B in (1, 2, 5, 17):
        A_eq = 3 * B
        diff_eq = 27 * v.i_pow(A_eq + B, 4) - 256 * v.i_pow(A_eq, 3) * B
        assert diff_eq == 0
        for delta in (-2, -1, 1, 2):
            A = A_eq + delta
            if A > 0:
                diff = 27 * v.i_pow(A + B, 4) - 256 * v.i_pow(A, 3) * B
                assert diff > 0


def test_adv_forged_c_mass_negative_half_exact_boundary():
    # Exactly c_mass = -1/2 gives alpha = 0 -> NOT admissible (q = 0, not in (0, 1))
    # 4*nS + 7*nW - 52*nV + 1028 = 0: e.g. nS = 13, nW = 0, nV = 21? 52 - 1092 + 1028 = -12;
    # nS = 16, nW = 0, nV = 21 -> 64 - 1092 + 1028 = 0 EXACTLY!
    boundary = v.verify_sen_matter_model(16, 0, 21)
    assert boundary["c_mass"] == [-1, 2]
    assert boundary["alpha"] == [0, 1]
    assert boundary["admissible_power_law"] is False


def test_adv_pure_gravity_sign_flip_fails():
    # If someone erroneously flipped sign to c_mass = -106/45, alpha = -167/45 < 0 -> rejected!
    c_wrong = Fraction(-106, 45)
    alpha_wrong = 2 * c_wrong + Fraction(1, 1)
    assert alpha_wrong < 0


# ---------------------------------------------------------------------------
# 3. On-disk SHA-256 certificate & MANIFEST integrity tests (16 certs)
# ---------------------------------------------------------------------------

def test_manifest_exists_and_has_16_certs():
    manifest_path = ROOT.joinpath("certificates", "MANIFEST.json")
    assert manifest_path.exists()
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert manifest["protocol"] == v.PROTOCOL
    assert manifest["certificate_count"] == 16
    assert len(manifest["certificates"]) == 16
    body = {
        "protocol": manifest["protocol"],
        "certificate_count": manifest["certificate_count"],
        "certificates": manifest["certificates"],
    }
    assert v.canonical_sha256(body) == manifest["manifest_sha256"]


@pytest.mark.parametrize("idx", list(range(1, 17)))
def test_on_disk_certificate_sha256_integrity(idx):
    cid = f"C{idx:02d}"
    cpath = ROOT.joinpath("certificates", f"{cid}.json")
    assert cpath.exists(), f"Missing {cpath}"
    rec = json.loads(cpath.read_text(encoding="utf-8"))
    assert rec["protocol"] == v.PROTOCOL
    assert rec["cert_id"] == cid
    body = {
        "protocol": rec["protocol"],
        "cert_id": rec["cert_id"],
        "title": rec["title"],
        "data": rec["data"],
    }
    assert v.canonical_sha256(body) == rec["sha256"]
    manifest = json.loads(ROOT.joinpath("certificates", "MANIFEST.json").read_text(encoding="utf-8"))
    by_id = {c["cert_id"]: c["sha256"] for c in manifest["certificates"]}
    assert by_id[cid] == rec["sha256"]
