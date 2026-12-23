/-
Lemmas only: shifts of the circle near one that fix minus one.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Shifts of the circle

A map of the plane that turns the right half plane back by an angle and fixes the values of real
part at most `-1/2`.  So after it a circle valued map is one where it was `exp (s I)`, and it is
minus one only where it was.

## Main definitions

* `FloerLinks.Lattice.circleShift`
-/

noncomputable section

open Complex
open scoped ContDiff

namespace FloerLinks.Lattice

/-- The turn back by the angle `s` on the right half plane, cut off near minus one. -/
def circleShift (s : ℝ) (w : ℂ) : ℂ :=
  w * exp (-((s * Real.smoothTransition (2 * w.re + 1) : ℝ) : ℂ) * I)

/-- The shift is smooth in the angle and the point. -/
theorem contDiff_circleShift : ContDiff ℝ ∞ fun p : ℝ × ℂ => circleShift p.1 p.2 := by
  refine contDiff_snd.mul (ContDiff.cexp ?_)
  exact ((ofRealCLM.contDiff.comp (contDiff_fst.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (reCLM.contDiff.comp contDiff_snd)).add contDiff_const)))).neg).mul
      contDiff_const

/-- The shift by nothing is the identity. -/
theorem circleShift_zero (w : ℂ) : circleShift 0 w = w := by simp [circleShift]

/-- On the right half plane the shift is the turn. -/
theorem circleShift_of_re_nonneg (s : ℝ) {w : ℂ} (h : 0 ≤ w.re) :
    circleShift s w = exp (-(s : ℂ) * I) * w := by
  rw [circleShift, Real.smoothTransition.one_of_one_le (by linarith), mul_one, mul_comm]

/-- Shifts keep the modulus. -/
theorem norm_circleShift (s : ℝ) (w : ℂ) : ‖circleShift s w‖ = ‖w‖ := by
  rw [circleShift, norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]

/-- The turn by at most one leaves the point in the right half plane. -/
theorem re_exp_mul_I_pos {s : ℝ} (hs : |s| ≤ 1) : 1 / 2 < (exp ((s : ℂ) * I)).re := by
  rw [exp_ofReal_mul_I_re, ← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg s) (by linarith [Real.pi_gt_three])
    (by linarith [Real.pi_gt_three])

/-- A point that is shifted to `c` is `c` turned. -/
theorem eq_mul_of_circleShift_eq {s : ℝ} {w c : ℂ} (h : circleShift s w = c) :
    w = c * exp (((s * Real.smoothTransition (2 * w.re + 1) : ℝ) : ℂ) * I) := by
  rw [← h, circleShift, mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one]

/-- The angle of the shift is at most that of the turn. -/
theorem abs_mul_smoothTransition_le {s : ℝ} (hs : |s| ≤ 1) (x : ℝ) :
    |s * Real.smoothTransition x| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg x)]
  exact (mul_le_of_le_one_right (abs_nonneg s) (Real.smoothTransition.le_one x)).trans hs

/-- **The new value one is the turned one.** -/
theorem circleShift_eq_one_iff {s : ℝ} (hs : |s| ≤ 1) {w : ℂ} :
    circleShift s w = 1 ↔ w = exp ((s : ℂ) * I) := by
  constructor
  · intro h
    have hw := eq_mul_of_circleShift_eq h
    rw [one_mul] at hw
    have hre : 0 ≤ w.re := by
      rw [hw]
      linarith [re_exp_mul_I_pos (abs_mul_smoothTransition_le hs (2 * w.re + 1))]
    rwa [Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * w.re + 1 by linarith),
      mul_one] at hw
  · rintro rfl
    rw [circleShift_of_re_nonneg s (by linarith [re_exp_mul_I_pos hs]), neg_mul, ← exp_add,
      neg_add_cancel, exp_zero]

/-- Only minus one is shifted to minus one. -/
theorem circleShift_ne_neg_one {s : ℝ} (hs : |s| ≤ 1) {w : ℂ} (hw : w ≠ -1) :
    circleShift s w ≠ -1 := by
  intro h
  have e := eq_mul_of_circleShift_eq h
  have hre : 2 * w.re + 1 ≤ 0 := by
    have h1 := re_exp_mul_I_pos (abs_mul_smoothTransition_le hs (2 * w.re + 1))
    have h2 := congrArg re e
    rw [neg_one_mul, neg_re] at h2
    linarith
  rw [Real.smoothTransition.zero_of_nonpos hre, mul_zero, ofReal_zero, zero_mul, exp_zero,
    mul_one] at e
  exact hw e

/-- A turned value is near one. -/
theorem norm_exp_mul_I_sub_one_le (s : ℝ) : ‖exp ((s : ℂ) * I) - 1‖ ≤ |s| := by
  simpa [mul_comm] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := s)

end FloerLinks.Lattice

end
