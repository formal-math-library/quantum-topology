import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Positive smooth functions

## Main definitions

* `SeidelSmith.truncation δ`: a positive smooth function that is the identity from `δ` on.
-/

open scoped ContDiff

noncomputable section

namespace SeidelSmith

/-- A positive smooth function that is the identity from `δ` on. -/
def truncation (δ x : ℝ) : ℝ := 1 + Real.smoothTransition (2 * x / δ - 1) * (x - 1)

theorem contDiff_truncation (δ : ℝ) : ContDiff ℝ ∞ (truncation δ) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const δ).sub contDiff_const)).mul
      (contDiff_id.sub contDiff_const))

variable {δ : ℝ} (hδ : 0 < δ) {x : ℝ}
include hδ

theorem truncation_pos (x : ℝ) : 0 < truncation δ x := by
  have h0 := Real.smoothTransition.nonneg (2 * x / δ - 1)
  have h1 := Real.smoothTransition.le_one (2 * x / δ - 1)
  rcases le_or_gt x 0 with hx | hx
  · rw [truncation, Real.smoothTransition.zero_of_nonpos, zero_mul, add_zero]
    · exact one_pos
    · have := div_nonpos_of_nonpos_of_nonneg (by linarith : 2 * x ≤ 0) hδ.le
      linarith
  · rw [truncation]
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · nlinarith [mul_pos h hx]

theorem truncation_of_le (hx : δ ≤ x) : truncation δ x = x := by
  rw [truncation, Real.smoothTransition.one_of_one_le]
  · ring
  · have := (le_div_iff₀ hδ).2 (by linarith : 2 * δ ≤ 2 * x)
    linarith

end SeidelSmith
