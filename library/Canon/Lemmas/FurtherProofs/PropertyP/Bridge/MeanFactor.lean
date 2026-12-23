/-
Vectors are scaled so that the square of the norm becomes a mean.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Factors for harmonic means

## Main definitions

* `FurtherProofs.PropertyP.meanFactor w s e`: the number `k` for which `k ^ 2 * s` is the harmonic
  mean of `s` and `e` with the weight `w` for `e`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

/-- The number `k` for which `k ^ 2 * s` is the harmonic mean of `s` and `e` with the weight `w` for
`e`. -/
def meanFactor (w s e : ℝ) : ℝ := (√(1 + w * (s / e - 1)))⁻¹

variable {w s e : ℝ}

@[simp] theorem meanFactor_zero (s e : ℝ) : meanFactor 0 s e = 1 := by simp [meanFactor]

/-- The denominator is positive. -/
private theorem denominator_pos (hw : w ∈ Icc 0 1) (he : 0 < e) (hs : 0 ≤ s) (h : w < 1 ∨ 0 < s) :
    0 < 1 + w * (s / e - 1) := by
  have h1 : 1 + w * (s / e - 1) = 1 - w + w * (s / e) := by ring
  rw [h1]
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hw.1 (div_nonneg hs he.le))
  · rcases hw.1.eq_or_lt with h2 | h2
    · simp [← h2]
    · exact add_pos_of_nonneg_of_pos (by linarith [hw.2]) (mul_pos h2 (div_pos h he))

/-- The square of the norm lies between the old one and the given number. -/
theorem meanFactor_sq_mul_mem (hw : w ∈ Icc 0 1) (he : 0 < e) (hs : 0 ≤ s) (h : w < 1 ∨ 0 < s) :
    meanFactor w s e ^ 2 * s ∈ uIcc s e := by
  have h1 := denominator_pos hw he hs h
  have h2 : meanFactor w s e ^ 2 * s = s / (1 + w * (s / e - 1)) := by
    rw [meanFactor, inv_pow, Real.sq_sqrt h1.le, inv_mul_eq_div]
  have h3 : e * (1 + w * (s / e - 1)) = e + w * (s - e) := by field_simp
  rw [h2, mem_uIcc]
  rcases le_total s e with h4 | h4
  · have h5 : s / e - 1 ≤ 0 := sub_nonpos.2 ((div_le_one he).2 h4)
    refine .inl ⟨(le_div_iff₀ h1).2 (mul_le_of_le_one_right hs ?_), (div_le_iff₀ h1).2 ?_⟩
    · linarith [mul_nonpos_of_nonneg_of_nonpos hw.1 h5]
    · rw [h3]
      nlinarith [hw.2]
  · have h5 : 0 ≤ s / e - 1 := sub_nonneg.2 ((one_le_div he).2 h4)
    refine .inr ⟨(le_div_iff₀ h1).2 ?_, (div_le_iff₀ h1).2 (le_mul_of_one_le_right hs ?_)⟩
    · rw [h3]
      nlinarith [hw.2]
    · linarith [mul_nonneg hw.1 h5]

theorem meanFactor_one_sq_mul (he : 0 < e) (hs : 0 < s) : meanFactor 1 s e ^ 2 * s = e := by
  rw [meanFactor, one_mul, add_sub_cancel, inv_pow, Real.sq_sqrt (div_pos hs he).le, inv_div,
    div_mul_cancel₀ _ hs.ne']

theorem contDiffAt_meanFactor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w s e : E → ℝ}
    {x : E} (hw : w x ∈ Icc 0 1) (he : 0 < e x) (hs : 0 ≤ s x) (h : w x < 1 ∨ 0 < s x)
    (hwx : ContDiffAt ℝ ∞ w x) (hsx : ContDiffAt ℝ ∞ s x) (hex : ContDiffAt ℝ ∞ e x) :
    ContDiffAt ℝ ∞ (fun x => meanFactor (w x) (s x) (e x)) x := by
  have h1 := denominator_pos hw he hs h
  exact ((contDiffAt_const.add (hwx.mul ((hsx.div hex he.ne').sub contDiffAt_const))).sqrt
    h1.ne').inv (Real.sqrt_pos.2 h1).ne'

end FurtherProofs.PropertyP
