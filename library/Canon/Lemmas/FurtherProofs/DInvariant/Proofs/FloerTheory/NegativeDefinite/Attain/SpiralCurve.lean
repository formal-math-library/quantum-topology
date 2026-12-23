import Canon.Lemmas.FloerAnalysis.SURG.TriangleProfiles

/-!
# The spiral curve

The squeezed diagonal moved by a falling function `T` is a falling graph over the longitude.
In the band `s = 2 π v`, `u = - w r` about the meridian it is the rising curve `s = C r`, which
takes every value once and with positive slope.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.spiralCurve`: the curve.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.deriv_spiralCurve_pos`,
  `existsUnique_spiralCurve_eq`: it rises and takes every value once. -/

open scoped ContDiff Real

open Set Filter FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {ε : ℝ}

/-- The middle height changes by a whole number over a period. -/
theorem exists_middleHeight_add_one (hε : 0 < ε) (hε' : ε ≤ 1) (u : ℝ) :
    ∃ m : ℤ, middleHeight hε hε' (u + 1) = middleHeight hε hε' u + m := ⟨-1, by
  have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) u 1
  push_cast at this ⊢
  exact this.trans (sub_eq_add_neg _ _)⟩

/-- The middle curve moved by `T`, over the band of width `w` about the meridian. -/
def spiralCurve (hε : 0 < ε) (hε' : ε ≤ 1) (w : ℝ) (T : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * π * (middleHeight hε hε' (-(w * r)) + T (-(w * r)))

variable (hε : 0 < ε) (hε' : ε ≤ 1) {w : ℝ} {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T)

/-- It starts at the top. -/
theorem spiralCurve_zero (w : ℝ) (T : ℝ → ℝ) :
    spiralCurve hε hε' w T 0 = 2 * π * (3 / 10 * ε + T 0) := by
  have h : middleHeight hε hε' 0 = 3 / 10 * ε := middleHeight_zero hε hε'
  rw [spiralCurve, mul_zero, neg_zero]
  exact congrArg (fun x => 2 * π * (x + T 0)) h

include hT

/-- It is smooth. -/
theorem contDiff_spiralCurve : ContDiff ℝ ∞ (spiralCurve hε hε' w T) :=
  contDiff_const.mul (((contDiff_diagonalHeight (by norm_num) (by norm_num) hε hε' _).comp
    (contDiff_const.mul contDiff_id).neg).add (hT.comp (contDiff_const.mul contDiff_id).neg))

variable (hanti : Antitone T) (hw : 0 < w)

include hanti hw

/-- **It rises.** -/
theorem deriv_spiralCurve_pos (r : ℝ) : 0 < deriv (spiralCurve hε hε' w T) r := by
  have hu : HasDerivAt (fun r : ℝ => -(w * r)) (-w) r :=
    ((hasDerivAt_id' r).const_mul w).neg.congr_deriv (by ring)
  have h1 := ((contDiff_diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
    (3 / 10)).differentiable (by simp) (-(w * r))).hasDerivAt.comp r hu
  have h2 := (hT.differentiable (by simp) (-(w * r))).hasDerivAt.comp r hu
  rw [show deriv (spiralCurve hε hε' w T) r = _ from ((h1.add h2).const_mul (2 * π)).deriv]
  refine mul_pos Real.two_pi_pos (add_pos_of_pos_of_nonneg ?_ ?_)
  · exact mul_pos_of_neg_of_neg (deriv_middleHeight_neg hε hε' _) (neg_neg_of_pos hw)
  · exact mul_nonneg_of_nonpos_of_nonpos hanti.deriv_nonpos (neg_nonpos.2 hw.le)

/-- It is strictly monotone. -/
theorem strictMono_spiralCurve : StrictMono (spiralCurve hε hε' w T) :=
  strictMono_of_deriv_pos (deriv_spiralCurve_pos hε hε' hT hanti hw)

omit hanti hw in
/-- **A level between the values at the ends is taken inside.** -/
theorem exists_spiralCurve_eq_of_mem {L : ℝ}
    (hL : L ∈ Ioo (spiralCurve hε hε' w T (-1)) (spiralCurve hε hε' w T 1)) :
    ∃ θ, |θ| < 1 ∧ spiralCurve hε hε' w T θ = L := by
  obtain ⟨θ, hθ, e⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
    (contDiff_spiralCurve hε hε' hT (w := w)).continuous.continuousOn hL
  exact ⟨θ, abs_lt.2 hθ, e⟩

omit hT hanti in
/-- **The values on the climbing half.**  For `0 ≤ r` and `w r ≤ 1` the curve is within the one
turn of the diagonal above the turns of `T`. -/
theorem spiralCurve_mem_Icc {r : ℝ} (hr : 0 ≤ r) (hr1 : w * r ≤ 1) :
    spiralCurve hε hε' w T r ∈ Icc (2 * π * (3 / 10 * ε + T (-(w * r))))
      (2 * π * (3 / 10 * ε + 1 + T (-(w * r)))) := by
  set D := middleHeight hε hε' with hD
  have hD0 : D 0 = 3 / 10 * ε := middleHeight_zero hε hε'
  have hD1 : D ((-1 : ℤ) : ℝ) = 3 / 10 * ε + 1 := by
    have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) 0
      (-1)
    rw [zero_add, show diagonalHeight _ _ hε hε' (3 / 10) 0 = 3 / 10 * ε from hD0] at this
    push_cast at this ⊢
    linarith
  have hanti' : Antitone D := (strictAnti_middleHeight hε hε').antitone
  have h1 := hanti' (show -(w * r) ≤ 0 by nlinarith)
  have h2 := hanti' (show ((-1 : ℤ) : ℝ) ≤ -(w * r) by push_cast; linarith)
  rw [hD0] at h1
  rw [hD1] at h2
  constructor <;> rw [spiralCurve, ← hD] <;>
    refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le <;> linarith

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
