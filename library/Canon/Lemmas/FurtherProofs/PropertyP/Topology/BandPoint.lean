/-
An annulus as the image of the plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The points of an annulus

An annulus is covered by the plane.

## Main definitions

* `FurtherProofs.PropertyP.bandPoint`: this covering.

## Main results

* `FurtherProofs.PropertyP.bandPoint_eq_iff`
* `FurtherProofs.PropertyP.range_bandPoint`
-/

open Set Function Complex
open scoped ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

/-- The points of an annulus in the coordinates of a band. -/
def bandPoint (q : ℝ × ℝ) : ℂ := exp ⟨2 * Real.arctan q.2, 2 * Real.pi * q.1⟩

theorem log_norm_bandPoint (q : ℝ × ℝ) : Real.log ‖bandPoint q‖ = 2 * Real.arctan q.2 := by
  rw [bandPoint, norm_exp, Real.log_exp]

theorem bandPoint_mem (q : ℝ × ℝ) :
    |Real.log ‖bandPoint q‖| < Real.pi ∧ bandPoint q ≠ 0 := by
  refine ⟨?_, exp_ne_zero _⟩
  rw [log_norm_bandPoint, abs_lt]
  constructor
  · linarith [Real.neg_pi_div_two_lt_arctan q.2]
  · linarith [Real.arctan_lt_pi_div_two q.2]

theorem contDiff_bandPoint : ContDiff ℝ ∞ bandPoint :=
  (contDiff_exp (𝕜 := ℝ)).comp (equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd)).prodMk
      (contDiff_const.mul contDiff_fst)))

theorem bijective_fderiv_bandPoint (q : ℝ × ℝ) : Bijective (fderiv ℝ bandPoint q) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (2 * Real.arctan q.2, 2 * Real.pi * q.1))
      (((2 * (1 / (1 + q.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ)) q := by
    refine HasFDerivAt.prodMk ?_ (hasFDerivAt_fst.const_mul _)
    exact (((Real.hasDerivAt_arctan q.2).comp_hasFDerivAt q
      hasFDerivAt_snd).const_mul 2).congr_fderiv (by rw [smul_smul])
  have h2 : HasFDerivAt bandPoint _ q :=
    ((hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp q
      (equivRealProdCLM.symm.hasFDerivAt.comp q h1)
  have h3 : 2 * (1 / (1 + q.2 ^ 2)) ≠ 0 := by positivity
  have h4 : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  rw [h2.fderiv]
  refine (mulRight_bijective₀ _ (exp_ne_zero _)).comp (equivRealProdCLM.symm.bijective.comp
    (bijective_iff_has_inverse.2
      ⟨fun v => (v.2 / (2 * Real.pi), v.1 / (2 * (1 / (1 + q.2 ^ 2)))), fun v => ?_, fun v => ?_⟩))
  · exact Prod.ext (mul_div_cancel_left₀ _ h4) (mul_div_cancel_left₀ _ h3)
  · exact Prod.ext (mul_div_cancel₀ _ h3) (mul_div_cancel₀ _ h4)

/-- The first coordinate is defined up to integers. -/
theorem bandPoint_eq_iff {p q : ℝ × ℝ} :
    bandPoint p = bandPoint q ↔ p.2 = q.2 ∧ ∃ m : ℤ, p.1 = q.1 + m := by
  refine exp_eq_exp_iff_exists_int.trans ⟨fun ⟨m, hm⟩ => ?_, fun ⟨h, m, hm⟩ => ⟨m, ?_⟩⟩
  · have h1 := congrArg re hm
    have h2 := congrArg im hm
    simp at h1 h2
    exact ⟨h1, m, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩
  · refine Complex.ext ?_ ?_
    · simp [h]
    · simp [hm]
      ring

theorem range_bandPoint : range bandPoint = {u | |Real.log ‖u‖| < Real.pi ∧ u ≠ 0} := by
  refine Subset.antisymm (range_subset_iff.2 bandPoint_mem) fun u hu => ?_
  have h1 := abs_lt.1 hu.1
  refine ⟨(u.arg / (2 * Real.pi), Real.tan (Real.log ‖u‖ / 2)), ?_⟩
  rw [bandPoint, Real.arctan_tan (by linarith) (by linarith), mul_div_cancel₀ _ two_ne_zero,
    mul_div_cancel₀ _ Real.two_pi_pos.ne']
  exact (congrArg exp (Complex.ext (log_re u).symm (log_im u).symm)).trans (exp_log hu.2)

end FurtherProofs.PropertyP
