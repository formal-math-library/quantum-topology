/-
Estimates of forms on twisted framed four-manifolds.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedForms.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Products of functions in `L⁴`, and the norm of a form

* `FurtherProofs.PropertyP.eLpNorm_mul_le_two`: products of functions in `L⁴` are in `L²`.
* `FurtherProofs.PropertyP.norm_le_sum_norm`: the norm of a form is at most the sum of those of
  its components.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.PropertyP

/-- Products of functions in `L⁴` are in `L²`. -/
theorem eLpNorm_mul_le_two {M : Type*} [MeasurableSpace M] {μ : Measure M} {f g : M → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    eLpNorm (fun x => f x * g x) 2 μ ≤ eLpNorm f 4 μ * eLpNorm g 4 μ := by
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal four_ne_zero ENNReal.ofNat_ne_top, enorm_eq_self, h2, h4,
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hf.pow_const (2 : ℝ)) (hg.pow_const (2 : ℝ))
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul, show (2 : ℝ) * 2 = 4 by norm_num] at h
  refine (ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

section Forms

variable {M : Type*}

/-- The norm of a form is at most the sum of those of its components. -/
theorem norm_le_sum_norm (a : FormSpace) : ‖a‖ ≤ ∑ i, ‖a i‖ := by
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => norm_nonneg _, ?_⟩
  simp only [Fin.sum_univ_four]
  have h := fun i j => mul_nonneg (norm_nonneg (a i)) (norm_nonneg (a j))
  nlinarith [h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]

end Forms

end FurtherProofs.PropertyP
