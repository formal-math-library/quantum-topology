/-
The group SU(2) is a smooth retract of a neighbourhood of one in the matrices.
-/
import Canon.Lemmas.Gauge.Patching.Cocycle
import Canon.Lemmas.Gauge.QuaternionMatrix
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A retraction onto `SU(2)`

A linear left inverse of the embedding of the quaternions in the complex `2 × 2` matrices,
followed by the normalisation, retracts a neighbourhood of one smoothly onto `SU(2)`.  So
cocycles with values in `SU(2)` that converge with all derivatives can be patched.

## Main results

* `GaugePatching.exists_isRetractGroup_specialUnitary`: the retraction.
-/

open Set Matrix
open scoped Quaternion ContDiff Matrix.Norms.L2Operator

namespace GaugePatching

/-- The group `SU(2)` is a smooth retract of a neighbourhood of one in the complex `2 × 2`
matrices. -/
theorem exists_isRetractGroup_specialUnitary :
    ∃ (N : Set (Matrix (Fin 2) (Fin 2) ℂ))
      (r : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      IsRetractGroup (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) N r := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
    (Quaternion.toMatrix.toLinearMap : ℍ[ℝ] →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (LinearMap.ker_eq_bot.2 Quaternion.toMatrix_injective)
  set Lc := LinearMap.toContinuousLinearMap L
  have hLq : ∀ q : ℍ[ℝ], Lc (Quaternion.toMatrix q) = q := fun q => DFunLike.congr_fun hL q
  refine ⟨{A | Lc A ≠ 0}, fun A => Quaternion.toMatrixCLM ((‖Lc A‖⁻¹) • Lc A),
    { isUnit := fun U hU => Gauge.isUnit_of_mem_specialUnitaryGroup hU
      one_mem := (specialUnitaryGroup (Fin 2) ℂ).one_mem
      mul_mem := fun _ ha _ hb => (specialUnitaryGroup (Fin 2) ℂ).mul_mem ha hb
      inverse_mem := fun U hU => (Gauge.isUnit_and_inverse_mem_specialUnitaryGroup hU).2
      isOpen := isOpen_ne.preimage Lc.continuous
      one_mem_nhd := by
        show Lc 1 ≠ 0
        rw [← map_one Quaternion.toMatrix, hLq]
        exact one_ne_zero
      contDiffOn := fun A hA => ?_
      mapsTo := fun A hA => Quaternion.toMatrix_mem_specialUnitaryGroup (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hA)])
      eq_self := fun U hU _ => ?_ }⟩
  · exact ((Quaternion.toMatrixCLM.contDiff.contDiffAt).comp A
      ((((contDiffAt_norm ℝ hA).comp A Lc.contDiff.contDiffAt).inv
        (norm_ne_zero_iff.2 hA)).smul Lc.contDiff.contDiffAt)).contDiffWithinAt
  · obtain ⟨q, hq, rfl⟩ := Gauge.exists_toMatrix_eq_of_mem_specialUnitaryGroup hU
    show Quaternion.toMatrixCLM _ = _
    rw [hLq, hq, inv_one, one_smul]
    rfl

end GaugePatching
