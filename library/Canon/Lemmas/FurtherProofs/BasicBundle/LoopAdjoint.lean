/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TangentConvolution
import Canon.Lemmas.FurtherProofs.BasicBundle.LoopCovers

/-!
# Conjugation by points of the loop group

The tangent vectors at the unit of a group of finite type with values in Laurent series are the
loops in the Lie algebra.  So points of the loop group conjugate loops to loops.

## Main results

* `HopfAlgebra.exists_loopForm_eq`: tangent vectors are loops.
* `HopfAlgebra.exists_toConv_loopForm_mul_eq`: **points of the loop group conjugate loops.**
-/

noncomputable section

open WithConv LieAlgebra.AffineLaurent
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H] {R : Type*}
  [CommRing R] [Algebra ℂ R]

/-- Functions take prescribed values at a basis of the Lie algebra. -/
theorem surjective_eval_pointDerivation :
    Function.Surjective (PointDerivation.toForm ℂ H).flip := by
  rw [← LinearMap.dualMap_injective_iff]
  refine (injective_iff_map_eq_zero _).2 fun F hF => ?_
  obtain ⟨ξ, rfl⟩ := (Module.evalEquiv ℂ (PointDerivation ℂ H)).surjective F
  rw [show ξ = 0 from PointDerivation.ext fun a => ?_, map_zero]
  rw [map_zero, LinearMap.zero_apply]
  exact DFunLike.congr_fun hF a

/-- **Tangent vectors at the unit with values in Laurent series are loops.** -/
theorem exists_loopForm_eq (φ : tangentSpace ℂ H (LaurentSeries R)) :
    ∃ x, loopForm x = (φ : H →ₗ[ℂ] LaurentSeries R) := by
  let b := Module.finBasis ℂ (PointDerivation ℂ H)
  choose h hh using fun j => surjective_eval_pointDerivation (H := H) (b.coord j)
  refine ⟨∑ j, (φ : H →ₗ[ℂ] LaurentSeries R) (h j) ⊗ₜ b j, LinearMap.ext fun a => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun μ => ?_)⟩
  let ξ : PointDerivation ℂ H := PointDerivation.mk (μ ∘ₗ (φ : H →ₗ[ℂ] LaurentSeries R))
    fun a b => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, φ.2 a b, map_add,
        ← Algebra.smul_def, mul_comm, ← Algebra.smul_def, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, mul_comm (μ _)]
  have hc : ∀ j, b.repr ξ j = μ ((φ : H →ₗ[ℂ] LaurentSeries R) (h j)) := fun j =>
    (LinearMap.congr_fun (hh j) ξ).symm
  have hξ : PointDerivation.toForm ℂ H ξ a = μ ((φ : H →ₗ[ℂ] LaurentSeries R) a) := rfl
  rw [map_sub, ← hξ, ← b.sum_repr ξ, sub_eq_zero]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul]
  rfl

/-- The tangent vector of a loop. -/
def loopTangent (x : LaurentSeries R ⊗[ℂ] PointDerivation ℂ H) :
    tangentSpace ℂ H (LaurentSeries R) :=
  ⟨loopForm x, fun a b => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]; ring
    | tmul f ξ =>
      change PointDerivation.toForm ℂ H ξ (a * b) • f = _ * (PointDerivation.toForm ℂ H ξ b • f) +
        (PointDerivation.toForm ℂ H ξ a • f) * _
      rw [PointDerivation.toForm_mul, add_smul, mul_smul, mul_comm (PointDerivation.toForm ℂ H ξ a),
        mul_smul, Algebra.smul_def, Algebra.smul_def (Coalgebra.counit b),
        mul_comm (algebraMap ℂ _ (Coalgebra.counit b))]⟩

/-- **Points of the loop group conjugate loops to loops.** -/
theorem exists_toConv_loopForm_mul_eq (g : Points ℂ H (LaurentSeries R))
    (x : LaurentSeries R ⊗[ℂ] PointDerivation ℂ H) :
    ∃ x', toConv (loopForm x') * g.toConvForm = g.toConvForm * toConv (loopForm x) := by
  obtain ⟨x', hx'⟩ := exists_loopForm_eq (tangentAdjoint g (loopTangent x))
  exact ⟨x', by rw [hx', toConv_tangentAdjoint_mul]; rfl⟩

end HopfAlgebra
