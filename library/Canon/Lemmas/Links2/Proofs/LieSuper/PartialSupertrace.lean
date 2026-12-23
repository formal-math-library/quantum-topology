import Canon.Lemmas.LieSuper.Ladder.GlTensor
import Canon.Lemmas.LieSuper.Supertrace
import Canon.Published2.SuperLinear.PartialSupertrace
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# The partial supertrace in coordinates

The proofs on the general linear Lie superalgebra of a super vector space `V` write the operators on
`V ⊗ V` as coefficients with four indices in a homogeneous basis.  In these coordinates
`LieSuper.GlTensor.trL` is the official partial supertrace over the first factor.

## Main results

* `Published2.Links.PartialSupertrace.toMatrix_partialSupertrace`
-/

open scoped TensorProduct

namespace Published2.Links.PartialSupertrace

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
  [Module.Finite R V] {part : ZMod 2 → Submodule R V} (h : IsCompl (part 0) (part 1))

/-- The official partial supertrace of `f ⊗ g` is the supertrace of `f` times `g`. -/
theorem partialSupertrace_map (f g : Module.End R V) :
    SuperLinear.partialSupertrace part h V (TensorProduct.map f g) =
      LieSuper.supertrace part h f • g := by
  have hmap : (TensorProduct.comm R V V).conj
      ((LieSuper.parityOperator part h).rTensor V * TensorProduct.map f g) =
      homTensorHomEquiv R V V V V (g ⊗ₜ (LieSuper.parityOperator part h * f)) := by
    rw [homTensorHomEquiv_apply, TensorProduct.homTensorHomMap_apply]
    exact TensorProduct.ext' fun w v => by simp [LinearEquiv.conj_apply]
  rw [SuperLinear.partialSupertrace, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearEquiv.coe_coe, hmap]
  simp only [LinearMap.partialTrace, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  rfl

/-- **Partial supertraces agree.**  Write an operator on `V ⊗ V` as coefficients with four indices,
the coefficients of `f ⊗ g` being the products of those of `f` and `g` in a homogeneous basis.  Then
the partial supertrace of the proofs is the matrix of the official one. -/
theorem toMatrix_partialSupertrace {I : Type*} [Fintype I] [DecidableEq I] (b : Module.Basis I R V)
    {p : I → ZMod 2} (hb : ∀ a, b a ∈ part (p a)) (F : Module.End R (V ⊗[R] V)) :
    LinearMap.toMatrix b b (SuperLinear.partialSupertrace part h V F) =
      LieSuper.GlTensor.trL p fun i j k l =>
        LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) F (i, k) (j, l) := by
  obtain ⟨F, rfl⟩ := (homTensorHomEquiv R V V V V).surjective F
  ext k l
  induction F using TensorProduct.induction_on with
  | zero => simp [LieSuper.GlTensor.trL]
  | add F G hF hG =>
    simp only [map_add, Matrix.add_apply, hF, hG, mul_add, Finset.sum_add_distrib,
      LieSuper.GlTensor.trL]
  | tmul f g =>
    rw [homTensorHomEquiv_apply, TensorProduct.homTensorHomMap_apply, partialSupertrace_map,
      LieSuper.supertrace_eq_matrix_supertrace part h b p hb, map_smul,
      ← LieSuper.GlTensor.trL_pureTen, TensorProduct.toMatrix_map]
    rfl

end Published2.Links.PartialSupertrace
