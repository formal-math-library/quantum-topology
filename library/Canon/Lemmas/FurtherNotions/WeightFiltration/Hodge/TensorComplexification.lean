/-
The complexification of a real vector space is its extension of scalars.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.ComplexLevels
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The complexification as a tensor product

The pairs `u + i v` of vectors of a real vector space `M` are Mathlib's extension of scalars
`ℂ ⊗ M`, in a way that is natural in `M` and takes one conjugation to the other.

## Main definitions

* `FurtherNotions.WeightFiltration.TensorComplexification.tensorEquiv M`: the isomorphism
  `ℂ ⊗ M ≃ Complexification M` that takes `z ⊗ x` to `z x`.
-/

open FurtherNotions.WeightFiltration.Complexification

open scoped TensorProduct

namespace FurtherNotions.WeightFiltration.TensorComplexification

universe u v

variable (M : Type u) {N : Type v} [AddCommGroup M] [AddCommGroup N] [Module ℝ M] [Module ℝ N]

/-- The inclusion `x ↦ 1 ⊗ x` of a real vector space in its extension of scalars. -/
noncomputable def toTensor : M →ₛₗ[Complex.ofRealHom] ℂ ⊗[ℝ] M where
  toFun x := 1 ⊗ₜ x
  map_add' := TensorProduct.tmul_add 1
  map_smul' r x := by
    rw [TensorProduct.tmul_smul]
    rfl

/-- The complexification is the extension of scalars: `z ⊗ x` stands for `z x`. -/
noncomputable def tensorEquiv : ℂ ⊗[ℝ] M ≃ₗ[ℂ] Complexification M :=
  .ofLinearMap
    (LinearMap.liftBaseChange ℂ
      { toFun := ofReal M
        map_add' := map_add _
        map_smul' := fun r x => LinearMap.map_smulₛₗ (ofReal M) r x })
    (lift (toTensor M))
    (by
      refine LinearMap.ext fun x => Eq.trans ?_ (ofReal_add x.1 x.2)
      simp [lift, toTensor])
    (by
      ext x
      change lift (toTensor M) ((1 : ℂ) • ofReal M x) = toTensor M x
      rw [one_smul]
      change toTensor M x + Complex.I • toTensor M 0 = toTensor M x
      rw [map_zero, smul_zero, add_zero])

variable {M}

/-- The isomorphism takes `z ⊗ x` to `z x`. -/
@[simp] theorem tensorEquiv_tmul (z : ℂ) (x : M) : tensorEquiv M (z ⊗ₜ x) = z • ofReal M x :=
  LinearMap.liftBaseChange_tmul ..

/-- The inverse takes `u + i v` to `1 ⊗ u + i ⊗ v`. -/
theorem tensorEquiv_symm_apply (x : Complexification M) :
    (tensorEquiv M).symm x = 1 ⊗ₜ x.1 + Complex.I ⊗ₜ x.2 := by
  change (1 : ℂ) ⊗ₜ[ℝ] x.1 + Complex.I • (1 : ℂ) ⊗ₜ[ℝ] x.2 = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The isomorphism is natural: the complexification of a map is its extension of scalars. -/
theorem tensorEquiv_baseChange (f : M →ₗ[ℝ] N) (x : ℂ ⊗[ℝ] M) :
    tensorEquiv N (f.baseChange ℂ x) = map f (tensorEquiv M x) := by
  induction x with
  | zero => simp
  | tmul z x =>
    rw [LinearMap.baseChange_tmul, tensorEquiv_tmul, tensorEquiv_tmul, map_smul]
    exact congrArg (z • ·) (Prod.ext rfl (map_zero f).symm)
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The isomorphism takes the conjugation of the first factor to the conjugation of the pairs. -/
theorem conj_tensorEquiv_tmul (z : ℂ) (x : M) :
    conj M (tensorEquiv M (z ⊗ₜ x)) = tensorEquiv M (starRingEnd ℂ z ⊗ₜ x) := by
  rw [tensorEquiv_tmul, tensorEquiv_tmul, LinearMap.map_smulₛₗ]
  exact congrArg (starRingEnd ℂ z • ·) (Prod.ext rfl neg_zero)

end FurtherNotions.WeightFiltration.TensorComplexification
