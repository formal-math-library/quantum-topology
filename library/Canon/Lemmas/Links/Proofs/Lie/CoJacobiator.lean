import Canon.Lemmas.Quantization.QuasitriangularBialgebra
import Canon.Published.Lie.CoJacobiator
import Mathlib.Algebra.Lie.OfAssociative

/-!
# The co-Jacobi expression in its Leibniz form

The co-Jacobi expression of a linear map `δ` from a module `L` to `L ⊗ L` is written in two ways:
`Published.Lie.coJacobiator` is the sum of three cyclic permutations, and
`LieAlgebra.coJacobiDefect`, at the values of `δ`, is the difference of the two sides of the
co-Jacobi identity in its Leibniz form. For antisymmetric maps, which is the case of a cobracket,
the two agree up to the sign. For other maps they do not.

## Main results

* `Published.Links.CoJacobiator.coJacobiDefect_comp`: the two expressions of an antisymmetric map
  agree up to the sign.
* `Published.Links.CoJacobiator.exists_coJacobiDefect_ne_zero`: a symmetric map for which only one
  of them is zero.
-/

open TensorProduct Published.Lie LieAlgebra

namespace Published.Links.CoJacobiator

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Let `δ` be an antisymmetric map and let `v` be an antisymmetric tensor. The value of
`LieAlgebra.coJacobiDefect` at `v` is minus the sum of the cyclic permutations of `(δ ⊗ id) v`. -/
theorem coJacobiDefect_apply {δ : L →ₗ[R] L ⊗[R] L}
    (hδ : (TensorProduct.comm R L L).toLinearMap ∘ₗ δ = -δ) {v : L ⊗[R] L}
    (hv : TensorProduct.comm R L L v = -v) :
    (TensorProduct.assoc R L L L).symm (coJacobiDefect δ v) =
      -(δ.rTensor L v + cyclicPerm (δ.rTensor L v) + cyclicPerm (cyclicPerm (δ.rTensor L v))) := by
  have h1 : (TensorProduct.assoc R L L L).symm (δ.lTensor L v) = -cyclicPerm (δ.rTensor L v) := by
    have h2 : (TensorProduct.assoc R L L L).symm.toLinearMap ∘ₗ δ.lTensor L ∘ₗ
        (TensorProduct.comm R L L).toLinearMap = cyclicPerm ∘ₗ δ.rTensor L := by
      ext a b
      simp [cyclicPerm]
    have h3 := LinearMap.congr_fun h2 v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hv, map_neg] at h3
    rw [← h3, neg_neg]
  have h2 : (TensorProduct.comm R L L).toLinearMap.rTensor L (cyclicPerm (δ.rTensor L v)) =
      -cyclicPerm (cyclicPerm (δ.rTensor L v)) := by
    have h3 : (TensorProduct.comm R L L).toLinearMap.rTensor L ∘ₗ cyclicPerm =
        cyclicPerm ∘ₗ cyclicPerm ∘ₗ (TensorProduct.comm R L L).toLinearMap.rTensor L := by
      ext a b c
      simp [cyclicPerm]
    have h4 : (TensorProduct.comm R L L).toLinearMap.rTensor L ∘ₗ δ.rTensor L = -δ.rTensor L := by
      rw [← LinearMap.rTensor_comp, hδ, LinearMap.rTensor_neg]
    have h5 := LinearMap.congr_fun h3 (δ.rTensor L v)
    have h6 := LinearMap.congr_fun h4 v
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h5 h6
    rw [h5, h6, map_neg, map_neg]
  simp only [coJacobiDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    map_sub, LinearEquiv.symm_apply_apply, h1, h2, map_neg]
  abel

/-- **The co-Jacobi expression.** For an antisymmetric map `δ`, the expression
`LieAlgebra.coJacobiDefect` at the values of `δ` is minus `Published.Lie.coJacobiator`. In
particular the two vanish for the same antisymmetric maps. -/
theorem coJacobiDefect_comp {δ : L →ₗ[R] L ⊗[R] L}
    (hδ : (TensorProduct.comm R L L).toLinearMap ∘ₗ δ = -δ) :
    coJacobiDefect δ ∘ₗ δ = -((TensorProduct.assoc R L L L).toLinearMap ∘ₗ coJacobiator δ) := by
  refine LinearMap.ext fun x => (TensorProduct.assoc R L L L).symm.injective ?_
  refine (coJacobiDefect_apply hδ (LinearMap.congr_fun hδ x)).trans ?_
  simp [coJacobiator]

/-- An antisymmetric map satisfies the co-Jacobi identity in one form exactly when it does in the
other. -/
theorem coJacobiDefect_comp_eq_zero_iff {δ : L →ₗ[R] L ⊗[R] L}
    (hδ : (TensorProduct.comm R L L).toLinearMap ∘ₗ δ = -δ) :
    coJacobiDefect δ ∘ₗ δ = 0 ↔ coJacobiator δ = 0 := by
  rw [coJacobiDefect_comp hδ, neg_eq_zero]
  refine ⟨fun h => LinearMap.ext fun x => (TensorProduct.assoc R L L L).injective ?_, fun h => ?_⟩
  · exact (LinearMap.congr_fun h x).trans (map_zero _).symm
  · rw [h, LinearMap.comp_zero]

attribute [local instance] LieRing.ofAssociativeRing in
/-- For the symmetric map `1 ↦ 1 ⊗ 1` over the field with three elements
`Published.Lie.coJacobiator` is zero and `LieAlgebra.coJacobiDefect` is not. -/
theorem exists_coJacobiDefect_ne_zero : ∃ δ : ZMod 3 →ₗ[ZMod 3] ZMod 3 ⊗[ZMod 3] ZMod 3,
    coJacobiator δ = 0 ∧ coJacobiDefect (R := ZMod 3) (L := ZMod 3) δ ∘ₗ δ ≠ 0 := by
  refine ⟨LinearMap.toSpanSingleton (ZMod 3) _ (1 ⊗ₜ 1), LinearMap.ext_ring ?_, fun h => ?_⟩
  · have h1 : (3 : ZMod 3) = 0 := rfl
    have h2 : (1 ⊗ₜ 1 ⊗ₜ 1 : ZMod 3 ⊗[ZMod 3] ZMod 3 ⊗[ZMod 3] ZMod 3) + 1 ⊗ₜ 1 ⊗ₜ 1 +
        1 ⊗ₜ 1 ⊗ₜ 1 = (3 : ZMod 3) • 1 ⊗ₜ 1 ⊗ₜ 1 := by module
    simp [coJacobiator, cyclicPerm, h2, h1]
  · have h1 := LinearMap.congr_fun h 1
    simp [coJacobiDefect] at h1

end Published.Links.CoJacobiator
