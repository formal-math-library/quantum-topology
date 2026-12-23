/-
The tensor product with a Koszul factorization of rank one as a tensor product of factorizations.
-/
import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization
import Canon.Published3.MatrixFactorization.KoszulTensor
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tensor products with a Koszul factorization of rank one

The factorization `Published3.Factorization.koszulTensor`, made of two copies of `M`, is the tensor
product of the factorizations `{a, b}` and `M`.

## Main definitions

* `Published3.Factorization.isoOfEquiv`: an isomorphism of factorizations from linear isomorphisms.
* `Published3.Factorization.koszulTensorIso`: the isomorphism with the tensor product.
-/

universe v u

open CategoryTheory TensorProduct

namespace Published3.Factorization

variable {R : Type u} [CommRing R] {w w' : R}

/-- Linear isomorphisms that commute with the differentials form an isomorphism. -/
def isoOfEquiv {M N : Duplex.{v} R w} (e₀ : M.X₀ ≃ₗ[R] N.X₀) (e₁ : M.X₁ ≃ₗ[R] N.X₁)
    (h₀ : ∀ x, e₁ (M.d₀ x) = N.d₀ (e₀ x)) (h₁ : ∀ x, e₀ (M.d₁ x) = N.d₁ (e₁ x)) : M ≅ N where
  hom := ⟨e₀, e₁, LinearMap.ext h₀, LinearMap.ext h₁⟩
  inv := ⟨e₀.symm, e₁.symm,
    LinearMap.ext fun x => e₁.symm_apply_eq.2 (by simp [h₀]),
    LinearMap.ext fun x => e₀.symm_apply_eq.2 (by simp [h₁])⟩
  hom_inv_id := Duplex.Hom.ext (LinearMap.ext e₀.symm_apply_apply)
    (LinearMap.ext e₁.symm_apply_apply)
  inv_hom_id := Duplex.Hom.ext (LinearMap.ext e₀.apply_symm_apply)
    (LinearMap.ext e₁.apply_symm_apply)

/-- The isomorphism of `{a, b} ⊗ M` with the tensor product of `{a, b}` and `M`. -/
def koszulTensorIso (a b : R) (hw : a * b + w = w') (M : Duplex.{u} R w) :
    koszulTensor a b hw M ≅ Duplex.tensorProduct (Duplex.rankOne a b rfl) M hw :=
  isoOfEquiv ((TensorProduct.lid R M.X₀).symm.prodCongr (TensorProduct.lid R M.X₁).symm)
    ((TensorProduct.lid R M.X₁).symm.prodCongr (TensorProduct.lid R M.X₀).symm)
    (fun (x : M.X₀ × M.X₁) => Prod.ext
      (show 1 ⊗ₜ[R] (M.d₀ x.1 + b • x.2) = map .id M.d₀ (1 ⊗ₜ[R] x.1) +
        map (b • .id : R →ₗ[R] R) .id (1 ⊗ₜ[R] x.2) by simp [tmul_add, smul_tmul'])
      (show 1 ⊗ₜ[R] (a • x.1 + -M.d₁ x.2) = map (a • .id : R →ₗ[R] R) .id (1 ⊗ₜ[R] x.1) +
        -map .id M.d₁ (1 ⊗ₜ[R] x.2) by simp [tmul_add, smul_tmul', tmul_neg]))
    fun (x : M.X₁ × M.X₀) => Prod.ext
      (show 1 ⊗ₜ[R] (M.d₁ x.1 + b • x.2) = map .id M.d₁ (1 ⊗ₜ[R] x.1) +
        map (b • .id : R →ₗ[R] R) .id (1 ⊗ₜ[R] x.2) by simp [tmul_add, smul_tmul'])
      (show 1 ⊗ₜ[R] (a • x.1 + -M.d₀ x.2) = map (a • .id : R →ₗ[R] R) .id (1 ⊗ₜ[R] x.1) +
        -map .id M.d₀ (1 ⊗ₜ[R] x.2) by simp [tmul_add, smul_tmul', tmul_neg])

end Published3.Factorization
