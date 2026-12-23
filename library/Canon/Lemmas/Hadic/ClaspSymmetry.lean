/-
The symmetry of the clasp element of a topological quasitriangular Hopf algebra.
-/
import Canon.Hadic.Core
import Canon.Lemmas.Hadic.DrinfeldGroupLike
import Canon.Lemmas.Hadic.Slice

/-!
# The symmetry of the clasp element

For a universal R-matrix `R` of a topological Hopf algebra with antipode `S`, the clasp element
`c = (S ⊗̂ id)(R₂₁ R)` satisfies `(id ⊗̂ S²)(c) = c₂₁`, since `(S ⊗̂ S)(R) = R` and `S` reverses
products: `Hadic.IsUniversalRMatrix.completionLinearMap_claspElement`.
-/

open PowerSeries TensorProduct

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}
  {R : completedTensor k A A}

/-- **The symmetry of the clasp element**: `(id ⊗̂ S²)(c) = c₂₁`. -/
theorem IsUniversalRMatrix.completionLinearMap_claspElement (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) :
    completionLinearMap k (TensorProduct.map LinearMap.id (S ∘ₗ S)) (claspElement k S R) =
      completedTensorComm k A A (claspElement k S R) := by
  have key : completionLinearMap k (TensorProduct.map LinearMap.id (S ∘ₗ S)) ∘ₗ
        completionLinearMap k (TensorProduct.map S LinearMap.id) =
      completionLinearMap k (TensorProduct.map LinearMap.id S) ∘ₗ
        completionLinearMap k (TensorProduct.map S S) :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, completionLinearMap_map_tmul,
        completionLinearMap_map_tmul, completionLinearMap_map_tmul, completionLinearMap_map_tmul]
      rfl
  have e1 := LinearMap.congr_fun key (completedTensorComm k A A R * R)
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    completionLinearMap_map_mul_of_map_mul k (h.map_mul k) (h.map_mul k),
    completionLinearMap_map_completedTensorComm, hR.completionLinearMap_map_antipode k h] at e1
  rw [claspElement, e1, ← completionLinearMap_map_completedTensorComm,
    map_mul (completedTensorComm k A A),
    completedTensorComm_completedTensorComm]

end Hadic
