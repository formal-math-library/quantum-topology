import Canon.Lemmas.Links.Proofs.CompactQuantumGroup.CoefficientAlgebra
import Canon.Published.CompactQuantumGroup.Comultiplication

/-!
# The comultiplication of the coefficient algebra as a linear map

The coefficient algebra of a compact quantum group `(A, Δ)` has two versions, with the isomorphism
`Published.Links.CoefficientAlgebra.equiv`. The comultiplication `QuantumHaar.coeffComulLin` is the
linear map with the values `u_ij ↦ ∑ k, u_ik ⊗ u_kj` on a basis of matrix coefficients. The
comultiplication `Published.CompactQuantumGroup.comul` is the restriction of `Δ`. The isomorphism
carries one to the other.
-/

noncomputable section

open scoped TensorProduct
open CStarAlgebra CStarMinTensor QuantumHaar StandardForms.CompactQuantumGroup
open Published.CompactQuantumGroup Published.Links.CoefficientAlgebra

universe u

namespace Published.Links.ComultiplicationLinear

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : StrongDual ℂ A}
  (hh : IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1)
  (hd : Dense (goodSpan Δ : Set A)) (hΔ : IsCompactQuantumGroup Δ)

/-- The isomorphism of the two coefficient algebras as a linear equivalence. -/
def linearEquiv : coeffAlgebra hh hl hd ≃ₗ[ℂ] coefficientAlgebra hΔ :=
  (equiv hh hl hd hΔ).toAlgEquiv.toLinearEquiv

/-- The tensor square of the isomorphism respects the inclusions in `A ⊗ A`. -/
theorem tensorInclusion_congr (z : coeffAlgebra hh hl hd ⊗[ℂ] coeffAlgebra hh hl hd) :
    tensorInclusion hΔ (TensorProduct.congr (linearEquiv hh hl hd hΔ) (linearEquiv hh hl hd hΔ) z) =
      coeffTensor hh hl hd z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- **The comultiplications agree.** The isomorphism of the two coefficient algebras carries the
linear map `QuantumHaar.coeffComulLin` to `Published.CompactQuantumGroup.comul`. -/
theorem congr_coeffComulLin (x : coeffAlgebra hh hl hd) :
    TensorProduct.congr (linearEquiv hh hl hd hΔ) (linearEquiv hh hl hd hΔ)
        (coeffComulLin hh hl hd x) =
      comul hΔ (linearEquiv hh hl hd hΔ x) := by
  refine tensorInclusion_injective hΔ ?_
  rw [tensorInclusion_congr, coeffTensor_comulLin, tensorInclusion_comul]
  rfl

end Published.Links.ComultiplicationLinear

end
