import Canon.Lemmas.Links.Proofs.CompactQuantumGroup.CoefficientAlgebra
import Canon.Published.CompactQuantumGroup.Comultiplication

/-!
# The comultiplication of the coefficient algebra, defined twice

`Published.CompactQuantumGroup.comul` is the restriction of the comultiplication of a compact
quantum group to its coefficient algebra, and `QuantumHaar.coeffComul` is defined by its values on
the coefficients of chosen representatives of the irreducible corepresentations. The two agree under
the isomorphism of the two coefficient algebras, and so do the inclusions
`Published.CompactQuantumGroup.tensorInclusion` and `QuantumHaar.coeffTensor` of the algebraic
tensor squares in the minimal tensor square.

## Main definitions

* `Published.Links.Comultiplication.tensorEquiv`: the isomorphism of the tensor squares.

## Main results

* `Published.Links.Comultiplication.tensorInclusion_tensorEquiv`: the inclusions agree.
* `Published.Links.Comultiplication.comul_equiv`: the comultiplications agree.
-/

noncomputable section

open scoped TensorProduct
open CStarAlgebra CStarMinTensor QuantumHaar StandardForms.CompactQuantumGroup
open Published.CompactQuantumGroup Published.Links.CoefficientAlgebra

universe u

namespace Published.Links.Comultiplication

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
  {h : StrongDual ℂ A} (hh : IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1)
  (hd : Dense (goodSpan Δ : Set A)) (hΔ : IsCompactQuantumGroup Δ)

/-- The isomorphism of the tensor squares of the two coefficient algebras. -/
def tensorEquiv : coeffAlgebra hh hl hd ⊗[ℂ] coeffAlgebra hh hl hd ≃⋆ₐ[ℂ]
    coefficientAlgebra hΔ ⊗[ℂ] coefficientAlgebra hΔ :=
  .ofAlgEquiv (Algebra.TensorProduct.congr (equiv hh hl hd hΔ).toAlgEquiv
    (equiv hh hl hd hΔ).toAlgEquiv) fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add x y hx hy => rw [star_add, map_add, map_add, hx, hy, star_add]

/-- **The inclusions of the tensor squares agree**: `QuantumHaar.coeffTensor` is
`Published.CompactQuantumGroup.tensorInclusion` under the isomorphism of the coefficient
algebras. -/
theorem tensorInclusion_tensorEquiv (x : coeffAlgebra hh hl hd ⊗[ℂ] coeffAlgebra hh hl hd) :
    tensorInclusion hΔ (tensorEquiv hh hl hd hΔ x) = coeffTensor hh hl hd x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- **The comultiplications agree**: under the isomorphism of the coefficient algebras
`QuantumHaar.coeffComul` is `Published.CompactQuantumGroup.comul`. -/
theorem comul_equiv (a : coeffAlgebra hh hl hd) :
    comul hΔ (equiv hh hl hd hΔ a) = tensorEquiv hh hl hd hΔ (coeffComul hh hl hd a) := by
  refine tensorInclusion_injective hΔ ?_
  rw [tensorInclusion_comul, tensorInclusion_tensorEquiv]
  exact (coeffTensor_comulLin hh hl hd a).symm

/-- The linear map `QuantumHaar.coeffComulLin` is `Published.CompactQuantumGroup.comul` under the
isomorphism of the coefficient algebras. -/
theorem comul_equiv_eq_coeffComulLin (a : coeffAlgebra hh hl hd) :
    comul hΔ (equiv hh hl hd hΔ a) = tensorEquiv hh hl hd hΔ (coeffComulLin hh hl hd a) :=
  comul_equiv hh hl hd hΔ a

end Published.Links.Comultiplication

end
