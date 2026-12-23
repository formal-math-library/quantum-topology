import Canon.Lemmas.Links.Proofs.CompactQuantumGroup.CoefficientCounit

/-!
# The counit of the coefficient algebra as a linear map

The counit of the coefficient algebra of a compact quantum group is defined by its values on the
coefficients of chosen representatives of the irreducible corepresentations, as the linear map
`QuantumHaar.coeffCounitLin`. It agrees with `Published.CompactQuantumGroup.counit`.

## Main results

* `Published.Links.CoefficientCounit.coeffCounitLin_eq`: the two linear maps agree.
-/

noncomputable section

open CStarAlgebra QuantumHaar StandardForms.CompactQuantumGroup

universe u

namespace Published.Links.CoefficientCounit

/-- **The counits agree as linear maps**: `QuantumHaar.coeffCounitLin` has the same values as
`Published.CompactQuantumGroup.counit`, under the isomorphism of the coefficient algebras that
leaves every element of `A` as it is. -/
theorem coeffCounitLin_eq {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
    {h : StrongDual ℂ A} (hh : IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1)
    (hd : Dense (goodSpan Δ : Set A)) (hΔ : IsCompactQuantumGroup Δ)
    (a : coeffAlgebra hh hl hd) :
    coeffCounitLin hh hl hd a =
      CompactQuantumGroup.counit hΔ (CoefficientAlgebra.equiv hh hl hd hΔ a) :=
  have := hΔ.nontrivial
  coeffCounit_eq hh hl hd hΔ a

end Published.Links.CoefficientCounit
