import Canon.Lemmas.Links.Proofs.CompactQuantumGroup.CoefficientAlgebra
import Canon.Published.CompactQuantumGroup.CounitAntipode

/-!
# The antipode of a compact quantum group, defined twice

The antipode of the coefficient algebra of a compact quantum group sends the coefficient `v_ij` of a
unitary corepresentation `v` to `v_ji*`.  `Published.CompactQuantumGroup.antipode` has this value on
the coefficients of every unitary corepresentation, and `QuantumHaar.coeffAntipode` is defined by it
on those of one representative of each class of irreducible ones.  The coefficient algebras are
compared in `Canon.Lemmas.Links.Proofs.CompactQuantumGroup.CoefficientAlgebra`.

## Main results

* `Published.Links.CoefficientAntipode.equiv_coeffAntipode`: the two antipodes are equal.
-/

noncomputable section

open CStarAlgebra QuantumHaar StandardForms.CompactQuantumGroup Published.CompactQuantumGroup

universe u

namespace Published.Links.CoefficientAntipode

open CoefficientAlgebra

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : StrongDual ℂ A}
  (hh : IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1)
  (hd : Dense (goodSpan Δ : Set A)) (hΔ : IsCompactQuantumGroup Δ)

/-- **The two antipodes are equal**: the isomorphism of the coefficient algebras, which leaves every
element as it is, carries `QuantumHaar.coeffAntipode` to
`Published.CompactQuantumGroup.antipode`. -/
theorem equiv_coeffAntipode (x : coeffAlgebra hh hl hd) :
    equiv hh hl hd hΔ (coeffAntipode hh hl hd x) = antipode hΔ (equiv hh hl hd hΔ x) := by
  let e := (equiv hh hl hd hΔ).toAlgEquiv.toLinearMap
  refine DFunLike.congr_fun ((coeffBasis hh hl hd).ext (f₁ := e ∘ₗ coeffAntipode hh hl hd)
    (f₂ := antipode hΔ ∘ₗ e) fun p => ?_) x
  change equiv hh hl hd hΔ (coeffAntipode hh hl hd (coeffBasis hh hl hd p)) =
    antipode hΔ (equiv hh hl hd hΔ (coeffBasis hh hl hd p))
  rw [coeffAntipode, Module.Basis.constr_basis, map_star, coeffBasis_apply, equiv_coeffElem,
    equiv_coeffElem, antipode_coefficient]

end Published.Links.CoefficientAntipode
