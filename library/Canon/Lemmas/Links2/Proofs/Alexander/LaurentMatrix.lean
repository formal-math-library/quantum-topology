/-
The matrix of the Fox derivatives over the Laurent polynomials and the Alexander matrix.
-/
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.FoxCalculus

/-!
# The Alexander matrix over the Laurent polynomials

The proofs read the Fox derivatives of the relators `r i` of a group presentation along a
homomorphism `ψ` from the free group to the infinite cyclic group.  The official Alexander matrix
`Alexander.matrix r` has its entries in the integral group ring of the abelianised presented group.
The homomorphism `ψ` factors through this group exactly if it is trivial on the relators, and then
the matrix of the proofs is the image of the official one under the ring homomorphism that `ψ`
induces.

## Main statements

* `Published2.Links.Alexander.laurentMatrix_comp`: the matrix for a homomorphism of the abelianised
  presented group.
* `Published2.Links.Alexander.existsUnique_laurentMatrix_eq`: the same for a homomorphism of the
  free group that is trivial on the relators.
-/

namespace Published2.Links.Alexander

open FurtherProofs.RationalSurgery.Alexander (laurentMatrix)

variable {α ι : Type*} [DecidableEq α] (r : ι → FreeGroup α)

/-- For a homomorphism `χ` from the abelianised presented group to the infinite cyclic group, the
matrix of the proofs is the image of the official Alexander matrix under the ring homomorphism
`ℤ[G^ab] → ℤ[t, t⁻¹]` with `g ↦ t ^ χ g`. -/
theorem laurentMatrix_comp (χ : Abelianization (PresentedGroup (Set.range r)) →* Multiplicative ℤ) :
    laurentMatrix r (χ.comp (Abelianization.of.comp (PresentedGroup.mk (Set.range r)))) =
      (_root_.Alexander.matrix r).map (MonoidAlgebra.lift ℤ (LaurentPolynomial ℤ) _
        ((AddMonoidAlgebra.of ℤ ℤ).comp χ)) :=
  (_root_.Alexander.map_lift_matrix r χ).symm

/-- **The matrix of the proofs and the official Alexander matrix.**  A homomorphism `ψ` from the
free group to the infinite cyclic group that is trivial on the relators is induced by one
homomorphism `χ` of the abelianised presented group, and the matrix of the proofs for `ψ` is the
image of the official matrix under the ring homomorphism with `g ↦ t ^ χ g`. -/
theorem existsUnique_laurentMatrix_eq (ψ : FreeGroup α →* Multiplicative ℤ)
    (h : ∀ i, ψ (r i) = 1) :
    ∃! χ : Abelianization (PresentedGroup (Set.range r)) →* Multiplicative ℤ,
      (∀ a, χ (Abelianization.of (PresentedGroup.of a)) = ψ (FreeGroup.of a)) ∧
      laurentMatrix r ψ = (_root_.Alexander.matrix r).map (MonoidAlgebra.lift ℤ
        (LaurentPolynomial ℤ) _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ)) := by
  obtain ⟨χ, rfl⟩ := _root_.Alexander.exists_comp_abelianization_mk_eq r ψ h
  refine ⟨χ, ⟨fun a => rfl, laurentMatrix_comp r χ⟩, fun χ' h' => ?_⟩
  ext a
  exact h'.1 a

end Published2.Links.Alexander
