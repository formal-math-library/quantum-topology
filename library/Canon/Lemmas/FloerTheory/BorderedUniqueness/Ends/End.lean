/-
Morphisms with chord-free equivalences.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.BothDirections

/-!
# Chord-free equivalences of structures

A morphism from `N` to `X` may be without chords an equivalence from `N` onto the generators of
`X` in the idempotents of `N`.  Two such morphisms, one each way, make `N` and `X` homotopy
equivalent.

## Main definitions

* `FloerTheory.BorderedUniqueness.HasChordFreeEquivalence`: morphisms with this property.

## Main results

* `FloerTheory.BorderedUniqueness.HasChordFreeEquivalence.isHomotopyEquivalent`: both ways.
-/

open BorderedFloer BorderedFloer.CurveClassification Set

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- Some morphism from `N` to `X` is without chords an equivalence from `N` onto the generators
of `X` in the idempotents of `N`. -/
def HasChordFreeEquivalence {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G']
    [DecidableEq G'] (N : TypeD G) (X : TypeD G') : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (σ : Y → G') (c : Matrix G G' TorusAlgebra),
    Function.Injective σ ∧ (∀ y', (∃ x, N.idem x = X.idem y') → y' ∈ range σ) ∧
      (∀ y, ∃ x, N.idem x = X.idem (σ y)) ∧ N.IsCompatible X c ∧ N.δ * c = c * X.δ ∧
      IsMatrixEquivalence N.idem (unitMatrix N.idem N.δ) (X.idem ∘ σ)
        ((unitMatrix X.idem X.δ).submatrix σ σ) (unitMatrixOn σ c N.idem)

/-- **Morphisms both ways.** -/
theorem HasChordFreeEquivalence.isHomotopyEquivalent {G G' : Type*} [Fintype G] [DecidableEq G]
    [Fintype G'] [DecidableEq G'] {N : TypeD G} {X : TypeD G'}
    (h : HasChordFreeEquivalence N X) (h' : HasChordFreeEquivalence X N) :
    N.IsHomotopyEquivalent X := by
  obtain ⟨Y, iY, dY, σ, c, hσ, hrange, hσ', hc, hcyc, hM⟩ := h
  obtain ⟨Y', iY', dY', τ, c', -, -, -, -, -, hM'⟩ := h'
  exact isHomotopyEquivalent_of_both hc hcyc hrange hσ' hσ hM hM'

end FloerTheory.BorderedUniqueness

end
