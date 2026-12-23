import Canon.Other.Proofs.Lemmas.LinearAlgebra.StateMinor
import Canon.Published2.CompoundMatrix.Basic

/-!
# The matrix of minors indexed by states

In the proofs on the coloured Alexander invariant the minors of a square matrix are indexed by
states, which mark every row and every column as empty or occupied.  Officially they are indexed by
the sets of the occupied rows and columns.

* `Published2.Links.StateMinor.stateMinor_eq`: the two matrices agree.
-/

namespace Published2.Links.StateMinor

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The occupied positions: the states correspond to the sets of positions. -/
noncomputable def occupiedEquiv (n : ℕ) : (Fin n → Fin 2) ≃ Finset (Fin n) :=
  Equiv.ofBijective Canon.occupied ⟨Canon.occupied_injective, fun s =>
    ⟨fun i => if i ∈ s then 1 else 0, by ext i; by_cases hi : i ∈ s <;> simp [hi]⟩⟩

/-- **The matrix of all minors** of a square matrix is the official direct sum of its compound
matrices, with the states as names for the sets of their occupied positions. -/
theorem stateMinor_eq (M : Matrix (Fin n) (Fin n) R) :
    Canon.stateMinor M =
      (CompoundMatrix.directSum M).submatrix (occupiedEquiv n) (occupiedEquiv n) := by
  ext g f
  change _ = dite _ _ _
  split_ifs with h
  · exact Canon.stateMinor_apply M h rfl
  · exact Canon.stateMinor_of_card_ne M h

end Published2.Links.StateMinor
