import Canon.Lemmas.Jacobi.ConwayState
import Canon.Lemmas.Perm.SingleCycle

/-!
# The state sum of a chord diagram

A chord diagram, as a closed diagram, has no trivalent vertices, hence exactly one state, of
sign `1`; its half-edges are the places of a Gauss word and the boundary walk of its ribbon graph
is the permutation that smooths all the chords. So the state sum is `1` if the smoothing leaves
one circle and `0` otherwise.

## Main results

* `Jacobi.ribbonFace_chordTangle_inr`: the boundary walk of the closed diagram of a Gauss word is
  the smoothing permutation of the word.
* `Jacobi.conwayState_chordTangle`: the state sum of the closed diagram of a Gauss word.
-/

namespace Jacobi

/-- The boundary walk of the closed diagram of a Gauss word sends a place of the word to its
image under the permutation that smooths all the chords. -/
theorem ribbonFace_chordTangle_inr (w : List ℕ) (h : ∀ a ∈ w, w.count a = 2)
    (s : (chordTangle w h).V → Bool) (i : Fin w.length) :
    (chordTangle w h).ribbonFace s (Sum.inr i) = Sum.inr (smoothingPerm w h i) :=
  rfl

/-- The state sum of the closed diagram of a Gauss word is `1` if smoothing all the chords
leaves one circle, and `0` otherwise. -/
theorem conwayState_chordTangle (w : List ℕ) (h : ∀ a ∈ w, w.count a = 2) :
    (chordTangle w h).conwayState
      = if ∀ x y, (smoothingPerm w h).SameCycle x y then 1 else 0 := by
  have key : ∀ s : (chordTangle w h).V → Bool,
      (∀ x y, ((chordTangle w h).ribbonFace s).SameCycle x y) ↔
        ∀ x y, (smoothingPerm w h).SameCycle x y := fun s =>
    Equiv.Perm.forall_sameCycle_iff_of_first_return (smoothingPerm w h)
      ((chordTangle w h).ribbonFace s) Sum.inr Sum.inr_injective
      (fun i => ⟨1, one_pos, ribbonFace_chordTangle_inr w h s i,
        fun j h0 h1 => absurd h1 (by omega)⟩)
      (by
        rintro (⟨v, _⟩ | i)
        · exact Fin.elim0 v
        · exact ⟨i, Equiv.Perm.SameCycle.refl _ _⟩)
  have : IsEmpty (chordTangle w h).V := inferInstanceAs (IsEmpty (Fin 0))
  rw [TangleDiagram.conwayState, Fintype.sum_unique]
  simp only [key, TangleDiagram.stateSign, Finset.univ_eq_empty, Finset.prod_empty]

end Jacobi
