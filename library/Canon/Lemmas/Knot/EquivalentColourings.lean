/-
Equivalent links in `ℝ³` have diagrams with equally many Fox colourings.
-/
import Canon.Diagram.FoxColouring
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureDiagram.FoxColouring
import Canon.Lemmas.Diagram.FoxColouringMoves
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Reidemeister.Assembly

/-!
# Fox colourings tell links apart

The number of Fox colourings of a diagram, for a fixed modulus, is unchanged by Reidemeister
moves; a code does not record the numbering of the components of a link; and by Reidemeister's
theorem two diagrams of one link are joined by Reidemeister moves.  So two links of `ℝ³` that
are equivalent, that is isotopic after a renumbering of the components, have diagrams with
equally many Fox colourings.

For closed braids the Fox colourings of the closure diagram are the vectors fixed by the Burau
matrix at `t = -1`, so two closed braids whose Burau matrices fix different numbers of vectors
over some `ℤ/p` are not equivalent.

## Main results

* `Knot.Link.Equivalent.numFoxColourings_eq`: diagrams of equivalent links have equally many Fox
  colourings modulo every `p`.
* `Braid.IsClosedBraid.numFoxColourings_eq_numFixed`: every diagram of a closed braid has as many
  Fox colourings modulo `p` as the Burau matrix of the braid at `t = -1` fixes vectors over
  `ℤ/p`.
* `Braid.IsClosedBraid.not_equivalent_of_numFixed_ne`: closed braids with different numbers of
  fixed vectors are not equivalent links.
-/

open scoped Manifold

namespace Knot

open Diagram

variable {k : ℕ} {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- **Diagrams of equivalent links have equally many Fox colourings**, modulo every `p`: the
links are isotopic after a renumbering of the components, a diagram does not see the numbering,
and two diagrams of one link differ by Reidemeister moves, which keep the number of Fox
colourings. -/
theorem Link.Equivalent.numFoxColourings_eq (h : L.Equivalent L') {P P' : PD}
    {o : P.Orientation} {o' : P'.Orientation} (hP : P.IsDiagramOf o L)
    (hP' : P'.IsDiagramOf o' L') (p : ℕ) : P.numFoxColourings p = P'.numFoxColourings p := by
  obtain ⟨σ, hσ⟩ := h
  exact (((hP.reindex σ).of_isotopic hσ).reidemeisterEquivalent hP').numFoxColourings_eq p

end Knot

namespace Braid

open Diagram

variable {k n n' : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- Every diagram of the closed braid of a word `w` has as many Fox colourings modulo `p` as
there are vectors over `ℤ/p` fixed by the Burau matrix at `t = -1` of the braid of `w`. -/
theorem IsClosedBraid.numFoxColourings_eq_numFixed (hL : IsClosedBraid w L) {P : PD}
    {o : P.Orientation} (hP : P.IsDiagramOf o L) (p : ℕ) :
    P.numFoxColourings p = Burau.numFixed p (BraidGroup.mk n (FreeGroup.mk w)) := by
  rw [← numFoxColourings_closureDiagram]
  exact (hP.reidemeisterEquivalent hL.isDiagramOf).numFoxColourings_eq p

/-- **Closed braids with different numbers of Fox colourings are not equivalent.**  If, for
some modulus `p`, the Burau matrices at `t = -1` of two braids fix different numbers of vectors
over `ℤ/p`, then no closed braid of the first is equivalent to a closed braid of the second,
whatever the numbers of strands of the two braids are. -/
theorem IsClosedBraid.not_equivalent_of_numFixed_ne (hL : IsClosedBraid w L)
    (hL' : IsClosedBraid w' L') {p : ℕ}
    (hne : Burau.numFixed p (BraidGroup.mk n (FreeGroup.mk w)) ≠
      Burau.numFixed p (BraidGroup.mk n' (FreeGroup.mk w'))) : ¬ L.Equivalent L' := fun h =>
  hne <| by
    rw [← hL.numFoxColourings_eq_numFixed hL.isDiagramOf p,
      ← hL'.numFoxColourings_eq_numFixed hL'.isDiagramOf p]
    exact h.numFoxColourings_eq hL.isDiagramOf hL'.isDiagramOf p

end Braid
