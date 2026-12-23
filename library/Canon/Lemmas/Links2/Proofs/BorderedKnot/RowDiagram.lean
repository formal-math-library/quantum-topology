import Canon.BorderedKnot.KauffmanState
import Canon.Lemmas.BorderedKnot.StateSum.Follow

/-!
# Oriented row diagrams

The proof that the Kauffman states of a diagram compute the Alexander polynomial walks along
oriented row diagrams of links. Those with one component are the official marked diagrams of knots.

## Main result

* `Published2.Links.BorderedKnot.exists_markedSlicedDiagram_iff`: the comparison.
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot Diagram

/-- **Row diagrams.** A word with directions of its strands underlies an official marked diagram of
a knot exactly when it is an oriented row diagram in the sense of the proof and has one component.
-/
theorem exists_markedSlicedDiagram_iff (w : List (List Elementary)) (o : List (List Bool)) :
    (∃ D : MarkedSlicedDiagram, D.word = w ∧ D.dir = o) ↔
      StateSum.IsRowDiagram w o ∧ (Sliced.leaders w).length = 1 := by
  constructor
  · rintro ⟨D, rfl, rfl⟩
    refine ⟨⟨D.closed.1, D.closed.2, D.oriented, fun h => ?_⟩, D.oneComponent⟩
    have h1 := D.oneComponent
    rw [h] at h1
    exact absurd h1 (by decide)
  · rintro ⟨h, h1⟩
    exact ⟨⟨w, o, ⟨h.sliced, h.one_turn⟩, h.oriented, h1⟩, rfl, rfl⟩

end Published2.Links.BorderedKnot
