import Canon.Lemmas.Diagram.NumberedMoves
import Canon.Published.Diagram.NumberedReidemeister

/-!
# Reidemeister moves that keep the numbering of the curves, in two forms

The equivalence of plane diagrams by isotopies that keep the numbering of the curves and by
Reidemeister moves of given oriented forms is written in the library twice. The two relations are
the same.

## Main results

* `Published.Links.Diagram.numberedEquivalentWithin_iff`: the two relations agree.
-/

namespace Published.Links.Diagram

/-- The relation `Diagram.PlaneDiagram.NumberedEquivalentWithin` is the relation
`Published.Diagram.NumberedReidemeisterEquivalentWithin`, for every number of curves and every set
of oriented forms of the moves. -/
theorem numberedEquivalentWithin_iff {n : ℕ}
    {S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)}
    {D D' : _root_.Diagram.PlaneDiagram n} :
    D.NumberedEquivalentWithin S D' ↔
      Published.Diagram.NumberedReidemeisterEquivalentWithin S D D' :=
  Iff.rfl

end Published.Links.Diagram
