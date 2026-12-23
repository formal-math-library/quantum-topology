import Canon.Bridge.Proofs.Diagram.SlicedTrace
import Canon.Other.Proofs.Knot.Tangle.SlicedMove
import Canon.Other.Proofs.Lemmas.QuantumInvariant.DecorateExamples
import Canon.Topology.Knot.BottomTangle.UniversalInvariant

/-!
# The clasp as a bottom tangle diagram

The proofs on the universal invariant evaluate it on two arches that clasp one another, the diagram
`Canon.BeadCalculus.Examples.clasp` by slices with one event each.  The official diagram
`BottomTangleDiagram.cPlus` has the same two positive crossings and its two maxima in one row.  Read
as a diagram by slices it is the clasp of the proofs with its two maxima at exchanged heights.
-/

open Canon.SlicedTangle Diagram.Sliced

namespace Published2.Links.BottomTangle

/-- The rows of the official clasp draw a bottom tangle with two components. -/
theorem isBottomTangle_cPlus : IsBottomTangle BottomTangleDiagram.cPlus.slicedWord 2 := by
  decide

/-- The clasp of the proofs becomes the official one by a single move, which exchanges the heights
of the two maxima. -/
theorem clasp_step_cPlus :
    Step Move Canon.BeadCalculus.Examples.clasp.diagram isBottomTangle_cPlus.toDiagram.diagram :=
  ⟨[⟨[((), false)], .crossing ((), true) ((), false) true, [((), true)]⟩,
      ⟨[((), false)], .crossing ((), false) ((), true) true, [((), true)]⟩], [], _, _, [], [],
    Move.interchange (.cap ((), false)) (.cap ((), false)) [], rfl, by
      change toSlices (pointDir BottomTangleDiagram.cPlus.slicedWord 2)
        (wordPieces 0 BottomTangleDiagram.cPlus.slicedWord) = _
      rfl⟩

/-- The clasp of the proofs and the official one are isotopic as framed diagrams. -/
theorem clasp_equivalent_cPlus :
    Equivalent Canon.BeadCalculus.Examples.clasp.diagram isBottomTangle_cPlus.toDiagram.diagram :=
  .rel _ _ <| by
    obtain ⟨b, a, w, w', l, r, h, h'⟩ := clasp_step_cPlus
    exact ⟨b, a, w, w', l, r, Or.inl h, h'⟩

end Published2.Links.BottomTangle
