import Canon.Bridge.Proofs.Diagram.SlicedTrace
import Canon.Other.Proofs.Knot.Tangle.SlicedMove
import Canon.Other.Proofs.Lemmas.Knot.BottomTangleExamples
import Canon.Topology.Knot.BottomTangle.UniversalInvariant

/-!
# The clasp as a bottom tangle

`Canon.BottomTangleExamples.clasp` and the official diagram `BottomTangleDiagram.cPlus` both draw
two arches that clasp one another. The first is a word of slices with one event each. The second is
a list of rows; read from the bottom up and from the right to the left, with every component
directed from its right end point to its left one, it is a word of slices as well
(`Diagram.Sliced.IsBottomTangle.sliced`).

## Main results

* `Published3.Links.slices_clasp_eq`: the two words are the same except for the order of the two
  maxima.
* `Published3.Links.clasp_equivalent_cPlus`: the two diagrams are isotopic.
-/

noncomputable section

open Canon.SlicedTangle Diagram.Sliced

namespace Published3.Links

/-- The official clasp is a bottom tangle with two components. -/
theorem isBottomTangle_cPlus : IsBottomTangle BottomTangleDiagram.cPlus.slicedWord 2 := by
  decide +kernel

/-- **The clasps agree**: the two words have the same crossings, with the same directions and the
same strands on top, and then the same two maxima, which they meet in different orders. -/
theorem slices_clasp_eq :
    ∃ (w : List (Slice Unit (NoCoupon Unit))) (a : Generator Unit (NoCoupon Unit)),
      Canon.BottomTangleExamples.clasp.slices = w ++ [⟨[], a, a.src⟩, ⟨[], a, []⟩] ∧
        isBottomTangle_cPlus.sliced.slices = w ++ [⟨a.src, a, []⟩, ⟨[], a, []⟩] :=
  ⟨[⟨[((), false)], .crossing ((), true) ((), false) true, [((), true)]⟩,
    ⟨[((), false)], .crossing ((), false) ((), true) true, [((), true)]⟩], .cap ((), false),
    rfl, rfl⟩

/-- **The clasps agree**: the two diagrams are isotopic as framed diagrams of directed tangles. -/
theorem clasp_equivalent_cPlus :
    Canon.BottomTangleExamples.clasp.Equivalent isBottomTangle_cPlus.sliced :=
  .rel _ _ ⟨[⟨[((), false)], .crossing ((), true) ((), false) true, [((), true)]⟩,
    ⟨[((), false)], .crossing ((), false) ((), true) true, [((), true)]⟩], [], _, _, [], [],
    .inl (.interchange (.cap ((), false)) (.cap ((), false)) []), rfl, rfl⟩

end Published3.Links
