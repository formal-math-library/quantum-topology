import Canon.BorderedKnot.KauffmanState
import Canon.Diagram.StripTangle

/-!
# Rows replaced in a marked sliced diagram

## Main definition

* `Published2.BridgeMove.IsReplacement M M' B D D'`: the marked diagram `D'` is obtained from `D` by
  drawing the rows `M'` in the place of the rows `M`, which stand above the rows `B`.
-/

namespace Published2.BridgeMove

open Diagram BorderedKnot

/-- The marked diagram `D` has the rows `M`, with some vertical strands on the left and on the
right, directly above its last rows `B`, and `D'` has the rows `M'` in their place, with the same
vertical strands.  The rest of the two diagrams is the same, and there the strands have the same
directions. -/
def IsReplacement (M M' B : List (List Elementary)) (D D' : MarkedSlicedDiagram) : Prop :=
  ∃ (A : List (List Elementary)) (l r : ℕ),
    D.word = A ++ M.map (Sliced.pad l r) ++ B ∧ D'.word = A ++ M'.map (Sliced.pad l r) ++ B ∧
    D.dir.take (A.length + 1) = D'.dir.take (A.length + 1) ∧
    D.dir.drop (A.length + M.length) = D'.dir.drop (A.length + M'.length)

end Published2.BridgeMove
