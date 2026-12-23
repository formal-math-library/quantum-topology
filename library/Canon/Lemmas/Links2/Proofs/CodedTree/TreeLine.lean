import Canon.Lemmas.Surface.FatGraph.Gluing.TreeLine
import Canon.Published2.CodedTree

/-!
# The tree of a contour on the line

The proofs glue the points of the line that a periodic contour function puts at one point of its
tree. Two points are glued exactly when they give the same point of the official tree coded by the
function.

## Main results

* `Published2.Links.CodedTree.lineRel_iff`: the relations agree.
-/

namespace Published2.Links.CodedTree

/-- **The relations agree**: for every periodic contour function on the line, the proofs glue two
points of the line exactly when they are the same point of the official tree coded by it. -/
theorem lineRel_iff (T : Surface.TreeLine) (a b : ℝ) :
    T.LineRel a b ↔ Published2.CodedTree.treeSetoid T.f a b :=
  Iff.rfl

end Published2.Links.CodedTree
