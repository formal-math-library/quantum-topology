/-
The distance in the tree of a height function, in the proofs and officially.
-/
import Canon.Lemmas.Topology.ContourFixedPoint
import Canon.Published2.CodedTree

/-!
# The distance in the tree of a height function

## Main results

* `Published2.Links.TreeDist.treeDist_eq`: the distance of the proofs is the official one.
-/

namespace Published2.Links.TreeDist

/-- **The distances agree**: the distance in the tree of a height function on the line is the
official one. -/
theorem treeDist_eq (h : ℝ → ℝ) : Surface.treeDist h = CodedTree.treeDist h := rfl

end Published2.Links.TreeDist
