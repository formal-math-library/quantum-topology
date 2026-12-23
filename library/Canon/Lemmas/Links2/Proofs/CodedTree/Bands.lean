import Canon.Lemmas.Surface.Bands.Basic
import Canon.Published2.CodedTree

/-!
# The tree of a system of bands

A circle that is cut into intervals, matched in pairs without crossings, folds to a tree when the
intervals of every pair are glued. On the circle cut open at one interval the height above this root
codes the tree. Two points are one point of the tree, in the sense of the proofs, exactly when the
official relation of the coded tree identifies them.

## Main results

* `Published2.Links.CodedTree.level_iff`: the identified points.
-/

namespace Published2.Links.CodedTree

/-- **Points of the coded tree.** Two points satisfy `Surface.Bands.Level` if and only if the
official relation of the tree coded by the height function identifies them. -/
theorem level_iff {L : ℝ} (B : Surface.Bands L) (root : B.Index) (u w : ℝ) :
    B.Level root u w ↔ Published2.CodedTree.treeSetoid (B.levelHeight root) u w :=
  and_congr_right fun _ => forall_congr' fun _ => and_imp.symm

end Published2.Links.CodedTree
