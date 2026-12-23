/-
A marked manifold with the trivial grading.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Official

/-!
# Marked manifolds with the trivial grading

## Main definition

* `FurtherProofs.InstantonKnot.Marked.ungraded`
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The manifold with the trivial grading. -/
def Marked.ungraded (A : Marked) : Marked :=
  { A with
    grading := fun _ => -1
    contMDiff_grading := contMDiff_const
    norm_grading := isCircleMap_neg_one.norm_eq_one }

end FurtherProofs.InstantonKnot

end
