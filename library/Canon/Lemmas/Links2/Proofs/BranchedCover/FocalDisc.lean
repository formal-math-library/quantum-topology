import Canon.Lemmas.BranchedCover.ThreeFold.Twist
import Canon.Published2.Ellipse

/-!
# The region on which a threefold branched cover is twisted

The region `BranchedCover.focalDisc η` is the filled ellipse with the foci `2` and `-2` and the
major semi-axis `2 cosh η`.
-/

namespace Published2.Links.BranchedCover

/-- The region of the proofs is a filled ellipse, for every `η`. -/
theorem focalDisc_eq_filledEllipse (η : ℝ) :
    _root_.BranchedCover.focalDisc η = filledEllipse 2 (-2) (2 * Real.cosh η) := by
  ext w
  rw [_root_.BranchedCover.focalDisc, filledEllipse, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    _root_.BranchedCover.focalSum, Complex.dist_eq, Complex.dist_eq, sub_neg_eq_add, ← mul_assoc]
  norm_num

end Published2.Links.BranchedCover
