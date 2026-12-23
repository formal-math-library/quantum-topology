import Canon.Lemmas.Knot.TubeTwist.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves

/-!
# A twisted tube is a tube with turned parallels

* `FurtherProofs.InstantonKnot.turnedTube_eq_twist`: a twisted tube is the tube with turned
  parallels.
-/

open scoped Manifold ContDiff
open Set Knot

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M (n + 1)} {T : Tube L} {q : ℤ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A twisted tube is the tube with turned parallels. -/
theorem turnedTube_eq_twist (T : Tube L) (q : ℤ) (i : Fin (n + 1)) :
    turnedTube (T i) q = T.twist (fun _ => q) i := by
  refine funext fun p => congrArg (T i) (Prod.ext rfl ?_)
  rw [mul_comm]
  push_cast
  rfl

end FurtherProofs.InstantonKnot
