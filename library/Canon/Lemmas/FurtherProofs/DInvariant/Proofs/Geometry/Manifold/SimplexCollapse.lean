import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The collapse of a standard simplex

For `φ r = exp (-1 / (r - 1/8))`, zero for `r ≤ 1/8`, the collapse sends a point with barycentric
coordinates `yᵢ` to the point with coordinates `φ yᵢ / ∑ⱼ φ yⱼ`.  It is smooth, commutes with the
inclusions of faces and sends the points near a face into the face, so a smooth simplex composed
with it is, near each face, the composite of the face with the collapse.
-/

open Set

open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

/-- The barycentric coordinates `(1 - ∑ vⱼ, v₁, …, v_k)` of a point of affine space. -/
def barycentric {k : ℕ} (v : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons (1 - ∑ j, v j) v

/-- The barycentric coordinates of the affine coordinates of a point with sum one. -/
theorem barycentric_tail {k : ℕ} {y : Fin (k + 1) → ℝ} (hy : ∑ i, y i = 1) :
    barycentric (Fin.tail y) = y := by
  rw [Fin.sum_univ_succ] at hy
  refine funext fun i => ?_
  induction i using Fin.cases with
  | zero =>
    show 1 - ∑ j : Fin k, y j.succ = y 0
    linarith
  | succ j => rfl

end FurtherProofs.DInvariant.Manifold
