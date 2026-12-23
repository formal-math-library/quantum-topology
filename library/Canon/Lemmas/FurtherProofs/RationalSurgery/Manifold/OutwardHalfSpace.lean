/-
Outward vectors of manifolds modelled on a half-space.
-/
import Canon.Manifold.SpinBoundary
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Outward vectors of manifolds modelled on a half-space

For a manifold `W` modelled on the closed half-space `{y | 0 ≤ y 0}` of `ℝ^m`, a tangent vector
at a boundary point points outward exactly when its first coordinate, in the preferred chart,
is negative, and the differential of a map into the boundary takes values in the hyperplane of
the vectors with first coordinate zero.  So a basis of the tangent space of the boundary
extends, by an outward vector in front, to a basis of the tangent space of `W`, and two such
extensions have the same orientation.

## Main statements

* `Manifold.isOutwardPointing_iff_apply_zero_neg`: the outward vectors are those with negative
  first coordinate.
-/

open scoped Manifold ContDiff
open Module Set

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W]

/-- On a manifold modelled on the closed half-space `{y | 0 ≤ y 0}`, a tangent vector at `p`
points outward exactly when `p` is a boundary point and the first coordinate of the vector is
negative. -/
theorem isOutwardPointing_iff_apply_zero_neg (p : W) (v : EuclideanSpace ℝ (Fin m)) :
    IsOutwardPointing (𝓡∂ m) p v ↔ (𝓡∂ m).IsBoundaryPoint p ∧ v 0 < 0 := by
  unfold IsOutwardPointing
  refine and_congr_right fun hp => ?_
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    at hp
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  have hp0 : (extChartAt (𝓡∂ m) p p) 0 = 0 := hp.symm
  change (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
    0 < (extChartAt (𝓡∂ m) p p - t • v) 0) ↔ _
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hp0, zero_sub]
  constructor
  · rintro ⟨ε, hε, h⟩
    have := h (ε / 2) (by positivity) (by linarith)
    nlinarith
  · intro hv
    exact ⟨1, one_pos, fun t ht _ => by nlinarith⟩

end FurtherProofs.RationalSurgery.Manifold
