import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Field
import Canon.Lemmas.Manifold.PointsInto

/-!
# Outward pointing vectors of a manifold with boundary

Let `M` be a smooth manifold modelled on the closed half-space `{y | 0 ≤ y 0}`. In
`Manifold.tangentBundleWithBoundary` the tangent vectors that point out of `M` are the piece of
sign `-1` of the tangent bundle over the boundary: a vector points out when it is not tangent to
the boundary and is the velocity of a path in `M` that ends at its foot. The set
`Manifold.BoundaryForm.outwardSet M y` is described by the sign of a coordinate in the preferred
chart at `y`, and contains every tangent vector at an interior point `y`.

## Main results

* `Published.Links.OutwardSet.outwardSet_eq`: at a boundary point the set consists of the vectors
  that point out of `M`.
* `Published.Links.OutwardSet.tangentBundleWithBoundary_snd_neg_one_eq`: the vectors that point out
  of `M` are the elements of the sets at the boundary points.
-/

open Bundle Set
open scoped ContDiff Manifold

namespace Published.Links.OutwardSet

variable {n : ℕ} [NeZero n] (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

/-- **The two notions of an outward pointing vector agree**: a tangent vector `v` at `y` lies in
`Manifold.BoundaryForm.outwardSet M y` exactly when either `y` is an interior point or `(y, v)` lies
in the piece of outward pointing vectors, that of sign `-1`, of
`Manifold.tangentBundleWithBoundary`. -/
theorem outwardSet_eq (y : M) :
    Manifold.BoundaryForm.outwardSet M y = {v | y ∈ (𝓡∂ n).boundary M →
      (⟨y, v⟩ : TangentBundle (𝓡∂ n) M) ∈
        (Manifold.tangentBundleWithBoundary (𝓡∂ n) M).2 (-1)} := by
  ext v
  exact forall_congr' fun hy =>
    (and_iff_right hy).symm.trans (Manifold.pointsOutOf_halfSpace_iff y v).symm

/-- The piece of outward pointing vectors of `Manifold.tangentBundleWithBoundary`, that of sign
`-1`, consists of the pairs of a boundary point `y` and a vector of
`Manifold.BoundaryForm.outwardSet M y`. -/
theorem tangentBundleWithBoundary_snd_neg_one_eq :
    (Manifold.tangentBundleWithBoundary (𝓡∂ n) M).2 (-1) =
      {p | p.1 ∈ (𝓡∂ n).boundary M ∧ p.2 ∈ Manifold.BoundaryForm.outwardSet M p.1} := by
  ext ⟨y, v⟩
  exact (Manifold.pointsOutOf_halfSpace_iff y v).trans
    (and_congr_right fun hy => ⟨fun h _ => h, fun h => h hy⟩)

end Published.Links.OutwardSet
