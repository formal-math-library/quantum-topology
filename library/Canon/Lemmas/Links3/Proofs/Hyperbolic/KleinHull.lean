import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.AngleSum
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Construct
import Canon.Lemmas.Links3.Hyperbolic.KleinSegment
import Canon.Published3.Hyperbolic.ConvexHull
import Mathlib.Analysis.Convex.Topology

/-!
# Hulls in Klein coordinates

The proofs take the closed convex hull of a set of points of hyperbolic 3-space, and the geodesic
triangle with three given corners, in the Klein model. Both are closed convex hulls.

## Main results

* `Published3.Links.hullPoints_eq_closedConvexHull`
* `Published3.Links.triangleSet_eq_closedConvexHull`
-/

open _root_.Hyperbolic _root_.Hyperbolic.IsBorromeanStructure LowDimensionalTopology LowDimensionalTopology.Polyhedron

namespace Published3.Links

/-- The two notations for the Klein coordinates of a point. -/
theorem klein_eq_kleinCoord (p : UpperHalfSpace) :
    klein p = (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm (kleinCoord p) := by
  have ht := p.t_pos.ne'
  have h : Complex.normSq p.z + p.t ^ 2 + 1 ≠ 0 := by
    have := Complex.normSq_nonneg p.z
    positivity
  refine PiLp.ext fun i => ?_
  fin_cases i
  · change p.z.re / p.t / ((1 + (Complex.normSq p.z + p.t ^ 2)) / (2 * p.t)) =
      2 * p.z.re / (Complex.normSq p.z + p.t ^ 2 + 1)
    rw [add_comm 1]
    field_simp
  · change p.z.im / p.t / ((1 + (Complex.normSq p.z + p.t ^ 2)) / (2 * p.t)) =
      2 * p.z.im / (Complex.normSq p.z + p.t ^ 2 + 1)
    rw [add_comm 1]
    field_simp
  · change (Complex.normSq p.z + p.t ^ 2 - 1) / (2 * p.t) /
      ((1 + (Complex.normSq p.z + p.t ^ 2)) / (2 * p.t)) =
        (Complex.normSq p.z + p.t ^ 2 - 1) / (Complex.normSq p.z + p.t ^ 2 + 1)
    rw [add_comm 1]
    field_simp

/-- The convex hull of the Klein coordinates of a set, in the two notations. -/
theorem convexHull_klein (S : Set UpperHalfSpace) : convexHull ℝ (klein '' S) =
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm '' convexHull ℝ (kleinCoord '' S) := by
  rw [Set.image_congr fun x _ => klein_eq_kleinCoord x, ← Set.image_image]
  exact (LinearMap.image_convexHull (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 =>
    ℝ).symm.toLinearEquiv.toLinearMap _).symm

/-- A point lies in the closed convex hull of a set exactly when its Klein coordinates lie in the
closed convex hull of the Klein coordinates of the set. -/
theorem mem_closedConvexHull_iff_kleinCoord {S : Set UpperHalfSpace} {p : UpperHalfSpace} :
    p ∈ Published3.Hyperbolic.closedConvexHull S ↔
      kleinCoord p ∈ closure (convexHull ℝ (kleinCoord '' S)) := by
  constructor
  · intro h
    refine h {x | kleinCoord x ∈ closure (convexHull ℝ (kleinCoord '' S))}
      ⟨fun x hx => subset_closure (subset_convexHull ℝ _ (Set.mem_image_of_mem _ hx)),
        isClosed_closure.preimage KleinSegment.continuous_kleinCoord, fun a ha b hb x hx => ?_⟩
    exact (convex_convexHull ℝ _).closure.segment_subset ha hb
      (KleinSegment.dist_add_dist_eq_iff.1 hx)
  · intro h C hC
    have hconv : Convex ℝ (kleinCoord '' C) := by
      refine convex_iff_segment_subset.2 ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ k hk
      obtain ⟨x, rfl⟩ := KleinSegment.exists_of_mem_segment hk
      exact ⟨x, hC.2.2 a ha b hb x (KleinSegment.dist_add_dist_eq_iff.2 hk), rfl⟩
    exact hC.2.1.closure_subset (KleinSegment.mem_closure_iff.2
      (closure_mono (convexHull_min (Set.image_mono hC.1) hconv) h))

/-- The hull in Klein coordinates is the closed convex hull. -/
theorem hullPoints_eq_closedConvexHull (S : Set UpperHalfSpace) :
    hullPoints S = Published3.Hyperbolic.closedConvexHull S := by
  ext p
  rw [mem_closedConvexHull_iff_kleinCoord, hullPoints, Set.mem_preimage, convexHull_klein,
    klein_eq_kleinCoord, ← ContinuousLinearEquiv.image_closure]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.injective.mem_set_image

/-- The triangle of a triple of labels is the closed convex hull of its corners. -/
theorem triangleSet_eq_closedConvexHull {α : Type*} (v : α → UpperHalfSpace) (t : Finset α) :
    triangleSet v t = Published3.Hyperbolic.closedConvexHull (v '' t) := by
  ext p
  rw [mem_closedConvexHull_iff_kleinCoord,
    (((t.finite_toSet.image v).image _).isClosed_convexHull ℝ).closure_eq, triangleSet,
    Set.mem_preimage, convexHull_klein, klein_eq_kleinCoord]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.injective.mem_set_image

end Published3.Links
