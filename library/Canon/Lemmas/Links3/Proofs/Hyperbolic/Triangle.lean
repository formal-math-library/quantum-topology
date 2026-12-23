import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.DefectArea
import Canon.Lemmas.Links3.Hyperbolic.KleinSegment
import Canon.Published3.Hyperbolic.ConvexHull

/-!
# Triangles of hyperbolic 3-space

The triangle `LowDimensionalTopology.HyperbolicTriangle.triangle` on three points consists of the points whose
vectors of the hyperboloid model are nonnegative combinations of those of the three points.  It is
the official closed convex hull `Published3.Hyperbolic.closedConvexHull` of the three points.

## Main results

* `Published3.Links.HyperbolicTriangle.klein_eq`: the Klein coordinates agree.
* `Published3.Links.HyperbolicTriangle.triangle_eq_closedConvexHull`: the triangles.
-/

open Hyperbolic Hyperbolic.IsBorromeanStructure

namespace Published3.Links.HyperbolicTriangle

/-- The two definitions of the Klein coordinates agree. -/
theorem klein_eq (p : UpperHalfSpace) : LowDimensionalTopology.klein p = WithLp.toLp 2 (kleinCoord p) := by
  have h1 := p.t_pos.ne'
  have h2 : Complex.normSq p.z + p.t ^ 2 + 1 ≠ 0 := by linarith [normSq_add_sq_pos p]
  have h3 : 1 + (Complex.normSq p.z + p.t ^ 2) ≠ 0 := by rwa [add_comm]
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  fin_cases i <;> simp [UpperHalfSpace.toHyperboloid, kleinCoord] <;> field_simp <;> ring

/-- A point lies in the closed convex hull of a finite set exactly when its Klein coordinates lie in
the convex hull of those of the set. -/
private theorem mem_closedConvexHull_iff {S : Set UpperHalfSpace} (hS : S.Finite)
    {p : UpperHalfSpace} :
    p ∈ Hyperbolic.closedConvexHull S ↔ kleinCoord p ∈ convexHull ℝ (kleinCoord '' S) := by
  constructor
  · intro h
    refine h {x | kleinCoord x ∈ convexHull ℝ (kleinCoord '' S)}
      ⟨fun x hx => subset_convexHull ℝ _ (Set.mem_image_of_mem _ hx),
        ((hS.image _).isClosed_convexHull ℝ).preimage KleinSegment.continuous_kleinCoord,
        fun a ha b hb x hx => ?_⟩
    exact (convex_convexHull ℝ _).segment_subset ha hb (KleinSegment.dist_add_dist_eq_iff.1 hx)
  · intro h C hC
    have hconv : Convex ℝ (kleinCoord '' C) := by
      refine convex_iff_segment_subset.2 ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ k hk
      obtain ⟨x, rfl⟩ := KleinSegment.exists_of_mem_segment hk
      exact ⟨x, hC.2.2 a ha b hb x (KleinSegment.dist_add_dist_eq_iff.2 hk), rfl⟩
    exact kleinCoord_injective.mem_set_image.1 (convexHull_min (Set.image_mono hC.1) hconv h)

/-- **Triangles.**  The triangle on three points is their closed convex hull. -/
theorem triangle_eq_closedConvexHull (p q r : UpperHalfSpace) :
    LowDimensionalTopology.HyperbolicTriangle.triangle p q r = Hyperbolic.closedConvexHull {p, q, r} := by
  ext x
  rw [LowDimensionalTopology.HyperbolicTriangle.triangle_eq_preimage_klein,
    mem_closedConvexHull_iff (Set.toFinite _), Set.mem_preimage]
  let e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
  have h : ({LowDimensionalTopology.klein p, LowDimensionalTopology.klein q, LowDimensionalTopology.klein r} : Set _) =
      e.toLinearMap '' (kleinCoord '' {p, q, r}) := by
    simp [klein_eq, Set.image_insert_eq, e]
  rw [h, ← LinearMap.image_convexHull, klein_eq]
  exact e.injective.mem_set_image

end Published3.Links.HyperbolicTriangle
