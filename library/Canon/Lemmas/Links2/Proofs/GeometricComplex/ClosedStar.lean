import Canon.Bridge.Proofs.PiecewiseLinear.Ends.StarSplit
import Canon.SimplicialComplex.StarLink
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic

/-!
# The closed star of a vertex: the two definitions agree

The proofs take the closed star of a vertex of a geometric complex as a set of points, the union of
the faces at the vertex.  It is the union of the simplices of the official star, a subcomplex.

## Main results

* `Published2.Links.GeometricComplex.closedStar_eq_iUnion_simplexStar`: the union of the simplices
  of the star of the vertex in the underlying abstract complex.
* `Published2.Links.GeometricComplex.closedStar_eq_space_star`: the polyhedron of the star as a
  geometric complex.
-/

open Geometry Set

namespace Published2.Links.GeometricComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : SimplicialComplex ℝ E)

/-- **Closed stars.**  The closed star of a vertex in the proofs is the union of the geometric
simplices whose sets of vertices lie in the official star of the vertex. -/
theorem closedStar_eq_iUnion_simplexStar {u : E} (hu : {u} ∈ K.faces) :
    Canon.Ends.closedStar K u =
      ⋃ t ∈ (K.toPreAbstractSimplicialComplex.simplexStar ⟨{u}, hu⟩).faces,
        convexHull ℝ (t : Set E) := by
  refine Subset.antisymm (iUnion₂_subset fun s hs ↦ ?_) (iUnion₂_subset fun t ht ↦ ?_)
  · exact subset_biUnion_of_mem (u := fun t : Finset E ↦ convexHull ℝ (t : Set E))
      ⟨K.nonempty_of_mem_faces hs.1, s, hs.1, Finset.singleton_subset_iff.2 hs.2, Subset.rfl⟩
  · obtain ⟨-, s, hs, hus, hts⟩ := ht
    exact (convexHull_mono (Finset.coe_subset.2 hts)).trans (subset_biUnion_of_mem
      (u := fun t : Finset E ↦ convexHull ℝ (t : Set E)) ⟨hs, Finset.singleton_subset_iff.1 hus⟩)

/-- The closed star of a point in the proofs is the polyhedron of the star as a geometric complex.
Both are empty unless the point is a vertex. -/
theorem closedStar_eq_space_star [DecidableEq E] (u : E) :
    Canon.Ends.closedStar K u = (K.star {u}).space := by
  refine Subset.antisymm (iUnion₂_subset fun s hs ↦ ?_) (iUnion₂_subset fun t ht ↦ ?_)
  · exact subset_biUnion_of_mem (u := fun t : Finset E ↦ convexHull ℝ (t : Set E))
      ⟨hs.1, by simpa [hs.2] using hs.1⟩
  · exact (convexHull_mono (Finset.coe_subset.2 Finset.subset_union_right)).trans
      (subset_biUnion_of_mem (u := fun t : Finset E ↦ convexHull ℝ (t : Set E))
        ⟨ht.2, Finset.mem_union_left _ (Finset.mem_singleton_self u)⟩)

end Published2.Links.GeometricComplex
