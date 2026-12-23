/-
The star of a vertex in the boundary of a complex of tetrahedra.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Collar.StarChart
import Canon.Published2.Pseudomanifold.Boundary
import Canon.SimplicialComplex.StarLink

/-!
# The star of a vertex in the boundary

The proof on collars takes the union of those triangles at a vertex that are a face of exactly one
tetrahedron.  It is the polyhedron of the official star of the vertex in the official boundary of
the complex.

## Main results

* `Published2.Links.GeometricComplex.boundaryStarAt_eq`
-/

open Geometry Set

namespace Published2.Links.GeometricComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E}

/-- **Stars in the boundary.**  For every finite complex `K` and every point `v`, the part of the
star of `v` in the boundary triangles, as in the proof, is the union of the simplices of the
official star of `v` in the official boundary of `K`.  Both are empty when `v` is not a vertex of
the boundary. -/
theorem boundaryStarAt_eq (hK : K.faces.Finite) (v : E) :
    LowDimensionalTopology.Tower.boundaryStarAt hK v =
      ⋃ (hv : {v} ∈ (Pseudomanifold.boundary K.toPreAbstractSimplicialComplex 3).faces),
        ⋃ t ∈ ((Pseudomanifold.boundary K.toPreAbstractSimplicialComplex 3).simplexStar
          ⟨{v}, hv⟩).faces, convexHull ℝ (t : Set E) := by
  have hmem : ∀ t : Finset E, t ∈ Canon.TriangleSurface.boundaryTriangles (Canon.topFaces hK 3) ↔
      t.card = 3 ∧ ∃! u, u ∈ K.toPreAbstractSimplicialComplex ∧ t ⊆ u ∧ u.card = 4 := fun t => by
    rw [Canon.TriangleSurface.mem_boundaryTriangles, Canon.TriangleSurface.degree,
      Finset.card_eq_one, Finset.singleton_iff_unique_mem]
    refine and_congr_right fun _ => existsUnique_congr fun u => ?_
    rw [Finset.mem_filter, Canon.mem_topFaces, and_assoc, and_comm (a := u.card = _)]
    rfl
  refine Subset.antisymm (iUnion₂_subset fun t ht => ?_)
    (iUnion_subset fun hv => iUnion₂_subset fun t ht => ?_)
  · obtain ⟨ht, hvt⟩ := Finset.mem_filter.1 ht
    obtain ⟨h3, hu⟩ := (hmem t).1 ht
    obtain ⟨u, huK, htu, -⟩ := hu.exists
    have hb : ∀ s ⊆ t, s.Nonempty →
        s ∈ (Pseudomanifold.boundary K.toPreAbstractSimplicialComplex 3).faces := fun s hs hne =>
      ⟨hne, t, K.down_closed huK htu ⟨v, hvt⟩, hs, h3, hu⟩
    have hv := Finset.singleton_subset_iff.2 hvt
    exact subset_iUnion_of_subset (hb _ hv (Finset.singleton_nonempty v))
      (subset_biUnion_of_mem (u := fun s : Finset E => convexHull ℝ (s : Set E))
        ⟨⟨v, hvt⟩, t, hb t subset_rfl ⟨v, hvt⟩, hv, subset_rfl⟩)
  · obtain ⟨-, s, ⟨-, w, -, hsw, h3, hw⟩, hvs, hts⟩ := ht
    exact (convexHull_mono (Finset.coe_subset.2 (hts.trans hsw))).trans (subset_biUnion_of_mem
      (u := fun s : Finset E => convexHull ℝ (s : Set E))
      (Finset.mem_filter.2 ⟨(hmem w).2 ⟨h3, hw⟩, hsw (Finset.singleton_subset_iff.1 hvs)⟩))

end Published2.Links.GeometricComplex
