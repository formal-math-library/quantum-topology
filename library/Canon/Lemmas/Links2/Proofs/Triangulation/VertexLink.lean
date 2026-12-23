/-
The points opposite a vertex are the polyhedron of the link of the vertex.
-/
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Smoothing.VertexLink
import Canon.SimplicialComplex.SingularManifold
import Canon.Topology.PiecewiseLinear.PiecewiseLinearManifold

/-!
# The link of a vertex in the geometric realisation

In the proofs the link of a vertex of a finite complex is the set of points of the realisation that
have no weight at the vertex and whose simplex spans a face with it.  It is the polyhedron of the
official link of the vertex.

## Main results

* `Published2.Links.Triangulation.space_standardRealization`: the realisations agree.
* `Published2.Links.Triangulation.vertexLink_eq`: the links of a vertex agree.
-/

open Geometry.SimplicialComplex Canon.PLSmoothing

namespace Published2.Links.Triangulation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The hull of the basis vectors of a finite set of vertices is its closed simplex in barycentric
coordinates. -/
theorem convexHull_image_single (s : Finset V) :
    convexHull ℝ ((s.image fun v => (Pi.single v 1 : V → ℝ) : Finset (V → ℝ)) : Set (V → ℝ)) =
      Canon.closedSimplex s := by
  refine Set.Subset.antisymm (convexHull_min (fun p hp => ?_) fun x hx y hy a b ha hb hab => ?_)
    fun x hx => ?_
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    exact ⟨single_mem_stdSimplex ℝ v, fun u hu => by
      simp [(ne_of_mem_of_not_mem hv hu).symm]⟩
  · exact ⟨convex_stdSimplex ℝ V hx.1 hy.1 ha hb hab, fun v hv => by simp [hx.2 v hv, hy.2 v hv]⟩
  · have h : x = ∑ v ∈ s, x v • (Pi.single v 1 : V → ℝ) := funext fun u => by
      by_cases hu : u ∈ s
      · simp [Finset.sum_apply, Pi.single_apply, hu]
      · simp [Finset.sum_apply, Pi.single_apply, hu, hx.2 u hu]
    rw [h]
    refine (convex_convexHull ℝ _).sum_mem (fun v _ => hx.1.1 v) ?_ fun v hv =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv))
    rw [Finset.sum_subset s.subset_univ fun v _ hv => hx.2 v hv]
    exact hx.1.2

/-- The polyhedron of the official realisation of a finite complex is the union of the closed
simplices of its faces. -/
theorem mem_space_standardRealization (K : PreAbstractSimplicialComplex V) (x : V → ℝ) :
    x ∈ (standardRealization K).space ↔ ∃ s ∈ K.faces, x ∈ Canon.closedSimplex s := by
  rw [mem_space_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
    exact ⟨s, hs, (convexHull_image_single s).subset hx⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨_, ⟨s, hs, rfl⟩, (convexHull_image_single s).superset hx⟩

/-- **The geometric realisations agree**: the realisation of a finite complex in the proofs is the
polyhedron of the official standard realisation. -/
theorem space_standardRealization (K : AbstractSimplicialComplex V) :
    (standardRealization K.toPreAbstractSimplicialComplex).space = Canon.geometricRealization K := by
  ext x
  rw [mem_space_standardRealization]
  simp [Canon.geometricRealization]

/-- **The links of a vertex agree**: the set of points opposite a vertex in the realisation of a
finite complex is the polyhedron of the official link of this vertex. -/
theorem vertexLink_eq (K : AbstractSimplicialComplex V) (v : V) :
    Canon.PLSmoothing.vertexLink K v =
      (standardRealization (K.toPreAbstractSimplicialComplex.link {v})).space := by
  ext x
  rw [mem_space_standardRealization]
  constructor
  · rintro ⟨hx, hv, hf⟩
    refine ⟨positiveSupport x, ⟨(K.isRelLowerSet_faces (positiveSupport_mem_faces hx)).1, ?_, ?_⟩,
      ⟨nonneg_of_mem hx, sum_eq_one_of_mem hx⟩, fun u hu => eq_zero_of_notMem_positiveSupport hx hu⟩
    · rw [Finset.disjoint_singleton_right, mem_positiveSupport, hv]
      exact lt_irrefl _
    · rwa [Finset.union_comm]
  · rintro ⟨s, ⟨hs, hd, hf⟩, hx⟩
    have hfs : s ∈ K.faces := (K.isRelLowerSet_faces hf).2 Finset.subset_union_left hs
    refine ⟨mem_geometricRealization hfs hx.1.1 hx.1.2 hx.2, hx.2 v fun h =>
      Finset.disjoint_singleton_right.1 hd h, ?_⟩
    refine (K.isRelLowerSet_faces hf).2 (fun u hu => ?_) (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.1 hu with rfl | hu
    · simp
    · refine Finset.mem_union_left _ (by_contra fun h => ?_)
      exact (mem_positiveSupport.1 hu).ne' (hx.2 u h)

end Published2.Links.Triangulation
