/-
The triple lines at a vertex of a simple polyhedron in two triangulations.
-/
import Canon.Lemmas.Links2.Proofs.DualTriangulation.Transfer

/-!
# The triple lines at a vertex in two triangulations

Let two complexes triangulate one simple polyhedron.  Near a vertex of the polyhedron each singular
edge of one of them runs along exactly one singular edge of the other.

## Main results

* `Published2.Links.DualTriangulation.exists_edge_along`,
  `Published2.Links.DualTriangulation.eq_of_along`: the edge and its uniqueness.
-/

noncomputable section

open Canon Canon.GluingSpines Filter Geometry Set SpineModel SpinePointKinds Topology

namespace Published2.Links.DualTriangulation

variable {X : Type*} [TopologicalSpace X] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq E] [DecidableEq F]
  {L : SimplicialComplex ℝ E} {M : SimplicialComplex ℝ F} (hL : L.faces.Finite)
  (hM : M.faces.Finite) (θ : X ≃ₜ L.space) {ψ : X ≃ₜ M.space} {x : X} {d : Finset F}
  {e e' : Finset E} [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : IsSimpleSpine L.space)
  (h' : IsSimpleSpine M.space)

include hL h in
/-- A vertex of the polyhedron is a vertex of the complex with four triple lines. -/
theorem node_of_vertexCone (hk : IsSpinePointOfKind X vertexCone x) :
    {(θ x : E)} ∈ L.faces ∧ IsSpineLink (linkEdges hL (θ x : E)) 4 := by
  have := h.2.2.1
  obtain ⟨q, rfl, hq⟩ := (mem_spineVertices_iff hL h (θ x)).1
    ((kind_openEmbedding_iff θ.isOpenEmbedding TetrahedralCone.isConeModel_vertexCone x).2 hk)
  exact hq

include h in
/-- Near a vertex of the polyhedron the triple lines run along the singular edges at it. -/
theorem exists_nhds_singular (hk : IsSpinePointOfKind X vertexCone x) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ z ∈ V, IsSpinePointOfKind X tripleLine z →
      ∃ e, IsSingularEdge hL e ∧ (θ x : E) ∈ e ∧ z ∈ cell θ e := by
  obtain ⟨hq, hn⟩ := node_of_vertexCone hL θ h hk
  obtain ⟨V, hVs, hV, hxV⟩ := _root_.mem_nhds_iff.1
    (eventually_cell hL (θ := θ) (x := x) hq (by simp [cell, openFace_singleton]))
  refine ⟨V, hV, hxV, fun z hz hkz => ?_⟩
  obtain ⟨u, hu, hqu, hzu⟩ := hVs hz
  rw [Finset.singleton_subset_iff] at hqu
  rcases carrier_of_tripleLine hL h hkz hu hzu with he | ⟨w, rfl, hw⟩
  · exact ⟨u, he, hqu, hzu⟩
  · obtain rfl := Finset.mem_singleton.1 hqu
    exact absurd (hn.card_branch.symm.trans hw.card_branch) (by norm_num)

include h h' in
/-- **The edge along an edge**: at a vertex of the polyhedron each singular edge of one complex runs
along a singular edge of the other. -/
theorem exists_edge_along (hk : IsSpinePointOfKind X vertexCone x) (hd : IsSingularEdge hM d)
    (hx : (ψ x : F) ∈ d) :
    ∃ e, IsSingularEdge hL e ∧ (θ x : E) ∈ e ∧ x ∈ closure (cell ψ d ∩ cell θ e) := by
  obtain ⟨V, hV, hxV, hVe⟩ := exists_nhds_singular hL θ h hk
  have h1 : V ∩ cell ψ d ⊆ ⋃ e ∈ {e | IsSingularEdge hL e ∧ (θ x : E) ∈ e},
      closure (cell ψ d ∩ cell θ e) := fun z hz => by
    obtain ⟨e, he, hxe, hze⟩ := hVe z hz.1 ((cell_kinds hM h' hd.1 hd.2.1 hz.2).resolve_left
      fun h1 => by have := hd.2.2; omega).2
    exact mem_biUnion (x := e) ⟨he, hxe⟩ (subset_closure ⟨hz.2, hze⟩)
  have hfin : {e | IsSingularEdge hL e ∧ (θ x : E) ∈ e}.Finite := hL.subset fun e he => he.1.1
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 (closure_minimal h1
    (hfin.isClosed_biUnion fun e _ => isClosed_closure)
    (hV.inter_closure ⟨hxV, mem_closure_cell hd.1 (subset_convexHull ℝ _ hx)⟩))
  exact ⟨e, he.1, he.2, hxe⟩

include hL h h' in
/-- At a vertex of the polyhedron an edge runs along one edge only. -/
theorem eq_of_along (hk : IsSpinePointOfKind X vertexCone x) (hd : IsSingularEdge hM d)
    (he : e ∈ L.faces) (he' : e' ∈ L.faces) (hxe : x ∈ closure (cell ψ d ∩ cell θ e))
    (hxe' : x ∈ closure (cell ψ d ∩ cell θ e')) : e = e' := by
  obtain ⟨V, hV, hxV, hVe⟩ := exists_nhds_singular hL θ h hk
  obtain ⟨W, hW, -, hWV, hWc⟩ := exists_isPreconnected_inter_cell (θ := ψ) hd.1 x (hV.mem_nhds hxV)
  have hline {z : X} (hz : z ∈ cell ψ d) : IsSpinePointOfKind X tripleLine z :=
    ((cell_kinds hM h' hd.1 hd.2.1 hz).resolve_left fun h1 => by have := hd.2.2; omega).2
  obtain ⟨a, haW, had, hae⟩ := mem_closure_iff_nhds.1 hxe W hW
  obtain ⟨b, hbW, hbd, hbe⟩ := mem_closure_iff_nhds.1 hxe' W hW
  have h1 := hWc.induction₂ (fun z w => ∀ e ∈ L.faces, z ∈ cell θ e ↔ w ∈ cell θ e)
    (fun z hz => ?_) (fun _ _ _ _ _ _ h1 h2 e he => (h1 e he).trans (h2 e he))
    (fun _ _ _ _ h1 e he => (h1 e he).symm) ⟨haW, had⟩ ⟨hbW, hbd⟩
  · exact face_eq_of_mem_openFace he he' ((h1 e he).1 hae) hbe
  · obtain ⟨u, hu, -, hzu⟩ := hVe z (hWV hz.1) (hline hz.2)
    filter_upwards [nhdsWithin_le_nhds (eventually_cell hL hu.1 hzu), self_mem_nhdsWithin] with w
      ⟨v, hv, huv, hwv⟩ hw e he
    have h2 : v.card = 2 := by
      rcases carrier_of_tripleLine hL h (hline hw.2) hv hwv with h2 | ⟨q, rfl, -⟩
      · exact h2.2.1
      · have := Finset.card_le_card huv
        rw [hu.2.1, Finset.card_singleton] at this
        omega
    obtain rfl := Finset.eq_of_subset_of_card_le huv (h2.trans hu.2.1.symm).le
    exact ⟨fun h3 => face_eq_of_mem_openFace hv he hzu h3 ▸ hwv,
      fun h3 => face_eq_of_mem_openFace hv he hwv h3 ▸ hzu⟩

end Published2.Links.DualTriangulation
