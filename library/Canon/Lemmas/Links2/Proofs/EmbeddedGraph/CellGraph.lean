/-
Cells and cell graphs on a marked surface and the official embedded graphs.
-/
import Canon.Lemmas.Links2.Proofs.EmbeddedGraph.ArcSides
import Canon.Lemmas.Manifold.Orientation.SurfaceInjection
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.CellGraph
import Canon.Published2.EmbeddedGraph

/-!
# Cells and cell graphs on a marked surface

For a graph embedded in a marked surface the cells of the proofs are the faces that are closed
2-cells in the official sense.

A cell graph of the proofs is a finite graph on a marked surface whose edges are smooth arcs with
two different ends and whose faces are cells with at most one marked point.  In the official sense
it is a 2-cell embedding, all of whose faces are closed 2-cells.  Every 2-cell embedding with such
edges and faces comes from a cell graph.

## Main definitions and results

* `Published2.Links.EmbeddedGraph.isCell_iff_isClosedTwoCell`: cells are closed 2-cells;
* `Published2.Links.EmbeddedGraph.cellGraph`: a cell graph as an official graph;
* `Published2.Links.EmbeddedGraph.isTwoCell_cellGraph`: it is a 2-cell embedding;
* `Published2.Links.EmbeddedGraph.isClosedTwoCell_of_mem_faces`: its faces;
* `Published2.Links.EmbeddedGraph.exists_cellGraph_eq_iff`: the official graphs that come from cell
  graphs.
-/

noncomputable section

open Filter Graph Metric Set Topology
open Published2.EmbeddedGraph
open scoped Manifold ContDiff

namespace Published2.Links.EmbeddedGraph

variable {S : Canon.MarkedSurface} {G : Graph S.carrier (Set S.carrier)} {U : Set S.carrier}

/-- The points of an edge form a closed set. -/
theorem isClosed_of_mem_edgeSet (hG : IsEmbedded G) {e : Set S.carrier} (he : e ∈ E(G)) :
    IsClosed e := by
  obtain ⟨x, y, hxy⟩ := (G.edge_mem_iff_exists_isLink e).1 he
  obtain ⟨γ, rfl, -⟩ := hG.exists_path hxy
  exact (isCompact_range γ.continuous).isClosed

/-- The points of an embedded graph form a closed set. -/
theorem isClosed_carrier (hG : IsEmbedded G) : IsClosed (carrier G) := by
  refine hG.finite_vertexSet.isClosed.union ?_
  rw [sUnion_eq_biUnion]
  exact hG.finite_edgeSet.isClosed_biUnion fun e he => isClosed_of_mem_edgeSet hG he

/-- A surface is locally connected. -/
theorem locallyConnectedSpace (S : Canon.MarkedSurface) : LocallyConnectedSpace S.carrier := by
  have : LocallyConnectedSpace (EuclideanHalfSpace 2) := by
    have hc : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} :=
      convex_halfSpace_ge (f := fun v : EuclideanSpace ℝ (Fin 2) => v 0)
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
    have := hc.locallyPathConnectedSpace
    exact inferInstanceAs (LocallyConnectedSpace {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0})
  exact ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S.carrier

/-- An open disc in a surface consists of interior points. -/
theorem image_subset_interior {φ : ℂ → S.carrier} (hφ : ContinuousOn φ (ball 0 1))
    (hi : InjOn φ (ball 0 1)) : φ '' ball 0 1 ⊆ S.interior := by
  rintro _ ⟨z, hz, rfl⟩
  let f : EuclideanSpace ℝ (Fin 2) → S.carrier := fun v =>
    φ (Homeomorph.unitBall (Manifold.planeToComplex v) : ball (0 : ℂ) 1)
  have hf : Continuous f := hφ.comp_continuous (by fun_prop) fun v => Subtype.coe_prop _
  have hfi : Function.Injective f := fun v w h => Manifold.planeToComplex.injective
    (Homeomorph.unitBall.injective (Subtype.ext (hi (Subtype.coe_prop _) (Subtype.coe_prop _) h)))
  have h := Manifold.isInteriorPoint_of_continuous_injective
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (I' := 𝓡∂ 2) hf hfi
    (x := Manifold.planeToComplex.symm (Homeomorph.unitBall.symm ⟨z, hz⟩))
    BoundarylessManifold.isInteriorPoint
  rwa [show f (Manifold.planeToComplex.symm (Homeomorph.unitBall.symm ⟨z, hz⟩)) = φ z by
    simp [f]] at h

/-- **Cells are closed 2-cells.**  The cells of the proofs, for the points of a graph embedded in a
marked surface, are the faces of the graph that are closed 2-cells. -/
theorem isCell_iff_isClosedTwoCell (hG : IsEmbedded G) :
    S.IsCell (carrier G) U ↔ IsClosedTwoCell G U := by
  constructor
  · intro h
    have h' := h
    obtain ⟨hU, hUΓ, g, hg, hgi, rfl, hgS⟩ := h'
    have h0 : g 0 ∈ g '' ball 0 1 := mem_image_of_mem g (mem_ball_self one_pos)
    refine ⟨⟨g 0, (hUΓ h0).2, ?_⟩, fun z => g z, ?_, ?_⟩
    · refine (h.subset_of_inter isPreconnected_connectedComponentIn
        (disjoint_left.2 fun x hx => connectedComponentIn_subset _ _ hx)
        ⟨_, mem_connectedComponentIn (hUΓ h0).2, h0⟩).antisymm
        (h.isPreconnected.subset_connectedComponentIn h0 fun x hx => (hUΓ hx).2)
    · have : CompactSpace (closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
      exact (continuousOn_iff_continuous_domRestrict.1 hg).isClosedEmbedding
        (injOn_iff_injective.1 hgi) |>.isEmbedding
    · ext x
      exact ⟨fun ⟨z, hz, hx⟩ => ⟨z, hz, hx⟩,
        fun ⟨z, hz, hx⟩ => ⟨⟨z, ball_subset_closedBall hz⟩, hz, hx⟩⟩
  · rintro ⟨⟨x, hx, rfl⟩, φ, hφ, hφU⟩
    have := locallyConnectedSpace S
    let g : ℂ → S.carrier := Function.extend Subtype.val φ fun _ => x
    have hgφ : ∀ z : closedBall (0 : ℂ) 1, g z = φ z := Subtype.val_injective.extend_apply φ _
    have hg : ContinuousOn g (closedBall 0 1) :=
      continuousOn_iff_continuous_domRestrict.2 (hφ.continuous.congr fun z => (hgφ z).symm)
    have hgi : InjOn g (closedBall 0 1) := fun z hz w hw h => by
      rw [hgφ ⟨z, hz⟩, hgφ ⟨w, hw⟩] at h
      exact congrArg Subtype.val (hφ.injective h)
    have hgU : g '' ball 0 1 = connectedComponentIn (carrier G)ᶜ x := by
      rw [← hφU]
      ext y
      exact ⟨fun ⟨z, hz, h⟩ => ⟨⟨z, ball_subset_closedBall hz⟩, hz, (hgφ _).symm.trans h⟩,
        fun ⟨z, hz, h⟩ => ⟨z, hz, (hgφ z).trans h⟩⟩
    refine ⟨(isClosed_carrier hG).isOpen_compl.connectedComponentIn, fun y hy =>
      ⟨image_subset_interior (hg.mono ball_subset_closedBall) (hgi.mono ball_subset_closedBall)
        (hgU ▸ hy), connectedComponentIn_subset _ _ hy⟩, g, hg, hgi, hgU, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    by_contra hn
    have hz' := sphere_subset_closedBall hz
    have hcl : g z ∈ closure (g '' ball 0 1) :=
      (hg z hz').mono ball_subset_closedBall |>.mem_closure_image
        ((closure_ball (0 : ℂ) one_ne_zero).symm ▸ hz')
    have hsub : insert (g z) (g '' ball 0 1) ⊆ connectedComponentIn (carrier G)ᶜ x := by
      refine IsPreconnected.subset_connectedComponentIn ?_
        (mem_insert_of_mem _ (hgU ▸ mem_connectedComponentIn hx))
        (insert_subset hn (hgU ▸ connectedComponentIn_subset _ _))
      exact (hgU ▸ isPreconnected_connectedComponentIn).subset_closure (subset_insert _ _)
        (insert_subset hcl subset_closure)
    obtain ⟨w, hw, he⟩ := hgU ▸ hsub (mem_insert _ _)
    obtain rfl := hgi (ball_subset_closedBall hw) hz' he
    exact (mem_ball.1 hw).ne hz

variable (A : S.CellGraph)

/-- A point inside an edge lies on no other edge. -/
theorem eq_of_mem_edge {i j : Fin A.numEdges} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : A.edge i t ∈ A.edge j '' Icc 0 1) : i = j := by
  obtain ⟨s, hs, he⟩ := h
  have hv := (A.mapsTo i ht).2
  have hs' : s ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
    · rintro rfl
      exact hv (he ▸ A.zero_mem j)
    · rintro rfl
      exact hv (he ▸ A.one_mem j)
  by_contra hij
  exact (A.disjoint hij).notMem_of_mem_left (mem_image_of_mem _ ht) ⟨s, hs', he⟩

/-- The official graph of a cell graph: it has the same vertices, and its edges are the sets of
points of the edges. -/
def cellGraph : Graph S.carrier (Set S.carrier) where
  vertexSet := A.vertices
  IsLink e x y := ∃ i, e = A.edge i '' Icc 0 1 ∧
    (x = A.edge i 0 ∧ y = A.edge i 1 ∨ x = A.edge i 1 ∧ y = A.edge i 0)
  isLink_symm e _ := ⟨fun x y ⟨i, he, h⟩ => ⟨i, he, h.symm.imp And.symm And.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨i, rfl, h⟩ ⟨j, he, h'⟩
    have ht : (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    obtain rfl : i = j := eq_of_mem_edge A ht (he ▸ mem_image_of_mem _ (Ioo_subset_Icc_self ht))
    grind
  left_mem_of_isLink := by
    rintro e x y ⟨i, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    exacts [A.zero_mem i, A.one_mem i]

/-- The edges of the official graph are the closed edges of the cell graph. -/
theorem mem_edgeSet_cellGraph {e : Set S.carrier} :
    e ∈ E(cellGraph A) ↔ ∃ i, e = A.edge i '' Icc 0 1 :=
  ⟨fun ⟨_, _, i, h, _⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨_, _, i, h, .inl ⟨rfl, rfl⟩⟩⟩

/-- A point of a closed edge is inside the edge or a vertex, one of its ends. -/
theorem mem_Ioo_or_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Ioo (0 : ℝ) 1 ∨ t = 0 ∨ t = 1 := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · exact .inr (.inl h.symm)
  rcases eq_or_lt_of_le ht.2 with h' | h'
  exacts [.inr (.inr h'), .inl ⟨h, h'⟩]

/-- The official graph has the same points. -/
theorem carrier_cellGraph : carrier (cellGraph A) = A.graph := by
  refine (union_subset A.vertices_subset (sUnion_subset fun e he => ?_)).antisymm
    (A.cover.trans (union_subset_union_right _ (iUnion_subset fun i => ?_)))
  · obtain ⟨i, rfl⟩ := (mem_edgeSet_cellGraph A).1 he
    rintro _ ⟨t, ht, rfl⟩
    rcases mem_Ioo_or_eq ht with h | rfl | rfl
    exacts [(A.mapsTo i h).1, A.vertices_subset (A.zero_mem i), A.vertices_subset (A.one_mem i)]
  · exact subset_sUnion_of_subset _ _ (image_mono Ioo_subset_Icc_self)
      ((mem_edgeSet_cellGraph A).2 ⟨i, rfl⟩)

/-- An edge of a cell graph is a simple arc. -/
theorem exists_path (i : Fin A.numEdges) : ∃ γ : Path (A.edge i 0) (A.edge i 1),
    range γ = A.edge i '' Icc 0 1 ∧ Function.Injective γ :=
  ⟨⟨⟨fun t => A.edge i t, (A.continuousOn i).comp_continuous continuous_subtype_val Subtype.prop⟩,
    rfl, rfl⟩, by rw [image_eq_range]; rfl, fun s t h => Subtype.ext (A.injOn i s.2 t.2 h)⟩

/-- A cell graph is embedded. -/
theorem isEmbedded_cellGraph : IsEmbedded (cellGraph A) where
  finite_vertexSet := A.vertices.finite_toSet
  finite_edgeSet := (finite_range fun i => A.edge i '' Icc 0 1).subset fun e he =>
    let ⟨i, h⟩ := (mem_edgeSet_cellGraph A).1 he
    ⟨i, h.symm⟩
  exists_path := by
    rintro e x y ⟨i, rfl, h⟩
    obtain ⟨γ, hγ, hi⟩ := exists_path A i
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
    · exact ⟨γ, hγ, hi.injOn, hi.injOn⟩
    · have hi' : Function.Injective γ.symm := hi.comp unitInterval.symm_bijective.injective
      exact ⟨γ.symm, γ.symm_range.trans hγ, hi'.injOn, hi'.injOn⟩
  eq_or_eq_of_mem := by
    rintro e x y z ⟨i, rfl, h⟩ hz ⟨t, ht, rfl⟩
    have : t = 0 ∨ t = 1 := (mem_Ioo_or_eq ht).resolve_left fun h => (A.mapsTo i h).2 hz
    grind
  inter_subset := by
    intro e f he hf hne x hx
    obtain ⟨i, rfl⟩ := (mem_edgeSet_cellGraph A).1 he
    obtain ⟨j, rfl⟩ := (mem_edgeSet_cellGraph A).1 hf
    obtain ⟨⟨t, ht, rfl⟩, hj⟩ := hx
    rcases mem_Ioo_or_eq ht with h | rfl | rfl
    · obtain rfl := eq_of_mem_edge A h hj
      exact absurd rfl hne
    exacts [A.zero_mem i, A.one_mem i]

/-- The faces of the official graph are the cells. -/
theorem mem_faces_cellGraph : U ∈ faces (cellGraph A) ↔ S.IsCell A.graph U := by
  rw [← carrier_cellGraph]
  refine ⟨?_, fun h => ((isCell_iff_isClosedTwoCell (isEmbedded_cellGraph A)).1 h).1⟩
  rintro ⟨x, hx, rfl⟩
  have hx' : x ∉ A.graph := carrier_cellGraph A ▸ hx
  obtain ⟨U, hU, hxU⟩ := A.exists_cell x hx'
  rw [← carrier_cellGraph] at hU
  obtain ⟨y, hy, rfl⟩ := ((isCell_iff_isClosedTwoCell (isEmbedded_cellGraph A)).1 hU).1
  rwa [← connectedComponentIn_eq hxU]

/-- **Cell graphs are cellularly embedded.**  The graph of a cell graph of the proofs is a 2-cell
embedding in the official sense. -/
theorem isTwoCell_cellGraph : IsTwoCell (cellGraph A) where
  toIsEmbedded := isEmbedded_cellGraph A
  nonempty_homeomorph F hF := by
    have hcell := carrier_cellGraph A ▸ (mem_faces_cellGraph A).1 hF
    obtain ⟨-, φ, hφ, rfl⟩ := (isCell_iff_isClosedTwoCell (isEmbedded_cellGraph A)).1 hcell
    have hr : range (φ ∘ inclusion ball_subset_closedBall) = φ '' {z | (z : ℂ) ∈ ball 0 1} := by
      rw [range_comp, range_inclusion]
    exact ⟨(Homeomorph.setCongr hr.symm).trans
      (hφ.comp (.inclusion ball_subset_closedBall)).toHomeomorph.symm⟩

/-- The faces of a cell graph are closed 2-cells with at most one marked point. -/
theorem isClosedTwoCell_of_mem_faces (hU : U ∈ faces (cellGraph A)) :
    IsClosedTwoCell (cellGraph A) U ∧ ((S.marked : Set S.carrier) ∩ U).Subsingleton := by
  have h := (mem_faces_cellGraph A).1 hU
  exact ⟨(isCell_iff_isClosedTwoCell (isEmbedded_cellGraph A)).1 (carrier_cellGraph A ▸ h),
    A.marked_cell U h⟩

/-! ### The graphs that come from cell graphs -/

section Converse

variable {γ : ℝ → S.carrier} {e : Set S.carrier} {t : ℝ}

/-- An inner point of a smooth edge is no vertex. -/
theorem notMem_vertexSet (hG : IsEmbedded G) (h : IsSmoothArc γ) (he : γ '' Icc 0 1 = e)
    (hl : G.IsLink e (γ 0) (γ 1)) (ht : t ∈ Ioo (0 : ℝ) 1) : γ t ∉ V(G) := fun hv => by
  have ht' := Ioo_subset_Icc_self ht
  rcases hG.eq_or_eq_of_mem hl hv (he ▸ mem_image_of_mem γ ht') with h' | h'
  · exact ht.1.ne' (h.injOn ht' (left_mem_Icc.2 zero_le_one) h')
  · exact ht.2.ne (h.injOn ht' (right_mem_Icc.2 zero_le_one) h')

/-- The inside of a smooth edge consists of its points that are no vertices. -/
theorem image_Ioo_eq (hG : IsEmbedded G) (h : IsSmoothArc γ) (he : γ '' Icc 0 1 = e)
    (hl : G.IsLink e (γ 0) (γ 1)) : γ '' Ioo 0 1 = e \ V(G) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨he ▸ mem_image_of_mem γ (Ioo_subset_Icc_self ht), notMem_vertexSet hG h he hl ht⟩
  · rintro x ⟨hx, hv⟩
    obtain ⟨t, ht, rfl⟩ := he ▸ hx
    rcases mem_Ioo_or_eq ht with h' | rfl | rfl
    exacts [mem_image_of_mem γ h', absurd hl.left_mem hv, absurd hl.right_mem hv]

/-- **The sides of a smooth edge of an embedded graph.** -/
theorem exists_sides (hG : IsEmbedded G) (h : IsSmoothArc γ) (he : γ '' Icc 0 1 = e)
    (hl : G.IsLink e (γ 0) (γ 1)) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ N P Q : Set S.carrier, IsOpen N ∧ γ t ∈ N ∧ N ∩ carrier G ⊆ γ '' Ioo 0 1 ∧
      IsPreconnected P ∧ IsPreconnected Q ∧ N \ carrier G = P ∪ Q ∧
      N ∩ carrier G ⊆ closure P ∩ closure Q ∧ (γ t ∈ S.boundary → P = Q) := by
  have hin := image_Ioo_eq hG h he hl
  have hclosed : IsClosed (V(G) ∪ ⋃ f ∈ E(G) \ {e}, f) := hG.finite_vertexSet.isClosed.union
    ((hG.finite_edgeSet.subset sdiff_subset).isClosed_biUnion fun f hf =>
      isClosed_of_mem_edgeSet hG hf.1)
  have hmem : γ '' Ioo 0 1 ⊆ (V(G) ∪ ⋃ f ∈ E(G) \ {e}, f)ᶜ := by
    rintro x hx (hv | hf)
    · exact (hin ▸ hx).2 hv
    · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 hf
      exact (hin ▸ hx).2 (hG.inter_subset hl.edge_mem hf.1 (Ne.symm hf.2) ⟨(hin ▸ hx).1, hxf⟩)
  obtain ⟨N, P, Q, hN, htN, hNO, hP, hQ, hPQ, hcl, hb⟩ :=
    h.exists_sides ht (hclosed.isOpen_compl.mem_nhds (hmem (mem_image_of_mem γ ht)))
  have hNG : N ∩ carrier G = N ∩ γ '' Ioo 0 1 := by
    refine Subset.antisymm (fun x hx => ⟨hx.1, ?_⟩) fun x hx => ⟨hx.1, .inr ⟨e, hl.edge_mem,
      (hin ▸ hx.2).1⟩⟩
    have hxO := hNO hx.1
    rcases hx.2 with hv | ⟨f, hf, hxf⟩
    · exact absurd (.inl hv) hxO
    · by_cases hfe : f = e
      · exact hin ▸ ⟨hfe ▸ hxf, fun hv => hxO (.inl hv)⟩
      · exact absurd (.inr (mem_iUnion₂.2 ⟨f, ⟨hf, hfe⟩, hxf⟩)) hxO
  refine ⟨N, P, Q, hN, htN, hNG ▸ inter_subset_right, hP, hQ, ?_, hNG ▸ hcl, hb⟩
  rw [← sdiff_self_inter, hNG, sdiff_self_inter, hPQ]

/-- A cell beside one point of a smooth edge is beside all. -/
theorem mem_closure_of_mem_closure (hG : IsEmbedded G) (h : IsSmoothArc γ)
    (he : γ '' Icc 0 1 = e) (hl : G.IsLink e (γ 0) (γ 1)) (hU : S.IsCell (carrier G) U) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hsU : γ s ∈ closure U) (ht : t ∈ Ioo (0 : ℝ) 1) :
    γ t ∈ closure U := by
  have hc {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : ContinuousAt γ r :=
    h.continuousOn.continuousAt (Icc_mem_nhds hr.1 hr.2)
  suffices Ioo (0 : ℝ) 1 ⊆ {r | r ∈ Ioo (0 : ℝ) 1 ∧ γ r ∈ closure U} from (this ht).2
  refine isPreconnected_Ioo.subset_of_closure_inter_subset (isOpen_iff_mem_nhds.2 ?_)
    ⟨s, hs, hs, hsU⟩ ?_
  · rintro r ⟨hr, hrU⟩
    obtain ⟨N, P, Q, hN, hrN, -, hP, hQ, hPQ, hcl, -⟩ := exists_sides hG h he hl hr
    have hNU : N ∩ carrier G ⊆ closure U := by
      obtain ⟨x, hxN, hxU⟩ := mem_closure_iff.1 hrU N hN hrN
      have hsub {R : Set S.carrier} (hR : IsPreconnected R) (hRN : R ⊆ N \ carrier G)
          (hxR : x ∈ R) : closure R ⊆ closure U := closure_mono
        (hU.subset_of_inter hR (disjoint_left.2 fun y hy => (hRN hy).2) ⟨x, hxR, hxU⟩)
      rcases hPQ.subset ⟨hxN, (hU.2.1 hxU).2⟩ with hx | hx
      · exact hcl.trans (inter_subset_left.trans (hsub hP (hPQ ▸ subset_union_left) hx))
      · exact hcl.trans (inter_subset_right.trans (hsub hQ (hPQ ▸ subset_union_right) hx))
    filter_upwards [Ioo_mem_nhds hr.1 hr.2, (hc hr).preimage_mem_nhds (hN.mem_nhds hrN)]
      with q hq hqN
    exact ⟨hq, hNU ⟨hqN, .inr ⟨e, hl.edge_mem, he ▸ mem_image_of_mem γ (Ioo_subset_Icc_self hq)⟩⟩⟩
  · rintro r ⟨hr, hr'⟩
    refine ⟨hr', isClosed_closure.closure_subset ((hc hr').continuousWithinAt.mem_closure hr ?_)⟩
    exact fun q hq => hq.2

/-- An embedded graph with smooth edges has finitely many cells. -/
theorem finite_cells (hG : IsEmbedded G) (hE : ∀ e ∈ E(G), ∃ γ : ℝ → S.carrier,
      IsSmoothArc γ ∧ γ '' Icc 0 1 = e ∧ G.IsLink e (γ 0) (γ 1)) :
    {U | S.IsCell (carrier G) U}.Finite := by
  have ht : (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  choose γ hγ hγe hγl using hE
  refine (hG.finite_edgeSet.biUnion' (t := fun e he => {U | S.IsCell (carrier G) U ∧
    γ e he 2⁻¹ ∈ closure U}) fun e he => ?_).subset fun U hU => ?_
  · -- at most two cells are beside an edge
    obtain ⟨N, P, Q, hN, htN, -, hP, hQ, hPQ, -, -⟩ :=
      exists_sides hG (hγ e he) (hγe e he) (hγl e he) ht
    have hR {R : Set S.carrier} (hR : IsPreconnected R) (hRN : R ⊆ N \ carrier G) :
        {U | S.IsCell (carrier G) U ∧ (R ∩ U).Nonempty}.Subsingleton := by
      rintro U ⟨hU, hUR⟩ U' ⟨hU', x, hxR, hxU'⟩
      exact hU.eq_of_inter hU'
        ⟨x, hU.subset_of_inter hR (disjoint_left.2 fun y hy => (hRN hy).2) hUR hxR, hxU'⟩
    refine ((hR hP (hPQ ▸ subset_union_left)).finite.union
      (hR hQ (hPQ ▸ subset_union_right)).finite).subset ?_
    rintro U ⟨hU, htU⟩
    obtain ⟨x, hxN, hxU⟩ := mem_closure_iff.1 htU N hN htN
    exact (hPQ.subset ⟨hxN, (hU.2.1 hxU).2⟩).imp (fun h => ⟨hU, x, h, hxU⟩)
      fun h => ⟨hU, x, h, hxU⟩
  · -- every cell is beside an edge
    obtain ⟨-, -, g, hg, hgi, rfl, hgS⟩ := id hU
    obtain ⟨z, hz, hzV⟩ : ∃ z ∈ sphere (0 : ℂ) 1, g z ∉ V(G) := by
      have hinf : (sphere (0 : ℂ) 1).Infinite :=
        (isPreconnected_sphere (by simp [Complex.rank_real_complex]) _ _).infinite_of_nontrivial
          ⟨1, by simp, -1, by simp, by norm_num⟩
      by_contra! hV
      exact (hinf.image (hgi.mono sphere_subset_closedBall)) (hG.finite_vertexSet.subset
        (image_subset_iff.2 hV))
    obtain ⟨e, he, hze⟩ := (hgS (mem_image_of_mem g hz)).resolve_left hzV
    obtain ⟨s, hs, hsz⟩ := (image_Ioo_eq hG (hγ e he) (hγe e he) (hγl e he)).superset ⟨hze, hzV⟩
    refine mem_iUnion₂.2 ⟨e, he, hU, mem_closure_of_mem_closure hG (hγ e he) (hγe e he) (hγl e he)
      hU hs (hsz ▸ ?_) ht⟩
    exact (hg z (sphere_subset_closedBall hz)).mono ball_subset_closedBall |>.mem_closure_image
      ((closure_ball (0 : ℂ) one_ne_zero).symm ▸ sphere_subset_closedBall hz)

end Converse

/-- **The graphs that come from cell graphs.**  A graph on a marked surface is that of a cell graph
of the proofs exactly when it is a 2-cell embedding, its edges are smooth arcs with two different
ends, the marked points on it are vertices, and its faces are closed 2-cells with at most one marked
point. -/
theorem exists_cellGraph_eq_iff : (∃ A : S.CellGraph, cellGraph A = G) ↔ IsTwoCell G ∧
    (∀ e ∈ E(G), ∃ γ : ℝ → S.carrier,
      IsSmoothArc γ ∧ γ '' Icc 0 1 = e ∧ G.IsLink e (γ 0) (γ 1)) ∧
    (∀ p ∈ S.marked, p ∈ carrier G → p ∈ V(G)) ∧
    ∀ U ∈ faces G, IsClosedTwoCell G U ∧ ((S.marked : Set S.carrier) ∩ U).Subsingleton := by
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨isTwoCell_cellGraph A, fun e he => ?_, fun p hp hpA =>
      A.marked_mem p hp (carrier_cellGraph A ▸ hpA), fun U => isClosedTwoCell_of_mem_faces A⟩
    obtain ⟨i, rfl⟩ := (mem_edgeSet_cellGraph A).1 he
    exact ⟨A.edge i, ⟨A.continuousOn i, A.injOn i, A.contMDiffOn i, A.immersion i,
      A.interior_or_boundary i⟩, rfl, i, rfl, .inl ⟨rfl, rfl⟩⟩
  · rintro ⟨⟨hG, -⟩, hE, hm, hF⟩
    have hfin := finite_cells hG hE
    choose γ hγ hγe hγl using hE
    let n := hG.finite_edgeSet.toFinset.card
    let φ : Fin n ≃ E(G) := (hG.finite_edgeSet.toFinset.equivFin.symm).trans
      (Equiv.setCongr (by ext; simp) : {x // x ∈ hG.finite_edgeSet.toFinset} ≃ E(G))
    have hin (i : Fin n) := image_Ioo_eq hG (hγ _ (φ i).2) (hγe _ _) (hγl _ _)
    let A : S.CellGraph := {
      graph := carrier G
      vertices := hG.finite_vertexSet.toFinset
      numEdges := n
      edge := fun i => γ (φ i) (φ i).2
      vertices_subset := hG.finite_vertexSet.coe_toFinset.subset.trans subset_union_left
      marked_mem := by simpa using hm
      continuousOn := fun i => (hγ _ _).continuousOn
      injOn := fun i => (hγ _ _).injOn
      zero_mem := fun i => by simpa using (hγl _ _).left_mem
      one_mem := fun i => by simpa using (hγl _ _).right_mem
      mapsTo := fun i t ht => by
        have := (hin i).subset (mem_image_of_mem _ ht)
        exact ⟨.inr ⟨_, (φ i).2, this.1⟩, by simpa using this.2⟩
      contMDiffOn := fun i => (hγ _ _).contMDiffOn
      immersion := fun i => (hγ _ _).immersion
      interior_or_boundary := fun i => (hγ _ _).interior_or_boundary
      disjoint := fun i j hij => disjoint_left.2 fun x hx hx' => by
        have hx := (hin i).subset hx
        exact hx.2 (hG.inter_subset (φ i).2 (φ j).2 (fun e => hij (φ.injective (Subtype.ext e)))
          ⟨hx.1, ((hin j).subset hx').1⟩)
      cover := by
        rw [Finite.coe_toFinset]
        rintro x (hx | ⟨e, he, hx⟩)
        · exact .inl hx
        · refine or_iff_not_imp_left.2 fun hv => mem_iUnion.2 ⟨φ.symm ⟨e, he⟩, ?_⟩
          rw [hin, φ.apply_symm_apply]
          exact ⟨hx, hv⟩
      sides := fun i x hx => by
        obtain ⟨t, ht, rfl⟩ := hx
        obtain ⟨N, P, Q, hN, htN, hNG, hP, hQ, hPQ, hcl, hb⟩ :=
          exists_sides hG (hγ _ (φ i).2) (hγe _ _) (hγl _ _) ht
        have h := hcl ⟨htN, .inr ⟨_, (φ i).2, ((hin i).subset (mem_image_of_mem _ ht)).1⟩⟩
        exact ⟨N, P, Q, hN, htN, hNG, hP, hQ, hPQ, h.1, h.2, hb⟩
      exists_cell := fun x hx => ⟨_, (isCell_iff_isClosedTwoCell hG).2
        (hF _ (mem_image_of_mem _ hx)).1, mem_connectedComponentIn hx⟩
      finite_cells := hfin
      marked_cell := fun U hU => (hF U ((isCell_iff_isClosedTwoCell hG).1 hU).1).2 }
    refine ⟨A, Graph.ext hG.finite_vertexSet.coe_toFinset fun e x y => ⟨?_, fun h => ?_⟩⟩
    · rintro ⟨i, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (hγe _ (φ i).2).symm ▸ hγl _ _
      · exact (hγe _ (φ i).2).symm ▸ (hγl _ _).symm
    · obtain ⟨i, hi⟩ := φ.surjective ⟨e, h.edge_mem⟩
      obtain rfl : (φ i : Set S.carrier) = e := congrArg Subtype.val hi
      exact ⟨i, (hγe _ _).symm, h.eq_and_eq_or_eq_and_eq (hγl _ _)⟩

end Published2.Links.EmbeddedGraph
