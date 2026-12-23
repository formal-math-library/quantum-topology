/-
Segment graphs on a surface and the official 2-cell embedded graphs.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Graph
import Canon.Published2.EmbeddedGraph

/-!
# Segment graphs

`Canon.IsSegmentGraph G E` says that the finitely many segments `G`, each straight in a chart, join
the points of the finite set `E`, and that the complement consists of open discs.  These are the
graphs that are 2-cell embedded in the official sense, have straight edges, and have at least one
vertex, but none without an edge.

## Main result

* `Published2.Links.SegmentGraph.isSegmentGraph_iff`: this characterisation.
-/

open Set Metric Graph
open Canon (ChartSegment IsSegmentGraph)
open Published2.EmbeddedGraph
open scoped Manifold

namespace Published2.Links.SegmentGraph

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- The graph `Γ` has the vertices `E` and the segments `G` as edges. -/
def IsGraphOf (Γ : Graph X (Set X)) (G : Set (ChartSegment X)) (E : Set X) : Prop :=
  V(Γ) = E ∧ ∀ e x y, Γ.IsLink e x y ↔ ∃ s ∈ G, e = s.carrier ∧
    (x = s.point 0 ∧ y = s.point 1 ∨ x = s.point 1 ∧ y = s.point 0)

variable {Γ : Graph X (Set X)} {G : Set (ChartSegment X)} {E : Set X}

/-- The edges of the graph are the segments. -/
theorem IsGraphOf.mem_edgeSet (h : IsGraphOf Γ G E) {e : Set X} :
    e ∈ E(Γ) ↔ ∃ s ∈ G, e = s.carrier := by
  rw [Γ.edge_mem_iff_exists_isLink]
  exact ⟨fun ⟨x, y, hxy⟩ => let ⟨s, hs, he, _⟩ := (h.2 e x y).1 hxy; ⟨s, hs, he⟩,
    fun ⟨s, hs, he⟩ => ⟨_, _, (h.2 e _ _).2 ⟨s, hs, he, .inl ⟨rfl, rfl⟩⟩⟩⟩

/-- The points of the graph are those of the segments. -/
theorem IsGraphOf.carrier_eq (h : IsGraphOf Γ G E) (hE : E ⊆ ChartSegment.carriers G) :
    carrier Γ = ChartSegment.carriers G := by
  refine (union_subset (h.1 ▸ hE) (sUnion_subset fun e he => ?_)).antisymm fun x hx => .inr ?_
  · obtain ⟨s, hs, rfl⟩ := h.mem_edgeSet.1 he
    exact ChartSegment.carrier_subset_carriers hs
  · obtain ⟨s, hs, hx⟩ := ChartSegment.mem_carriers.1 hx
    exact ⟨_, h.mem_edgeSet.2 ⟨s, hs, rfl⟩, hx⟩

/-- A point of a segment is an end or inside. -/
theorem mem_Ioo_or_eq_end {s : ChartSegment X} {x : X} (hx : x ∈ s.carrier) :
    x ∈ s.point '' Ioo 0 1 ∨ x = s.point 0 ∨ x = s.point 1 := by
  obtain ⟨t, ht, rfl⟩ := hx
  rcases ht.1.eq_or_lt with rfl | h0
  · exact .inr (.inl rfl)
  rcases ht.2.eq_or_lt with rfl | h1
  · exact .inr (.inr rfl)
  · exact .inl ⟨t, ⟨h0, h1⟩, rfl⟩

/-- Two segments of a segment graph with the same points agree. -/
theorem injOn_carrier (h : IsSegmentGraph G E) : InjOn ChartSegment.carrier G := by
  intro s hs t ht he
  by_contra hne
  have hm : s.point 2⁻¹ ∈ s.point '' Ioo 0 1 := ⟨_, by norm_num, rfl⟩
  have hc : s.point 2⁻¹ ∈ s.carrier := image_mono Ioo_subset_Icc_self hm
  exact disjoint_left.1 (h.ends s hs).2.2 hm (h.inter_subset s hs t ht hne ⟨hc, he ▸ hc⟩)

/-- The official graph of a segment graph. -/
def ofSegments (h : IsSegmentGraph G E) : Graph X (Set X) where
  vertexSet := E
  IsLink e x y := ∃ s ∈ G, e = s.carrier ∧
    (x = s.point 0 ∧ y = s.point 1 ∨ x = s.point 1 ∧ y = s.point 0)
  isLink_symm e _ := ⟨fun x y ⟨s, hs, he, h⟩ => ⟨s, hs, he, h.symm.imp And.symm And.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨s, hs, rfl, h1⟩ ⟨t, ht, he, h2⟩
    obtain rfl := injOn_carrier h hs ht he
    grind
  left_mem_of_isLink := by
    rintro e x y ⟨s, hs, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    exacts [(h.ends s hs).1, (h.ends s hs).2.1]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- Around each point off the graph the condition of the proofs gives its face. -/
theorem eq_connectedComponentIn {K C : Set X} {x : X} (hC : IsOpen C) (hx : x ∈ C)
    (hh : Nonempty (C ≃ₜ ℝ × ℝ)) (hd : Disjoint C K) (hcl : closure C \ C ⊆ K) :
    connectedComponentIn Kᶜ x = C := by
  obtain ⟨e⟩ := hh
  have hc : IsPreconnected C := by
    rw [isPreconnected_iff_preconnectedSpace]
    exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  refine subset_antisymm ?_
    (hc.subset_connectedComponentIn hx (subset_compl_iff_disjoint_right.2 hd))
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hC
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (fun y hy => ?_)
    ⟨x, mem_connectedComponentIn (disjoint_left.1 hd hx), hx⟩
  by_cases hyC : y ∈ C
  · exact .inl hyC
  · exact .inr fun hy' => connectedComponentIn_subset _ _ hy (hcl ⟨hy', hyC⟩)

/-- The plane and the open disc. -/
noncomputable def discHomeomorph : ℝ × ℝ ≃ₜ ball (0 : ℂ) 1 :=
  Complex.equivRealProdCLM.toHomeomorph.symm.trans Homeomorph.unitBall

/-- **Segment graphs are 2-cell embeddings with straight edges.** Finitely many segments `G`, each
straight in a chart of the surface, form a segment graph with the vertices `E` exactly when no two
of them have the same points, `E` is not empty and consists of points of the segments, and the graph
with the vertices `E` and the edges `G` is 2-cell embedded in the official sense. -/
theorem isSegmentGraph_iff [T2Space X] : IsSegmentGraph G E ↔ G.Finite ∧
    InjOn ChartSegment.carrier G ∧ E.Nonempty ∧ E ⊆ ChartSegment.carriers G ∧
      ∃ Γ, IsGraphOf Γ G E ∧ IsTwoCell Γ := by
  constructor
  · intro h
    have hΓ : IsGraphOf (ofSegments h) G E := ⟨rfl, fun _ _ _ => Iff.rfl⟩
    refine ⟨h.finite, injOn_carrier h, h.nonempty_vertices, h.subset_carriers, ofSegments h, hΓ,
      { finite_vertexSet := h.finite_vertices
        finite_edgeSet := ?_
        exists_path := ?_
        eq_or_eq_of_mem := ?_
        inter_subset := ?_
        nonempty_homeomorph := ?_ }⟩
    · exact (h.finite.image ChartSegment.carrier).subset fun e he =>
        let ⟨s, hs, he⟩ := hΓ.mem_edgeSet.1 he
        ⟨s, hs, he.symm⟩
    · rintro e x y ⟨s, hs, rfl, hxy⟩
      let γ : Path (s.point 0) (s.point 1) :=
        ⟨⟨fun t => s.point t, s.contMDiff_point.continuous.comp continuous_subtype_val⟩, rfl, rfl⟩
      have hγ : range γ = s.carrier := by rw [ChartSegment.carrier, image_eq_range]; rfl
      have hi : Function.Injective γ := s.injective_point.comp Subtype.val_injective
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hxy
      · exact ⟨γ, hγ, hi.injOn, hi.injOn⟩
      · have hi' : Function.Injective γ.symm := hi.comp unitInterval.symm_bijective.injective
        exact ⟨γ.symm, γ.symm_range.trans hγ, hi'.injOn, hi'.injOn⟩
    · rintro e x y z ⟨s, hs, rfl, hxy⟩ hz hzs
      have := (mem_Ioo_or_eq_end hzs).resolve_left (disjoint_right.1 (h.ends s hs).2.2 hz)
      grind
    · intro e f he hf hne
      obtain ⟨s, hs, rfl⟩ := hΓ.mem_edgeSet.1 he
      obtain ⟨t, ht, rfl⟩ := hΓ.mem_edgeSet.1 hf
      exact h.inter_subset s hs t ht fun h => hne (h ▸ rfl)
    · rintro _ ⟨x, hx, rfl⟩
      rw [hΓ.carrier_eq h.subset_carriers] at hx ⊢
      obtain ⟨C, hC, hxC, ⟨e⟩, hd, hcl⟩ := h.exists_plane x hx
      rw [eq_connectedComponentIn hC hxC ⟨e⟩ hd hcl]
      exact ⟨e.trans discHomeomorph⟩
  · rintro ⟨hG, hi, hE, hEG, Γ, hΓ, h⟩
    have hlink : ∀ s ∈ G, Γ.IsLink s.carrier (s.point 0) (s.point 1) := fun s hs =>
      (hΓ.2 _ _ _).2 ⟨s, hs, rfl, .inl ⟨rfl, rfl⟩⟩
    refine ⟨hG, hΓ.1 ▸ h.finite_vertexSet, hE, hEG, fun s hs => ?_, fun s hs t ht hst => ?_,
      fun x hx => ?_⟩
    · refine ⟨hΓ.1 ▸ (hlink s hs).left_mem, hΓ.1 ▸ (hlink s hs).right_mem, disjoint_left.2 ?_⟩
      rintro _ ⟨t, ht, rfl⟩ htE
      rcases h.eq_or_eq_of_mem (hlink s hs) (hΓ.1 ▸ htE) ⟨t, Ioo_subset_Icc_self ht, rfl⟩ with h | h
      · exact ht.1.ne' (s.injective_point h)
      · exact ht.2.ne (s.injective_point h)
    · exact hΓ.1 ▸ h.inter_subset (hlink s hs).edge_mem (hlink t ht).edge_mem (hi.ne hs ht hst)
    · have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
      have hcl : IsClosed (ChartSegment.carriers G) := (ChartSegment.isCompact_carriers hG).isClosed
      obtain ⟨e⟩ := h.nonempty_homeomorph (connectedComponentIn (ChartSegment.carriers G)ᶜ x)
        ⟨x, (hΓ.carrier_eq hEG).symm ▸ hx, by rw [hΓ.carrier_eq hEG]⟩
      refine ⟨_, hcl.isOpen_compl.connectedComponentIn, mem_connectedComponentIn hx,
        ⟨e.trans discHomeomorph.symm⟩,
        disjoint_left.2 fun y hy => connectedComponentIn_subset _ _ hy, fun y hy => ?_⟩
      by_contra hyG
      obtain ⟨z, hzy, hzx⟩ := mem_closure_iff.1 hy.1 _ hcl.isOpen_compl.connectedComponentIn
        (mem_connectedComponentIn hyG)
      refine hy.2 ?_
      rw [connectedComponentIn_eq hzx, ← connectedComponentIn_eq hzy]
      exact mem_connectedComponentIn hyG

end Published2.Links.SegmentGraph
