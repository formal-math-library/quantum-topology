import Canon.Lemmas.Surface.Curve
import Canon.Manifold3.TrivalentGraph
import Canon.Other.Proofs.TQFT.BHMV.ConformalBlocks
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Embedded trivalent graphs, parametrised and unparametrised

The proofs on conformal blocks use trivalent graphs whose edges are parametrised paths
(`Canon.EmbeddedTrivalentGraph`); the official notion `Manifold3.IsTrivalentGraph` records the
vertices, the edges as subsets of the space, and the incidences.  In a Hausdorff space the two are
the same for finite graphs: forgetting the parameters of a parametrised graph gives a trivalent
graph in the official sense, and every finite one arises in this way, with the same vertices,
edges and half-edges.

## Main definitions

* `Published2.Links.TrivalentGraph.IsPresentation`: a parametrised graph and a family of vertices
  and edges with incidences are the same graph.

## Main results

* `Published2.Links.TrivalentGraph.isTrivalentGraph_iff`: in a Hausdorff space the finite trivalent
  graphs are exactly the parametrised ones.
* `Published2.Links.TrivalentGraph.isTrivalentGraph_iff_of_circles`: the same in every space, when
  the circles of the parametrised graph are embedded.
* `Published2.Links.TrivalentGraph.exists_isTrivalentGraph`: in a Hausdorff space every parametrised
  graph gives a trivalent graph.
* `Published2.Links.TrivalentGraph.IsPresentation.carrier_eq`: the two graphs cover the same subset.
-/

noncomputable section

open Set Function Topology

namespace Published2.Links.TrivalentGraph

variable {X : Type*} [TopologicalSpace X] {V E : Type*}

/-- The parametrised trivalent graph `Γ` and the vertices `vert`, edges `edge` and incidences
`ends` are one graph: `a` matches the vertices, `b` matches the edges, an edge being the range of
its parametrised path, and `s` matches the half-edges: the `i`-th half-edge at the vertex `v` is
an end at this vertex of the edge `ends v i`, and different half-edges are different ends. -/
structure IsPresentation (Γ : Canon.EmbeddedTrivalentGraph X) (ends : V → Fin 3 → E)
    (vert : V → X) (edge : E → Set X) (a : V ≃ Fin Γ.numVertices) (b : E ≃ Fin Γ.numEdges)
    (s : V × Fin 3 → Fin Γ.numEdges × Bool) : Prop where
  vertex_eq : ∀ v, Γ.vertex (a v) = vert v
  range_edge : ∀ e, range (Γ.edge (b e)) = edge e
  injective : Injective s
  fst_eq : ∀ r, (s r).1 = b (ends r.1 r.2)
  endVertex_eq : ∀ r, Γ.endVertex (s r) = some (a r.1)

section parametrised

variable (Γ : Canon.EmbeddedTrivalentGraph X)

/-- The point of the space at an end of an edge is the vertex at this end. -/
theorem edge_end {h : Fin Γ.numEdges × Bool} {v : Fin Γ.numVertices} (hv : Γ.endVertex h = some v) :
    Γ.edge h.1 (bif h.2 then 1 else 0) = Γ.vertex v := by
  obtain ⟨⟨u, w⟩, he, rfl⟩ := Option.map_eq_some_iff.1 hv
  obtain ⟨h0, h1⟩ := Γ.edge_ends _ _ _ he
  cases h.2
  · exact h0
  · exact h1

/-- A point of an edge is a vertex at one of its ends or has a parameter inside the edge. -/
theorem exists_end_or_inside (e : Fin Γ.numEdges) (t : unitInterval) :
    (∃ (c : Bool) (v : Fin Γ.numVertices), Γ.endVertex (e, c) = some v ∧
        t = (bif c then 1 else 0)) ∨
      ∃ t', t' ≠ 1 ∧ (t' = 0 → Γ.ends e = none) ∧ Γ.edge e t' = Γ.edge e t := by
  rcases hne : Γ.ends e with _ | ⟨u, w⟩
  · right
    by_cases h1 : t = 1
    · exact ⟨0, zero_ne_one, fun _ => rfl, by rw [h1]; exact Γ.edge_closed e hne⟩
    · exact ⟨t, h1, fun _ => rfl, rfl⟩
  · by_cases h0 : t = 0
    · exact .inl ⟨false, u, by simp [Canon.EmbeddedTrivalentGraph.endVertex, hne], h0⟩
    by_cases h1 : t = 1
    · exact .inl ⟨true, w, by simp [Canon.EmbeddedTrivalentGraph.endVertex, hne], h1⟩
    · exact .inr ⟨t, h1, fun h => absurd h h0, rfl⟩

/-- A vertex lies on an edge exactly when it is at one of the ends of the edge. -/
theorem vertex_mem_range_iff (v : Fin Γ.numVertices) (e : Fin Γ.numEdges) :
    Γ.vertex v ∈ range (Γ.edge e) ↔ ∃ c, Γ.endVertex (e, c) = some v := by
  constructor
  · rintro ⟨t, ht⟩
    rcases exists_end_or_inside Γ e t with ⟨c, w, hw, rfl⟩ | ⟨t', h1, h0, ht'⟩
    · refine ⟨c, ?_⟩
      have := edge_end Γ hw
      rw [hw, Γ.vertex_injective (this.symm.trans ht)]
    · exact absurd (ht'.trans ht) (Γ.vertex_notMem e t' v h1 h0)
  · rintro ⟨c, hc⟩
    exact ⟨_, edge_end Γ hc⟩

/-- Two different edges meet at vertices only. -/
theorem range_inter_range_subset {e e' : Fin Γ.numEdges} (h : e ≠ e') :
    range (Γ.edge e) ∩ range (Γ.edge e') ⊆ range Γ.vertex := by
  rintro x ⟨⟨t, rfl⟩, t', ht'⟩
  rcases exists_end_or_inside Γ e t with ⟨c, w, hw, rfl⟩ | ⟨s, h1, h0, hs⟩
  · exact ⟨w, (edge_end Γ hw).symm⟩
  rcases exists_end_or_inside Γ e' t' with ⟨c, w, hw, rfl⟩ | ⟨s', h1', h0', hs'⟩
  · exact ⟨w, (edge_end Γ hw).symm.trans ht'⟩
  · exact absurd (Γ.injective e e' s s' h1 h0 h1' h0' (hs.trans (ht'.symm.trans hs'.symm))).1 h

/-- An edge is injective, but for its two end points. -/
theorem edge_eq (e : Fin Γ.numEdges) {t t' : unitInterval} (h : Γ.edge e t = Γ.edge e t') :
    t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0) := by
  have key : ∀ {t t' : unitInterval}, t ≠ 0 → t ≠ 1 → Γ.edge e t = Γ.edge e t' → t = t' := by
    intro t t' h0 h1 h
    rcases exists_end_or_inside Γ e t' with ⟨c, w, hw, rfl⟩ | ⟨s, hs1, hs0, hs⟩
    · exact absurd (h.trans (edge_end Γ hw)) (Γ.vertex_notMem e t w h1 fun h => absurd h h0)
    · have := (Γ.injective e e t s h1 (fun h => absurd h h0) hs1 hs0 (h.trans hs.symm)).2
      subst this
      by_cases h' : t' = 1
      · rcases hne : Γ.ends e with _ | ⟨u, w⟩
        · have h2 := Γ.edge_closed e hne
          exact absurd (Γ.injective e e 0 t zero_ne_one (fun _ => hne) h1 (fun h => absurd h h0)
            (by rw [h2, ← h', ← hs])).2.symm h0
        · exact absurd (hs.trans (h' ▸ (Γ.edge_ends e u w hne).2))
            (Γ.vertex_notMem e t w h1 fun h => absurd h h0)
      · by_cases h'' : t' = 0
        · rcases hne : Γ.ends e with _ | ⟨u, w⟩
          · exact (Γ.injective e e t t' h1 (fun h => absurd h h0) h' (fun _ => hne) hs).2
          · exact absurd (hs.trans (h'' ▸ (Γ.edge_ends e u w hne).1))
              (Γ.vertex_notMem e t u h1 fun h => absurd h h0)
        · exact (Γ.injective e e t t' h1 (fun h => absurd h h0) h' (fun h => absurd h h'') hs).2
  by_cases h0 : t = 0
  · by_cases h0' : t' = 0
    · exact .inl (h0.trans h0'.symm)
    · by_cases h1' : t' = 1
      · exact .inr (.inl ⟨h0, h1'⟩)
      · exact .inl (key h0' h1' h.symm).symm
  · by_cases h1 : t = 1
    · by_cases h1' : t' = 1
      · exact .inl (h1.trans h1'.symm)
      · by_cases h0' : t' = 0
        · exact .inr (.inr ⟨h1, h0'⟩)
        · exact .inl (key h0' h1' h.symm).symm
    · exact .inl (key h0 h1 h)

/-- In a Hausdorff space an edge without vertices is a simple closed curve. -/
theorem isSimpleClosedCurve_range [T2Space X] {e : Fin Γ.numEdges} (he : Γ.ends e = none) :
    Surface.IsSimpleClosedCurve (range (Γ.edge e)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let f : ℝ → X := fun t => Γ.edge e (projIcc 0 1 zero_le_one t)
  have hf : Continuous f := (Γ.edge e).continuous.comp continuous_projIcc
  have hf01 : f 0 = f (0 + 1) := by
    simp only [f, zero_add, projIcc_left, projIcc_right]
    exact Γ.edge_closed e he
  let g : Circle → X := AddCircle.liftIco 1 0 f ∘ (AddCircle.homeomorphCircle one_ne_zero).symm
  have hg : Continuous g := (AddCircle.liftIco_continuous hf01 hf.continuousOn).comp
    (AddCircle.homeomorphCircle one_ne_zero).symm.continuous
  have hlift : ∀ q : AddCircle (1 : ℝ), ∃ t : unitInterval, t ≠ 1 ∧ (t : ℝ) = q ∧
      AddCircle.liftIco 1 0 f q = Γ.edge e t := by
    intro q
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico q
    refine ⟨⟨t, ht.1, ht.2.le⟩, fun h => ht.2.ne (congrArg Subtype.val h), rfl, ?_⟩
    rw [AddCircle.liftIco_coe_apply (by simpa using ht)]
    exact congrArg _ (projIcc_of_mem zero_le_one ⟨ht.1, ht.2.le⟩)
  have hgi : Injective g := by
    refine Injective.comp ?_ (AddCircle.homeomorphCircle one_ne_zero).symm.injective
    intro q q' h
    obtain ⟨t, ht, rfl, h1⟩ := hlift q
    obtain ⟨t', ht', rfl, h2⟩ := hlift q'
    rw [(Γ.injective e e t t' ht (fun _ => he) ht' (fun _ => he) (h1.symm.trans (h.trans h2))).2]
  refine ⟨g, (hg.isClosedEmbedding hgi).isEmbedding, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨t, -, -, h⟩ := hlift ((AddCircle.homeomorphCircle one_ne_zero).symm z)
    exact ⟨t, h.symm⟩
  · rintro _ ⟨t, rfl⟩
    wlog ht : t ≠ 1 generalizing t with H
    · rw [not_not.1 ht, ← Γ.edge_closed e he]
      exact H 0 zero_ne_one
    refine ⟨AddCircle.homeomorphCircle one_ne_zero ((t : ℝ) : AddCircle (1 : ℝ)), ?_⟩
    have h1 : (t : ℝ) ∈ Ico (0 : ℝ) (0 + 1) :=
      ⟨t.2.1, by rw [zero_add]; exact lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)⟩
    simp only [g, comp_apply, Homeomorph.symm_apply_apply]
    rw [AddCircle.liftIco_coe_apply h1]
    exact congrArg _ (projIcc_of_mem zero_le_one t.2)

end parametrised

section presentation

variable {Γ : Canon.EmbeddedTrivalentGraph X} {ends : V → Fin 3 → E} {vert : V → X}
  {edge : E → Set X} {a : V ≃ Fin Γ.numVertices} {b : E ≃ Fin Γ.numEdges}
  {s : V × Fin 3 → Fin Γ.numEdges × Bool}

namespace IsPresentation

variable (h : IsPresentation Γ ends vert edge a b s)
include h

/-- Every end of an edge at a vertex is one of the three half-edges at this vertex. -/
theorem exists_eq {v : V} {q : Fin Γ.numEdges × Bool} (hq : Γ.endVertex q = some (a v)) :
    ∃ i, s (v, i) = q := by
  let f : Fin 3 → {q : Fin Γ.numEdges × Bool // Γ.endVertex q = some (a v)} :=
    fun i => ⟨s (v, i), h.endVertex_eq (v, i)⟩
  have hf : Injective f := fun i j hij =>
    congrArg Prod.snd (h.injective (congrArg Subtype.val hij))
  have hcard : Nat.card {q : Fin Γ.numEdges × Bool // Γ.endVertex q = some (a v)} = 3 :=
    Γ.trivalent (a v)
  obtain ⟨i, hi⟩ := (hf.bijective_of_nat_card_le (by rw [hcard, Nat.card_fin])).2 ⟨q, hq⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- The edge of a half-edge is the given one exactly when it is the edge of the end. -/
theorem fst_eq_iff (r : V × Fin 3) (e : E) : (s r).1 = b e ↔ ends r.1 r.2 = e := by
  rw [h.fst_eq, b.injective.eq_iff]

/-- The two descriptions of the graph have the same vertices in the space. -/
theorem range_vertex : range Γ.vertex = range vert := by
  rw [← a.surjective.range_comp Γ.vertex]
  exact congrArg range (funext h.vertex_eq)

/-- The two descriptions of the graph cover the same subset of the space, the union of the
edges. -/
theorem carrier_eq : Γ.carrier = ⋃ e, edge e := by
  have h1 : ⋃ e, range (Γ.edge e) = ⋃ e, edge e := by
    rw [← b.surjective.iUnion_comp fun e => range (Γ.edge e)]
    exact iUnion_congr h.range_edge
  rw [Canon.EmbeddedTrivalentGraph.carrier, h1, union_eq_right, h.range_vertex]
  rintro _ ⟨v, rfl⟩
  refine mem_iUnion.2 ⟨ends v 0, ?_⟩
  rw [← h.vertex_eq, ← h.range_edge, vertex_mem_range_iff]
  refine ⟨(s (v, 0)).2, ?_⟩
  rw [← h.endVertex_eq (v, 0), ← h.fst_eq (v, 0)]

/-- The vertices, edges and incidences of a parametrised trivalent graph are a trivalent graph in
the official sense if its circles are embedded, as they are in every Hausdorff space. -/
theorem isTrivalentGraph
    (hc : ∀ e, Γ.ends e = none → Surface.IsSimpleClosedCurve (range (Γ.edge e))) :
    Manifold3.IsTrivalentGraph ends vert edge := by
  refine ⟨fun v w hvw => ?_, fun v e => ?_, fun e e' hne => ?_, fun e => ?_⟩
  · rw [← h.vertex_eq, ← h.vertex_eq] at hvw
    exact a.injective (Γ.vertex_injective hvw)
  · rw [← h.vertex_eq, ← h.range_edge, vertex_mem_range_iff]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨i, hi⟩ := h.exists_eq hc
      exact ⟨i, (h.fst_eq_iff (v, i) e).1 (by rw [hi])⟩
    · rintro ⟨i, rfl⟩
      refine ⟨(s (v, i)).2, ?_⟩
      rw [← h.endVertex_eq (v, i), ← h.fst_eq (v, i)]
  · rw [← h.range_edge, ← h.range_edge, ← h.range_vertex]
    exact range_inter_range_subset Γ (b.injective.ne hne)
  · rcases hne : Γ.ends (b e) with _ | ⟨u, w⟩
    · refine .inl ⟨fun v i hi => ?_, h.range_edge e ▸ hc _ hne⟩
      have h1 := h.endVertex_eq (v, i)
      rw [Canon.EmbeddedTrivalentGraph.endVertex, (h.fst_eq_iff (v, i) e).2 hi, hne] at h1
      exact Option.some_ne_none _ h1.symm
    · obtain ⟨i, hi⟩ := h.exists_eq (v := a.symm u) (q := (b e, false))
        (by simp [Canon.EmbeddedTrivalentGraph.endVertex, hne])
      obtain ⟨j, hj⟩ := h.exists_eq (v := a.symm w) (q := (b e, true))
        (by simp [Canon.EmbeddedTrivalentGraph.endVertex, hne])
      obtain ⟨h0, h1⟩ := Γ.edge_ends _ _ _ hne
      refine .inr ⟨(a.symm u, i), (a.symm w, j), fun hij => ?_, fun r => ⟨fun hr => ?_, ?_⟩,
        Γ.edge (b e), h.range_edge e, ?_, ?_, fun t t' => edge_eq Γ (b e)⟩
      · rw [hij, hj] at hi
        simp at hi
      · have hr' := (h.fst_eq_iff r e).2 hr
        rcases hsr : s r with ⟨e', _ | _⟩
        · rw [hsr] at hr'
          exact .inl (h.injective (by rw [hsr, hi, ← hr']))
        · rw [hsr] at hr'
          exact .inr (h.injective (by rw [hsr, hj, ← hr']))
      · rintro (rfl | rfl)
        · exact (h.fst_eq_iff _ e).1 (by rw [hi])
        · exact (h.fst_eq_iff _ e).1 (by rw [hj])
      · rw [h0, ← h.vertex_eq, a.apply_symm_apply]
      · rw [h1, ← h.vertex_eq, a.apply_symm_apply]

end IsPresentation

end presentation

/-- Every parametrised trivalent graph has incidences: the three ends of edges at each vertex can
be numbered. -/
theorem exists_isPresentation (Γ : Canon.EmbeddedTrivalentGraph X) :
    ∃ (ends : Fin Γ.numVertices → Fin 3 → Fin Γ.numEdges)
      (s : Fin Γ.numVertices × Fin 3 → Fin Γ.numEdges × Bool),
      IsPresentation Γ ends Γ.vertex (fun e => range (Γ.edge e)) (Equiv.refl _) (Equiv.refl _)
        s := by
  have hcard : ∀ v, Nat.card {q : Fin Γ.numEdges × Bool // Γ.endVertex q = some v} = 3 :=
    Γ.trivalent
  let f (v : Fin Γ.numVertices) : Fin 3 ≃ {q : Fin Γ.numEdges × Bool // Γ.endVertex q = some v} :=
    (Finite.equivFinOfCardEq (hcard v)).symm
  refine ⟨fun v i => (f v i).1.1, fun r => (f r.1 r.2).1, fun _ => rfl, fun _ => rfl, ?_,
    fun _ => rfl, fun r => (f r.1 r.2).2⟩
  rintro ⟨v, i⟩ ⟨w, j⟩ hij
  have hvw : v = w := Option.some_injective _
    ((f v i).2.symm.trans ((congrArg Γ.endVertex hij).trans (f w j).2))
  subst hvw
  exact Prod.ext rfl ((f v).injective (Subtype.ext hij))

/-- A simple closed curve has a parametrisation by the unit interval that is injective but for its
two end points. -/
theorem exists_loop {C : Set X} (hC : Surface.IsSimpleClosedCurve C) :
    ∃ c : C(unitInterval, X), range c = C ∧ c 0 = c 1 ∧
      ∀ t t', c t = c t' → t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨γ, hγ, rfl⟩ := hC
  let φ := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let c : C(unitInterval, X) := ⟨fun t => γ (φ ((t : ℝ) : AddCircle (1 : ℝ))),
    hγ.continuous.comp (φ.continuous.comp
      ((AddCircle.continuous_mk' 1).comp continuous_subtype_val))⟩
  have h01 : c 0 = c 1 := by
    have : ((0 : ℝ) : AddCircle (1 : ℝ)) = ((1 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]
    exact congrArg (fun q => γ (φ q)) this
  have key : ∀ {t t' : unitInterval}, t ≠ 1 → t' ≠ 1 → c t = c t' → t = t' := by
    intro t t' ht ht' h
    have h1 : ∀ {t : unitInterval}, t ≠ 1 → (t : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := fun {t} ht =>
      ⟨t.2.1, by rw [zero_add]; exact lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)⟩
    exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (h1 ht) (h1 ht')).1
      (φ.injective (hγ.injective h)))
  refine ⟨c, Subset.antisymm ?_ ?_, h01, fun t t' h => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact mem_range_self _
  · rintro _ ⟨z, rfl⟩
    obtain ⟨t, ht, hz⟩ := AddCircle.eq_coe_Ico (φ.symm z)
    exact ⟨⟨t, ht.1, ht.2.le⟩, congrArg γ (φ.symm_apply_eq.1 hz.symm).symm⟩
  · by_cases h1 : t = 1
    · by_cases h1' : t' = 1
      · exact .inl (h1.trans h1'.symm)
      · refine .inr (.inr ⟨h1, (key zero_ne_one h1' ?_).symm⟩)
        rw [h01, ← h1, h]
    · by_cases h1' : t' = 1
      · refine .inr (.inl ⟨key h1 zero_ne_one ?_, h1'⟩)
        rw [h01, ← h1', h]
      · exact .inl (key h1 h1' h)

/-- Every trivalent graph with finitely many edges comes from a parametrised one, whose circles are
embedded. -/
theorem exists_isPresentation_of_isTrivalentGraph [Finite V] [Finite E] {ends : V → Fin 3 → E}
    {vert : V → X} {edge : E → Set X} (h : Manifold3.IsTrivalentGraph ends vert edge) :
    ∃ (Γ : Canon.EmbeddedTrivalentGraph X) (a : V ≃ Fin Γ.numVertices) (b : E ≃ Fin Γ.numEdges)
      (s : V × Fin 3 → Fin Γ.numEdges × Bool), IsPresentation Γ ends vert edge a b s ∧
      ∀ e, Γ.ends e = none → Surface.IsSimpleClosedCurve (range (Γ.edge e)) := by
  classical
  obtain ⟨hv, hmem, hmeet, hedge⟩ := h
  -- a parameter of every edge, with its two half-edges
  have hdata : ∀ e, ∃ (c : C(unitInterval, X)) (o : Option ((V × Fin 3) × V × Fin 3)),
      range c = edge e ∧
      (∀ r : V × Fin 3, ends r.1 r.2 = e ↔ ∃ pq ∈ o, r = pq.1 ∨ r = pq.2) ∧
      (∀ pq ∈ o, pq.1 ≠ pq.2 ∧ c 0 = vert pq.1.1 ∧ c 1 = vert pq.2.1) ∧
      (o = none → c 0 = c 1 ∧ Surface.IsSimpleClosedCurve (range c)) ∧
      ∀ t t', c t = c t' → t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0) := by
    intro e
    rcases hedge e with ⟨he, hC⟩ | ⟨p, q, hpq, he, c, hc, h0, h1, hinj⟩
    · obtain ⟨c, hc, h01, hinj⟩ := exists_loop hC
      exact ⟨c, none, hc, fun r => iff_of_false (he r.1 r.2) (by simp), by simp,
        fun _ => ⟨h01, hc ▸ hC⟩, hinj⟩
    · refine ⟨c, some (p, q), hc, fun r => by simpa using he r, ?_, by simp, hinj⟩
      rintro pq ⟨⟩
      exact ⟨hpq, h0, h1⟩
  choose c o hc hfib hends hclosed hinj using hdata
  let a := Finite.equivFin V
  let b := Finite.equivFin E
  -- the end of an edge that belongs to a half-edge
  have hs : ∀ r : V × Fin 3, ∃ (d : Bool) (pq : (V × Fin 3) × V × Fin 3),
      pq ∈ o (ends r.1 r.2) ∧ r = bif d then pq.2 else pq.1 := by
    intro r
    obtain ⟨pq, hpq, rfl | rfl⟩ := (hfib _ r).1 rfl
    · exact ⟨false, pq, hpq, rfl⟩
    · exact ⟨true, pq, hpq, rfl⟩
  choose d hd using hs
  have hend : ∀ (r : V × Fin 3), ((o (ends r.1 r.2)).map fun pq => (a pq.1.1, a pq.2.1)).map
      (fun p => bif d r then p.2 else p.1) = some (a r.1) := by
    intro r
    obtain ⟨pq, hpq, hr⟩ := hd r
    rw [Option.mem_def.1 hpq, Option.map_some, Option.map_some]
    cases hdr : d r
    · rw [hdr] at hr
      simp only [cond_false] at hr ⊢
      rw [← hr]
    · rw [hdr] at hr
      simp only [cond_true] at hr ⊢
      rw [← hr]
  have hsinj : ∀ r r' : V × Fin 3, ends r.1 r.2 = ends r'.1 r'.2 → d r = d r' → r = r' := by
    intro r r' h1 h2
    obtain ⟨pq, hpq, hr⟩ := hd r
    obtain ⟨pq', hpq', hr'⟩ := hd r'
    rw [h1] at hpq
    obtain rfl := Option.mem_unique hpq hpq'
    rw [hr, hr', h2]
  have hint : ∀ e t v, t ≠ 1 → (t = 0 → o e = none) → c e t ≠ vert v := by
    intro e t v h1 h0 he
    obtain ⟨i, hi⟩ := (hmem v e).1 (by rw [← hc, ← he]; exact mem_range_self t)
    obtain ⟨pq, hpq, hor⟩ := (hfib e (v, i)).1 hi
    obtain ⟨-, hp, hq⟩ := hends e pq hpq
    have ht0 : t ≠ 0 := fun h => by simp [h0 h] at hpq
    rcases hor with hor | hor
    · rcases hinj e t 0 (by rw [hp, ← hor, he]) with h | h | h
      exacts [ht0 h, ht0 h.1, h1 h.1]
    · rcases hinj e t 1 (by rw [hq, ← hor, he]) with h | h | h
      exacts [h1 h, ht0 h.1, h1 h.1]
  have hnone : ∀ {e : E} {t : unitInterval}, (t = 0 → (o e).map (fun pq =>
      (a pq.1.1, a pq.2.1)) = none) → t = 0 → o e = none :=
    fun hn ht => Option.map_eq_none_iff.1 (hn ht)
  -- an end of an edge at a vertex is a half-edge
  have hsurj : ∀ (e : E) (u : Bool) (v : V), ((o e).map fun pq => (a pq.1.1, a pq.2.1)).map
      (fun p => bif u then p.2 else p.1) = some (a v) → ∃ i, ends v i = e ∧ d (v, i) = u := by
    intro e u v huv
    rw [Option.map_map, Option.map_eq_some_iff] at huv
    obtain ⟨pq, hpq, hav⟩ := huv
    obtain ⟨r, hr⟩ : ∃ r, r = bif u then pq.2 else pq.1 := ⟨_, rfl⟩
    have hre : ends r.1 r.2 = e := by
      refine (hfib e r).2 ⟨pq, hpq, ?_⟩
      cases u
      · exact .inl hr
      · exact .inr hr
    have hrv : r.1 = v := by
      apply a.injective
      rw [← hav, hr]
      cases u <;> rfl
    subst hrv
    refine ⟨r.2, hre, ?_⟩
    obtain ⟨pq', hpq', hr'⟩ := hd r
    rw [hre] at hpq'
    obtain rfl := Option.mem_unique (Option.mem_def.2 hpq) hpq'
    have hne := (hends e pq (Option.mem_def.2 hpq)).1
    change d r = u
    cases hdr : d r <;> cases u <;> simp only [hdr, cond_true, cond_false] at hr hr' ⊢
    · exact absurd (hr'.symm.trans hr) hne
    · exact absurd (hr.symm.trans hr') hne
  let Γ : Canon.EmbeddedTrivalentGraph X :=
    { numVertices := Nat.card V
      numEdges := Nat.card E
      vertex := vert ∘ a.symm
      edge := fun i => c (b.symm i)
      ends := fun i => (o (b.symm i)).map fun pq => (a pq.1.1, a pq.2.1)
      vertex_injective := hv.comp a.symm.injective
      edge_ends := fun i u v huv => by
        obtain ⟨pq, hpq, he⟩ := Option.map_eq_some_iff.1 huv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        simpa using (hends _ pq hpq).2
      edge_closed := fun i hi => (hclosed _ (Option.map_eq_none_iff.1 hi)).1
      injective := fun i i' t t' h1 h0 h1' h0' he => by
        by_cases hii : i = i'
        · subst hii
          rcases hinj _ t t' he with h | h | h
          exacts [⟨rfl, h⟩, absurd h.2 h1', absurd h.1 h1]
        · obtain ⟨v, hv'⟩ := hmeet _ _ (b.symm.injective.ne hii)
            ⟨(hc _).le (mem_range_self t), (hc _).le (by rw [he]; exact mem_range_self t')⟩
          exact absurd hv'.symm (hint _ t v h1 (hnone h0))
      vertex_notMem := fun i t v h1 h0 => hint _ t _ h1 (hnone h0)
      trivalent := fun v => by
        refine Eq.trans (Nat.card_congr (Equiv.ofBijective
          (fun k : Fin 3 => ⟨(b (ends (a.symm v) k), d (a.symm v, k)),
            by simpa using hend (a.symm v, k)⟩) ⟨?_, ?_⟩)).symm (Nat.card_fin 3)
        · intro k k' hk
          have h1 := congrArg (fun q => q.1.1) hk
          have h2 := congrArg (fun q => q.1.2) hk
          exact congrArg Prod.snd (hsinj _ _ (b.injective h1) h2)
        · rintro ⟨⟨i, u⟩, hq⟩
          obtain ⟨k, hk, hk'⟩ := hsurj (b.symm i) u (a.symm v) (by simpa using hq)
          exact ⟨k, Subtype.ext (Prod.ext (by simp [hk]) hk')⟩ }
  refine ⟨Γ, a, b, fun r => (b (ends r.1 r.2), d r), ⟨fun v => ?_, fun e => ?_, fun r r' hr => ?_,
    fun r => rfl, fun r => ?_⟩, fun i hi => (hclosed _ (Option.map_eq_none_iff.1 hi)).2⟩
  · simp [Γ]
  · simp [Γ, hc]
  · exact hsinj _ _ (b.injective (congrArg Prod.fst hr)) (congrArg Prod.snd hr)
  · have := hend r
    simpa [Γ, Canon.EmbeddedTrivalentGraph.endVertex] using this

/-- **Finite trivalent graphs in any space.** Points `vert` and subsets `edge` of a topological
space are a trivalent graph with incidences `ends` in the official sense exactly when they are the
vertices and edges of a parametrised trivalent graph with these incidences whose circles, the edges
without vertices, are simple closed curves. -/
theorem isTrivalentGraph_iff_of_circles [Finite V] [Finite E] {ends : V → Fin 3 → E}
    {vert : V → X} {edge : E → Set X} :
    Manifold3.IsTrivalentGraph ends vert edge ↔
      ∃ (Γ : Canon.EmbeddedTrivalentGraph X) (a : V ≃ Fin Γ.numVertices) (b : E ≃ Fin Γ.numEdges)
        (s : V × Fin 3 → Fin Γ.numEdges × Bool), IsPresentation Γ ends vert edge a b s ∧
        ∀ e, Γ.ends e = none → Surface.IsSimpleClosedCurve (range (Γ.edge e)) :=
  ⟨exists_isPresentation_of_isTrivalentGraph, fun ⟨_, _, _, _, h, hc⟩ => h.isTrivalentGraph hc⟩

/-- **Finite trivalent graphs in a Hausdorff space.** Points `vert` and subsets `edge` of a
Hausdorff space are a trivalent graph with incidences `ends` in the official sense exactly when they
are the vertices and edges of a parametrised trivalent graph with these incidences. -/
theorem isTrivalentGraph_iff [T2Space X] [Finite V] [Finite E] {ends : V → Fin 3 → E}
    {vert : V → X} {edge : E → Set X} :
    Manifold3.IsTrivalentGraph ends vert edge ↔
      ∃ (Γ : Canon.EmbeddedTrivalentGraph X) (a : V ≃ Fin Γ.numVertices) (b : E ≃ Fin Γ.numEdges)
        (s : V × Fin 3 → Fin Γ.numEdges × Bool), IsPresentation Γ ends vert edge a b s :=
  ⟨fun h => (exists_isPresentation_of_isTrivalentGraph h).imp fun _ => Exists.imp fun _ =>
      Exists.imp fun _ => Exists.imp fun _ => And.left,
    fun ⟨Γ, _, _, _, h⟩ => h.isTrivalentGraph fun _ => isSimpleClosedCurve_range Γ⟩

/-- In a Hausdorff space the vertices and the ranges of the edges of every parametrised trivalent
graph are a trivalent graph in the official sense, with the incidences of the ends of its edges. -/
theorem exists_isTrivalentGraph [T2Space X] (Γ : Canon.EmbeddedTrivalentGraph X) :
    ∃ (ends : Fin Γ.numVertices → Fin 3 → Fin Γ.numEdges)
      (s : Fin Γ.numVertices × Fin 3 → Fin Γ.numEdges × Bool),
      IsPresentation Γ ends Γ.vertex (fun e => range (Γ.edge e)) (Equiv.refl _) (Equiv.refl _) s ∧
        Manifold3.IsTrivalentGraph ends Γ.vertex fun e => range (Γ.edge e) := by
  obtain ⟨ends, s, h⟩ := exists_isPresentation Γ
  exact ⟨ends, s, h, h.isTrivalentGraph fun _ => isSimpleClosedCurve_range Γ⟩

end Published2.Links.TrivalentGraph
