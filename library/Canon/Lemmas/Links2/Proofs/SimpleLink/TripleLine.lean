/-
Triple lines of a triangulated simple polyhedron.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.TripleLines
import Canon.Lemmas.Links2.Proofs.SimpleLink.SpineLink
import Canon.Lemmas.Links2.Proofs.SimpleLink.TripleEdge
import Canon.Lemmas.Links2.SimpleLink.Realization
import Canon.Published2.TripleLine

/-!
# Triple lines of a triangulated simple polyhedron

The proofs describe a triple line of a triangulated simple polyhedron by the sequence of its
vertices: a path of edges in three triangles that leads from a node to a node, passes no node in
between and does not turn back.  These are the official triple lines, which use no edge twice.

## Main results

* `Published2.Links.TripleLine.mem_nodes_iff`: the nodes are the true vertices.
* `Published2.Links.TripleLine.isTripleLine_iff`: the triple lines agree.
-/

open Canon.GluingSpines Published2.TripleLine

namespace Published2.Links.TripleLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {L : Geometry.SimplicialComplex ℝ E}

/-- The edges opposite a vertex are the edges of its link. -/
theorem mem_link_of_mem_linkEdges (hL : L.faces.Finite) {v : E} {e : Finset E}
    (he : e ∈ linkEdges hL v) :
    e ∈ (L.toPreAbstractSimplicialComplex.link {v}).faces ∧ e ∈ L.faces ∧ e.card = 2 := by
  obtain ⟨t, ht, h3, hv, rfl⟩ := (mem_linkEdges_iff hL).1 he
  have h2 : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, h3]
  have hne : (t.erase v).Nonempty := Finset.card_pos.1 (two_pos.trans_eq h2.symm)
  refine ⟨⟨hne, by simp, ?_⟩, (L.isRelLowerSet_faces ht).2 (Finset.erase_subset v t) hne, h2⟩
  rwa [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hv]

/-- The link of a vertex of a triangulated simple polyhedron is homeomorphic to the union of the
edges opposite the vertex. -/
theorem nonempty_homeomorph_edgeSpace (hL : IsSpineComplex L) (v : E) :
    Nonempty (SimplicialRealization (L.toPreAbstractSimplicialComplex.link {v}) ≃ₜ
      SpineComplex.edgeSpace (linkEdges hL.finite v)) := by
  have hΓ (i : linkEdges hL.finite v) := mem_link_of_mem_linkEdges hL.finite i.2
  obtain ⟨ends, γ, hγ, hx, hS⟩ := SimpleLink.exists_edgeDrawing fun e he => (hΓ ⟨e, he⟩).2
  have hne := SimpleLink.ends_ne hγ
  have he (i : linkEdges hL.finite v) : {(ends i).1, (ends i).2} = i.1 := by
    ext x
    rw [hx, Finset.mem_insert, Finset.mem_singleton, eq_comm, @eq_comm _ x]
  have hfin : (L.toPreAbstractSimplicialComplex.link {v}).faces.Finite :=
    hL.finite.subset fun s hs => (L.isRelLowerSet_faces hs.2.2).2 Finset.subset_union_left hs.1
  obtain ⟨f⟩ := SimpleLink.nonempty_homeomorph_simplexEdge (ends := ends) hfin hne
    (fun i => (he i).symm ▸ (hΓ i).1) fun s hs => by
      obtain ⟨t, ht, hst, h3⟩ := hL.exists_triangle _ hs.2.2
      refine ⟨⟨_, erase_mem_linkEdges hL.finite ht h3 (hst (by simp))⟩, ?_⟩
      rw [he]
      exact Finset.subset_erase.2 ⟨Finset.subset_union_left.trans hst, by simpa using hs.2.1⟩
  obtain ⟨g⟩ := SimpleLink.nonempty_homeomorph
    (SimpleLink.isDrawing_simplexEdge hne fun i j hij => Subtype.ext (by
      refine Finset.eq_of_subset_of_card_le ?_ ((hΓ j).2.2.trans (hΓ i).2.2.symm).le
      rw [← he i, ← he j, ← Finset.coe_subset, Finset.coe_pair, Finset.coe_pair]
      exact hij)) hγ
  exact ⟨f.trans (g.trans (.setCongr hS.symm))⟩

/-- The nodes of a triangulated simple polyhedron are its true vertices. -/
theorem mem_nodes_iff (hL : IsSpineComplex L) {v : E} :
    v ∈ nodes hL.finite ↔ IsTrueVertex L.toPreAbstractSimplicialComplex v := by
  obtain ⟨e⟩ := nonempty_homeomorph_edgeSpace hL v
  have h4 := SimpleLink.isSpineLink_four_iff_edgeSpace fun e he =>
    (mem_link_of_mem_linkEdges hL.finite (v := v) he).2
  constructor
  · rintro ⟨hv, h⟩
    obtain ⟨n, hn⟩ := hL.link v hv
    obtain rfl : n = 4 := hn.card_branch.symm.trans h
    exact (h4.1 hn).map e.trans
  · rintro ⟨f⟩
    have := h4.2 ⟨e.symm.trans f⟩
    refine ⟨?_, this.card_branch⟩
    obtain ⟨d, hd⟩ := this.nonempty
    obtain ⟨t, ht, -, hv, -⟩ := (mem_linkEdges_iff hL.finite).1 hd
    exact (L.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v)

/-- A sequence of adjacent vertices is a walk. -/
private theorem exists_walk {V : Type*} {G : SimpleGraph V} (k : ℕ) {v : ℕ → V}
    (h : ∀ i < k, G.Adj (v i) (v (i + 1))) :
    ∃ p : G.Walk (v 0) (v k), p.length = k ∧ ∀ i ≤ k, p.getVert i = v i := by
  induction k generalizing v with
  | zero => exact ⟨.nil, rfl, fun i hi => by rw [Nat.le_zero.1 hi]; rfl⟩
  | succ k ih =>
    obtain ⟨p, hp, hv⟩ := ih (v := fun i => v (i + 1)) fun i hi => h (i + 1) (by omega)
    refine ⟨.cons (h 0 (by omega)) p, by simp [hp], fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i => exact hv i (by omega)

/-- **Triple lines agree.**  Let `L` be a triangulated simple polyhedron.  The first `k + 1` members
of the sequence `v` are the vertices of a triple line in the sense of the proofs exactly when they
are the vertices of an official triple line. -/
theorem isTripleLine_iff (hL : IsSpineComplex L) {k : ℕ} {v : ℕ → E} :
    Canon.GluingSpines.IsTripleLine hL.finite k v ↔
      ∃ p : (singularGraph L.toPreAbstractSimplicialComplex).Walk (v 0) (v k),
        p.length = k ∧ (∀ i ≤ k, p.getVert i = v i) ∧ Published2.TripleLine.IsTripleLine p := by
  constructor
  · intro h
    obtain ⟨p, hp, hv⟩ := exists_walk (G := singularGraph L.toPreAbstractSimplicialComplex) k
      fun i hi => (SimpleLink.isSingularEdge_iff hL.finite).1 (h.edge i hi)
    refine ⟨p, hp, hv, by rw [hp]; exact h.pos, ⟨?_⟩, fun i hi => ?_⟩
    · refine List.nodup_iff_injective_getElem.2 fun ⟨i, hi⟩ ⟨j, hj⟩ he => Fin.ext ?_
      rw [p.length_edges, hp] at hi hj
      simp only [SimpleGraph.Walk.getElem_edges, hv i hi.le, hv (i + 1) hi, hv j hj.le,
        hv (j + 1) hj] at he
      refine h.edge_inj hL hi hj ?_
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Finset.pair_comm]
    · rw [hp] at hi ⊢
      rw [hv i hi, ← mem_nodes_iff hL]
      constructor
      · intro hn
        by_contra! hne
        exact h.inner i (by omega) (by omega) hn
      · rintro (rfl | rfl)
        exacts [h.first, h.last]
  · rintro ⟨p, hp, hv, h⟩
    have hn : ∀ i ≤ k, v i ∈ nodes hL.finite ↔ i = 0 ∨ i = k := fun i hi => by
      rw [mem_nodes_iff hL, ← hv i hi, h.isTrueVertex_iff i (hi.trans_eq hp.symm), hp]
    refine ⟨hp ▸ h.length_pos, (hn 0 (by omega)).2 (.inl rfl), (hn k le_rfl).2 (.inr rfl),
      fun i h0 hi hm => ?_, fun i hi => ?_, fun i hi he => ?_⟩
    · have := (hn i hi.le).1 hm
      omega
    · have := p.adj_getVert_succ (hi.trans_eq hp.symm)
      rw [hv i hi.le, hv (i + 1) hi] at this
      exact (SimpleLink.isSingularEdge_iff hL.finite).2 this
    · have h1 := List.nodup_iff_injective_getElem.1 h.isTrail.edges_nodup
        (a₁ := ⟨i, by rw [p.length_edges]; omega⟩) (a₂ := ⟨i + 1, by rw [p.length_edges]; omega⟩)
        (by
          simp only [SimpleGraph.Walk.getElem_edges]
          rw [hv i (by omega), hv (i + 1) (by omega), hv (i + 1 + 1) (by omega), he, Sym2.eq_swap])
      simp at h1

end Published2.Links.TripleLine
