import Canon.Combinatorics.Multigraph.TuttePolynomial

/-!
# Cuts and cycles defined by the edges of a spanning tree

For a spanning tree `T` of a multigraph `G`:

* `T` is the subgraph of `G` spanned by its own edges (`Graph.IsSpanningTree.eq_restrict`), so
  that spanning trees are given by sets of edges;
* the cut defined by an edge `e` of `T` consists of the edges of `G` that join the two parts into
  which `T` falls without `e` (`Graph.fundCut_eq_crossingCut`);
* the cycle defined by an edge `e` outside `T` consists of the edges `f` for which `T` with `e`
  put in and `f` taken out is a spanning tree (`Graph.fundCycle_eq_exchangeCycle`), and it is
  the edge set of the one cycle of `T` with `e` added
  (`Graph.fundCycle_eq_edges_of_unique_cycle`).

Walks and cycles are lists of steps (`Graph.IsWalk`, `Graph.IsCycle`); a graph is acyclic, each
edge being a bridge, iff it has no cycle (`Graph.isAcyclic_iff_forall_not_isCycle`).
-/

variable {α β : Type*}

namespace Graph

/-- A chain of `s`-steps, where every `s`-step is an `r`-step or the link between `a` and `b`,
is an `r`-chain, or reaches `a` by an `r`-chain and leaves `b` by one, or the same with `a` and
`b` exchanged. -/
theorem reflTransGen_of_le_sup_link {r s : α → α → Prop} {a b u v : α}
    (hs : ∀ p q, s p q → r p q ∨ (p = a ∧ q = b) ∨ (p = b ∧ q = a))
    (h : Relation.ReflTransGen s u v) :
    Relation.ReflTransGen r u v ∨
      (Relation.ReflTransGen r u a ∧ Relation.ReflTransGen r b v) ∨
      (Relation.ReflTransGen r u b ∧ Relation.ReflTransGen r a v) := by
  induction h with
  | refl => exact Or.inl .refl
  | tail _ hst ih =>
    rcases hs _ _ hst with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (h1.tail h)
      · exact Or.inr (Or.inl ⟨h1, h2.tail h⟩)
      · exact Or.inr (Or.inr ⟨h1, h2.tail h⟩)
    · rcases ih with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inr (Or.inl ⟨h1, .refl⟩)
      · exact Or.inr (Or.inl ⟨h1, .refl⟩)
      · exact Or.inl h1
    · rcases ih with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inr (Or.inr ⟨h1, .refl⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨h1, .refl⟩)

/-- A chain of `r`-steps is a chain of `s`-steps when every `r`-step is an `s`-step. -/
theorem reflTransGen_mono_of {r s : α → α → Prop} (h : ∀ p q, r p q → s p q) {x y : α}
    (hr : Relation.ReflTransGen r x y) : Relation.ReflTransGen s x y :=
  Relation.ReflTransGen.mono h _ _ hr

/-- A chain of adjacencies can be walked backwards. -/
theorem reflTransGen_adj_symm {H : Graph α β} {x y : α}
    (h : Relation.ReflTransGen H.Adj x y) : Relation.ReflTransGen H.Adj y x :=
by
  induction h with
  | refl => exact .refl
  | tail _ hst ih => exact ih.head hst.symm

/-- An adjacency of `T` is one of `T − e`, or it is the pair of ends of `e`. -/
theorem adj_deleteEdges_or {T : Graph α β} {e : β} {x y : α} (hxy : T.IsLink e x y) :
    ∀ p q, T.Adj p q → (T.deleteEdges {e}).Adj p q ∨ (p = x ∧ q = y) ∨ (p = y ∧ q = x) := by
  rintro p q ⟨h, hl⟩
  by_cases hh : h = e
  · subst hh
    rcases hxy.eq_and_eq_or_eq_and_eq hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inl ⟨h, hl, hh⟩

/-- Deleting the edge `e` with ends `x` and `y`: a vertex joined to `x` in `T` is joined in
`T − e` to `x` or to `y`. -/
theorem reflTransGen_deleteEdges_of_isLink {T : Graph α β} {e : β} {x y p : α}
    (hxy : T.IsLink e x y) (h : Relation.ReflTransGen T.Adj x p) :
    Relation.ReflTransGen (T.deleteEdges {e}).Adj x p ∨
      Relation.ReflTransGen (T.deleteEdges {e}).Adj y p := by
  rcases reflTransGen_of_le_sup_link (adj_deleteEdges_or hxy) h with h1 | ⟨-, h2⟩ | ⟨-, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · exact Or.inl h2

/-- A spanning subgraph `T` of `G` is `G` restricted to the edges of `T`. -/
theorem IsSpanningSubgraph.eq_restrict_edgeSet {T G : Graph α β} (h : T ≤s G) :
    T = G.restrict E(T) :=
  (Compatible.of_le_le h.le restrict_le).ext (by rw [h.vertexSet_eq]; rfl)
    (Set.inter_eq_right.2 h.le.edgeSet_mono).symm

/-- A spanning tree `T` of `G` is `G` restricted to the edges of `T`: a spanning tree is determined
by its edge set, which recovers the source's reading of spanning trees as sets of edges. -/
theorem IsSpanningTree.eq_restrict {T G : Graph α β} (h : T.IsSpanningTree G) :
    T = G.restrict E(T) :=
  h.1.eq_restrict_edgeSet

/-- `T` is a spanning tree of `G` iff `T = G.restrict S` for some `S ⊆ E(G)` whose restriction is a
spanning tree of `G`. That such an `S` is unique (it is `E(T)`) is not stated here. -/
theorem isSpanningTree_iff_exists_restrict {T G : Graph α β} :
    T.IsSpanningTree G ↔
      ∃ S ⊆ E(G), T = G.restrict S ∧ (G.restrict S).IsSpanningTree G := by
  constructor
  · intro h
    refine ⟨E(T), h.1.le.edgeSet_mono, h.1.eq_restrict_edgeSet, ?_⟩
    rw [← h.1.eq_restrict_edgeSet]
    exact h
  · rintro ⟨S, -, rfl, h⟩
    exact h

/-- The edges of `G` whose two ends are separated in `T` with the edge `e` deleted: for a spanning
tree `T` of `G` and an edge `e` of `T` these are the edges of `G` that join the two parts into
which `T` falls without `e`. -/
def crossingCut (G T : Graph α β) (e : β) : Set β :=
  {f | ∃ x y, G.IsLink f x y ∧ ¬ (T.deleteEdges {e}).Reachable x y}

/-- For a spanning tree `T` of `G` and `e ∈ E(T)`: the ends of the edge `f` of `G` are separated
in `T − e` iff `G` restricted to `(E(T) \ {e}) ∪ {f}` is a spanning tree of `G`. -/
theorem mem_crossingCut_iff {G T : Graph α β} {e f : β} (hT : T.IsSpanningTree G)
    (he : e ∈ E(T)) :
    f ∈ G.crossingCut T e ↔
      f ∈ E(G) ∧ (G.restrict ((E(T) \ {e}) ∪ {f})).IsSpanningTree G := by
  obtain ⟨hsub, hconn, hacyc⟩ := hT
  obtain ⟨x, y, hxy, hnxy⟩ := hacyc he
  have hVT : V(T) = V(G) := hsub.vertexSet_eq
  have hx : x ∈ V(T) := hxy.left_mem
  have hy : y ∈ V(T) := hxy.right_mem
  have hnxy' : ¬ Relation.ReflTransGen (T.deleteEdges {e}).Adj x y := fun h => hnxy ⟨hx, h⟩
  have hDT' : ∀ p q, (T.deleteEdges {e}).Adj p q →
      (G.restrict ((E(T) \ {e}) ∪ {f})).Adj p q := by
    rintro p q ⟨h, hl, hne⟩
    exact ⟨h, Or.inl ⟨hl.edge_mem, hne⟩, hl.mono hsub.le⟩
  constructor
  · rintro ⟨a, b, hab, hnab⟩
    have ha : a ∈ V(T) := hVT ▸ hab.left_mem
    have hb : b ∈ V(T) := hVT ▸ hab.right_mem
    have hnab' : ¬ Relation.ReflTransGen (T.deleteEdges {e}).Adj a b := fun h => hnab ⟨ha, h⟩
    have hf : (G.restrict ((E(T) \ {e}) ∪ {f})).Adj a b := ⟨f, Or.inr rfl, hab⟩
    have hxyT' : Relation.ReflTransGen (G.restrict ((E(T) \ {e}) ∪ {f})).Adj x y := by
      rcases reflTransGen_deleteEdges_of_isLink hxy (hconn.2 hx ha).2 with ha1 | ha1 <;>
        rcases reflTransGen_deleteEdges_of_isLink hxy (hconn.2 hx hb).2 with hb1 | hb1
      · exact absurd ((reflTransGen_adj_symm ha1).trans hb1) hnab'
      · exact ((reflTransGen_mono_of hDT' ha1).tail hf).trans
          (reflTransGen_adj_symm (reflTransGen_mono_of hDT' hb1))
      · exact ((reflTransGen_mono_of hDT' hb1).tail hf.symm).trans
          (reflTransGen_adj_symm (reflTransGen_mono_of hDT' ha1))
      · exact absurd ((reflTransGen_adj_symm ha1).trans hb1) hnab'
    have hall : ∀ p ∈ V(T),
        Relation.ReflTransGen (G.restrict ((E(T) \ {e}) ∪ {f})).Adj x p := by
      intro p hp
      rcases reflTransGen_deleteEdges_of_isLink hxy (hconn.2 hx hp).2 with h | h
      · exact reflTransGen_mono_of hDT' h
      · exact hxyT'.trans (reflTransGen_mono_of hDT' h)
    refine ⟨hab.edge_mem, ⟨restrict_le, rfl⟩, ?_, ?_⟩
    · refine ⟨(hVT ▸ hconn.1 : V(G).Nonempty), fun p hp q hq => ⟨hp, ?_⟩⟩
      have hpT : p ∈ V(T) := by rw [hVT]; exact hp
      have hqT : q ∈ V(T) := by rw [hVT]; exact hq
      exact (reflTransGen_adj_symm (hall p hpT)).trans (hall q hqT)
    · intro g hg
      by_cases hgf : g = f
      · rw [hgf]
        refine ⟨a, b, ⟨Or.inr rfl, hab⟩, fun hr => hnab' ?_⟩
        refine reflTransGen_mono_of ?_ hr.2
        rintro p q ⟨h, ⟨hS, hl⟩, hne⟩
        rcases hS with hS | hS
        · exact ⟨h, (hsub.le.isLink_iff hS.1).2 hl, hS.2⟩
        · exact absurd hS hne
      · have hgT : g ∈ E(T) \ {e} := hg.2.resolve_right hgf
        obtain ⟨u, v, huv, hnuv⟩ := hacyc hgT.1
        refine ⟨u, v, ⟨Or.inl hgT, huv.mono hsub.le⟩, fun hr => ?_⟩
        have hsplit : ∀ p q, ((G.restrict ((E(T) \ {e}) ∪ {f})).deleteEdges {g}).Adj p q →
            (∃ h, T.IsLink h p q ∧ h ≠ e ∧ h ≠ g) ∨ (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
          rintro p q ⟨h, ⟨hS, hl⟩, hne⟩
          rcases hS with hS | hS
          · exact Or.inl ⟨h, (hsub.le.isLink_iff hS.1).2 hl, hS.2, hne⟩
          · have hhf : h = f := hS
            subst hhf
            rcases hab.eq_and_eq_or_eq_and_eq hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        have hDr : ∀ p q, (∃ h, T.IsLink h p q ∧ h ≠ e ∧ h ≠ g) →
            (T.deleteEdges {e}).Adj p q := fun p q ⟨h, hl, hne, _⟩ => ⟨h, hl, hne⟩
        have hgr : ∀ p q, (∃ h, T.IsLink h p q ∧ h ≠ e ∧ h ≠ g) →
            (T.deleteEdges {g}).Adj p q := fun p q ⟨h, hl, _, hng⟩ => ⟨h, hl, hng⟩
        have huvD : (T.deleteEdges {e}).Adj u v := ⟨g, huv, hgT.2⟩
        rcases reflTransGen_of_le_sup_link hsplit hr.2 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hnuv ⟨huv.left_mem, reflTransGen_mono_of hgr h1⟩
        · exact hnab' (((reflTransGen_adj_symm (reflTransGen_mono_of hDr h1)).tail
            huvD).trans (reflTransGen_adj_symm (reflTransGen_mono_of hDr h2)))
        · exact hnab' (((reflTransGen_mono_of hDr h2).tail huvD.symm).trans
            (reflTransGen_mono_of hDr h1))
  · rintro ⟨hf, -, hconn', -⟩
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet hf
    refine ⟨a, b, hab, fun hr => hnxy' ?_⟩
    have hxG : x ∈ V(G) := hVT ▸ hx
    have hyG : y ∈ V(G) := hVT ▸ hy
    have hsplit : ∀ p q, (G.restrict ((E(T) \ {e}) ∪ {f})).Adj p q →
        (T.deleteEdges {e}).Adj p q ∨ (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
      rintro p q ⟨h, hS, hl⟩
      rcases hS with hS | hS
      · exact Or.inl ⟨h, (hsub.le.isLink_iff hS.1).2 hl, hS.2⟩
      · have hhf : h = f := hS
        subst hhf
        rcases hab.eq_and_eq_or_eq_and_eq hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    rcases reflTransGen_of_le_sup_link hsplit (hconn'.2 hxG hyG).2 with
      h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1
    · exact (h1.trans hr.2).trans h2
    · exact (h1.trans (reflTransGen_adj_symm hr.2)).trans h2

/-- `f ∈ G.fundCut T e` iff `f ∈ E(G)` and `G` restricted to `(E(T) \ {e}) ∪ {f}` is a spanning
tree of `G`. -/
theorem mem_fundCut_iff {G T : Graph α β} {e f : β} :
    f ∈ G.fundCut T e ↔
      f ∈ E(G) ∧ (G.restrict ((E(T) \ {e}) ∪ {f})).IsSpanningTree G := by
  rw [Set.union_singleton]
  rfl

/-- `G.fundCut T e = {f ∈ E(G) | (G.restrict ((E(T) \ {e}) ∪ {f})).IsSpanningTree G}`. -/
theorem fundCut_eq {G T : Graph α β} {e : β} :
    G.fundCut T e = {f ∈ E(G) | (G.restrict ((E(T) \ {e}) ∪ {f})).IsSpanningTree G} :=
  Set.ext fun _ => mem_fundCut_iff

/-- For a spanning tree `T` of `G` and `e ∈ E(T)`, the cut defined by `e` consists of the edges
of `G` that join the two parts into which `T` falls when `e` is deleted. -/
theorem fundCut_eq_crossingCut {G T : Graph α β} {e : β} (hT : T.IsSpanningTree G)
    (he : e ∈ E(T)) : G.fundCut T e = G.crossingCut T e :=
  Set.ext fun _ => mem_fundCut_iff.trans (mem_crossingCut_iff hT he).symm

/-- For a spanning tree `T` of `G` and `e ∈ E(T)`: an edge of `G` lies in the cut defined by `e`
iff it has two ends of which one does not reach the other in `T` with `e` deleted. -/
theorem mem_fundCut_iff_exists_isLink {G T : Graph α β} {e f : β} (hT : T.IsSpanningTree G)
    (he : e ∈ E(T)) :
    f ∈ G.fundCut T e ↔ ∃ x y, G.IsLink f x y ∧ ¬ (T.deleteEdges {e}).Reachable x y := by
  rw [fundCut_eq_crossingCut hT he]
  rfl

/-- For a spanning tree `T` of `G` and `e ∈ E(T)`, the edge `e` lies in its own cut. -/
theorem self_mem_fundCut {G T : Graph α β} {e : β} (hT : T.IsSpanningTree G) (he : e ∈ E(T)) :
    e ∈ G.fundCut T e := by
  obtain ⟨x, y, hxy, hn⟩ := hT.2.2 he
  exact (mem_fundCut_iff_exists_isLink hT he).2 ⟨x, y, hxy.mono hT.1.le, hn⟩

/-- The cycle defined by the edge `e ∉ T`, in the exchange form: the edges `f` such that
`(T ∪ e) − f` is a spanning tree of `G`. The edge set of the unique cycle of `T ∪ e` is compared
with `fundCycle` in `fundCycle_eq_edges_of_unique_cycle` below. -/
def exchangeCycle (G T : Graph α β) (e : β) : Set β :=
  {f | (G.restrict ((E(T) ∪ {e}) \ {f})).IsSpanningTree G}

/-- For a spanning tree `T` of `G` and `e ∈ E(G) \ E(T)`: `f ∈ G.fundCycle T e` iff `G`
restricted to `(E(T) ∪ {e}) \ {f}` is a spanning tree of `G`. -/
theorem mem_fundCycle_iff {G T : Graph α β} {e f : β} (hT : T.IsSpanningTree G)
    (he : e ∈ E(G)) (heT : e ∉ E(T)) :
    f ∈ G.fundCycle T e ↔ (G.restrict ((E(T) ∪ {e}) \ {f})).IsSpanningTree G := by
  have hT' := hT
  obtain ⟨hsub, hconn, hacyc⟩ := hT
  have hVT : V(T) = V(G) := hsub.vertexSet_eq
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he
  have hTall : ∀ p q, p ∈ V(G) → q ∈ V(G) → Relation.ReflTransGen T.Adj p q :=
    fun p q hp hq => (hconn.2 (hVT ▸ hp) (hVT ▸ hq)).2
  constructor
  · rintro ⟨⟨-, hfU⟩, hnb⟩
    rcases hfU with hfe | hfT
    · rw [hfe, Set.union_sdiff_right, Set.sdiff_singleton_eq_self heT,
        ← hsub.eq_restrict_edgeSet]
      exact hT'
    · have hfe : f ≠ e := fun h => heT (h ▸ hfT)
      have hset : (E(T) ∪ {e}) \ {f} = (E(T) \ {f}) ∪ {e} := by
        ext h
        simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr h1
        · rintro (⟨h1, h2⟩ | h1)
          · exact ⟨Or.inl h1, h2⟩
          · exact ⟨Or.inr h1, fun h2 => hfe (h2.symm.trans h1)⟩
      rw [hset]
      refine ((mem_crossingCut_iff hT' hfT).1 ?_).2
      obtain ⟨u, v, huv, hnuv⟩ := hacyc hfT
      refine ⟨x, y, hxy, fun hr => hnuv ⟨huv.left_mem, ?_⟩⟩
      have hUr : ((G.restrict (insert e E(T))).deleteEdges {f}).Reachable u v := by
        by_contra hc
        exact hnb ⟨u, v, ⟨Or.inr hfT, huv.mono hsub.le⟩, hc⟩
      have hsplit : ∀ p q, ((G.restrict (insert e E(T))).deleteEdges {f}).Adj p q →
          (T.deleteEdges {f}).Adj p q ∨ (p = x ∧ q = y) ∨ (p = y ∧ q = x) := by
        rintro p q ⟨h, ⟨hI, hl⟩, hne⟩
        rcases hI with hI | hI
        · subst hI
          rcases hxy.eq_and_eq_or_eq_and_eq hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inl ⟨h, (hsub.le.isLink_iff hI).2 hl, hne⟩
      rcases reflTransGen_of_le_sup_link hsplit hUr.2 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1
      · exact (h1.trans hr.2).trans h2
      · exact (h1.trans (reflTransGen_adj_symm hr.2)).trans h2
  · rintro ⟨-, hWconn, hWacyc⟩
    have hfU : f ∈ E(G) ∧ f ∈ insert e E(T) := by
      by_contra hc
      have hfT : f ∉ E(T) := fun h => hc ⟨hsub.le.edgeSet_mono h, Or.inr h⟩
      have hef : e ≠ f := fun h => hc ⟨h ▸ he, Or.inl h.symm⟩
      obtain ⟨p, q, hpq, hn⟩ := hWacyc ⟨he, Or.inr rfl, hef⟩
      apply hn
      refine ⟨hpq.left_mem, reflTransGen_mono_of ?_
        (hTall p q hpq.left_mem hpq.right_mem)⟩
      rintro s t ⟨h, hl⟩
      exact ⟨h, ⟨⟨Or.inl hl.edge_mem, fun hh => hfT (Set.mem_singleton_iff.1 hh ▸ hl.edge_mem)⟩,
        hl.mono hsub.le⟩, fun hh => heT (Set.mem_singleton_iff.1 hh ▸ hl.edge_mem)⟩
    refine ⟨hfU, ?_⟩
    rintro ⟨p, q, hpq, hn⟩
    apply hn
    have hp : p ∈ V(G) := hpq.left_mem
    have hq : q ∈ V(G) := hpq.right_mem
    refine ⟨hp, reflTransGen_mono_of ?_ (hWconn.2 hp hq).2⟩
    rintro s t ⟨h, ⟨hI, hne⟩, hl⟩
    refine ⟨h, ⟨?_, hl⟩, hne⟩
    rcases hI with hI | hI
    · exact Or.inr hI
    · exact Or.inl hI

/-- For a spanning tree `T` of `G` and `e ∈ E(G) \ E(T)`:
`G.fundCycle T e = {f | (G.restrict ((E(T) ∪ {e}) \ {f})).IsSpanningTree G}`. -/
theorem fundCycle_eq {G T : Graph α β} {e : β} (hT : T.IsSpanningTree G) (he : e ∈ E(G))
    (heT : e ∉ E(T)) :
    G.fundCycle T e = {f | (G.restrict ((E(T) ∪ {e}) \ {f})).IsSpanningTree G} :=
  Set.ext fun _ => mem_fundCycle_iff hT he heT

/-- For a spanning tree `T` of `G` and `e ∈ E(G) \ E(T)`, the cycle defined by `e` consists of the
edges `f` for which `T` with `e` put in and `f` taken out is a spanning tree of `G`. -/
theorem fundCycle_eq_exchangeCycle {G T : Graph α β} {e : β} (hT : T.IsSpanningTree G)
    (he : e ∈ E(G)) (heT : e ∉ E(T)) : G.fundCycle T e = G.exchangeCycle T e :=
  Set.ext fun _ => mem_fundCycle_iff hT he heT

/-- For a spanning tree `T` of `G` and `e ∈ E(G) \ E(T)`, the edge `e` lies on its own cycle. -/
theorem self_mem_fundCycle {G T : Graph α β} {e : β} (hT : T.IsSpanningTree G)
    (he : e ∈ E(G)) (heT : e ∉ E(T)) : e ∈ G.fundCycle T e := by
  obtain ⟨hsub, hconn, -⟩ := hT
  refine ⟨⟨he, Or.inl rfl⟩, ?_⟩
  rintro ⟨p, q, hpq, hn⟩
  apply hn
  have hp : p ∈ V(T) := hsub.vertexSet_eq ▸ hpq.left_mem
  have hq : q ∈ V(T) := hsub.vertexSet_eq ▸ hpq.right_mem
  refine ⟨hpq.left_mem, reflTransGen_mono_of ?_ (hconn.2 hp hq).2⟩
  rintro s t ⟨h, hl⟩
  exact ⟨h, ⟨Or.inr hl.edge_mem, hl.mono hsub.le⟩,
    fun hh => heT (Set.mem_singleton_iff.1 hh ▸ hl.edge_mem)⟩

/-- `w` is a walk in `G` from the vertex `x` to the vertex `y`: each step `(f, z)` goes along the
edge `f` from the current vertex to `z`; the empty walk stays at a vertex of `G`. -/
def IsWalk (G : Graph α β) : α → List (β × α) → α → Prop
  | x, [], y => x = y ∧ x ∈ V(G)
  | x, p :: w, y => G.IsLink p.1 x p.2 ∧ IsWalk G p.2 w y

/-- The empty walk stays at a vertex. -/
theorem isWalk_nil {G : Graph α β} {x y : α} : G.IsWalk x [] y ↔ x = y ∧ x ∈ V(G) := Iff.rfl

/-- A walk with a first step goes along its first edge and then walks on. -/
theorem isWalk_cons {G : Graph α β} {x y : α} {p : β × α} {w : List (β × α)} :
    G.IsWalk x (p :: w) y ↔ G.IsLink p.1 x p.2 ∧ G.IsWalk p.2 w y := Iff.rfl

/-- A walk starts at a vertex. -/
theorem IsWalk.start_mem {G : Graph α β} {x y : α} {w : List (β × α)} (h : G.IsWalk x w y) :
    x ∈ V(G) := by
  cases w with
  | nil => exact h.2
  | cons p w => exact (isWalk_cons.1 h).1.left_mem

/-- A walk along two lists of steps is a walk to a middle vertex followed by a walk from it. -/
theorem isWalk_append {G : Graph α β} {x y : α} {w₁ w₂ : List (β × α)} :
    G.IsWalk x (w₁ ++ w₂) y ↔ ∃ m, G.IsWalk x w₁ m ∧ G.IsWalk m w₂ y := by
  induction w₁ generalizing x with
  | nil =>
    constructor
    · intro h
      exact ⟨x, ⟨rfl, h.start_mem⟩, h⟩
    · rintro ⟨m, ⟨rfl, -⟩, h⟩
      exact h
  | cons p w₁ ih =>
    rw [List.cons_append, isWalk_cons, ih]
    constructor
    · rintro ⟨hl, m, h1, h2⟩
      exact ⟨m, isWalk_cons.2 ⟨hl, h1⟩, h2⟩
    · rintro ⟨m, h1, h2⟩
      exact ⟨(isWalk_cons.1 h1).1, m, (isWalk_cons.1 h1).2, h2⟩

/-- The ends of a walk are joined by a chain of adjacencies. -/
theorem IsWalk.reflTransGen {G : Graph α β} {x y : α} {w : List (β × α)}
    (h : G.IsWalk x w y) : Relation.ReflTransGen G.Adj x y := by
  induction w generalizing x with
  | nil =>
    obtain ⟨rfl, -⟩ := h
    exact .refl
  | cons p w ih => exact Relation.ReflTransGen.head (isWalk_cons.1 h).1.adj (ih (isWalk_cons.1 h).2)

/-- A walk of `G` is a walk of `H` when the vertices of `G` are vertices of `H` and every link of
`G` along an edge of the walk is a link of `H`. -/
theorem IsWalk.mono_of {G H : Graph α β} {x y : α} {w : List (β × α)} (h : G.IsWalk x w y)
    (hV : V(G) ⊆ V(H)) (hl : ∀ f u v, f ∈ w.map Prod.fst → G.IsLink f u v → H.IsLink f u v) :
    H.IsWalk x w y := by
  induction w generalizing x with
  | nil => exact ⟨h.1, hV h.2⟩
  | cons p w ih =>
    exact isWalk_cons.2 ⟨hl _ _ _ (by simp) (isWalk_cons.1 h).1,
      ih (isWalk_cons.1 h).2 (fun f u v hf => hl f u v (by simp [hf]))⟩

/-- Every step `(f, z)` of a walk from `x` goes along a link of `f` from a vertex of the walk to
`z`. -/
theorem IsWalk.exists_isLink_of_mem {G : Graph α β} {x y : α} {w : List (β × α)}
    (h : G.IsWalk x w y) {p : β × α} (hp : p ∈ w) :
    ∃ u ∈ x :: w.map Prod.snd, G.IsLink p.1 u p.2 := by
  induction w generalizing x with
  | nil => simp at hp
  | cons q w ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨x, by simp, (isWalk_cons.1 h).1⟩
    · obtain ⟨u, hu, hl⟩ := ih (isWalk_cons.1 h).2 hp
      exact ⟨u, List.mem_cons_of_mem x hu, hl⟩

/-- A walk that visits no vertex twice uses no edge twice. -/
theorem IsWalk.nodup_fst {G : Graph α β} {x y : α} {w : List (β × α)} (h : G.IsWalk x w y)
    (hw : (x :: w.map Prod.snd).Nodup) : (w.map Prod.fst).Nodup := by
  induction w generalizing x with
  | nil => simp
  | cons p w ih =>
    have hw' : (p.2 :: w.map Prod.snd).Nodup := (List.nodup_cons.1 hw).2
    have hx : x ∉ p.2 :: w.map Prod.snd := (List.nodup_cons.1 hw).1
    refine List.nodup_cons.2 ⟨fun hmem => ?_, ih (isWalk_cons.1 h).2 hw'⟩
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hmem
    obtain ⟨u, hu, hl⟩ := (isWalk_cons.1 h).2.exists_isLink_of_mem hq
    rw [hqe] at hl
    rcases (isWalk_cons.1 h).1.eq_and_eq_or_eq_and_eq hl with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hx (h1 ▸ hu)
    · exact hx (h1 ▸ List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.snd) hq))

/-- A walk that visits no vertex twice, from a vertex `z`, can be cut to start at any vertex
`x` that it visits. -/
theorem IsWalk.exists_path_of_mem {G : Graph α β} {z y : α} {w : List (β × α)}
    (h : G.IsWalk z w y) (hw : (z :: w.map Prod.snd).Nodup) {x : α}
    (hx : x ∈ z :: w.map Prod.snd) :
    ∃ w', G.IsWalk x w' y ∧ (x :: w'.map Prod.snd).Nodup := by
  induction w generalizing z with
  | nil =>
    have hxz : x = z := by simpa using hx
    exact ⟨[], hxz ▸ h, by simp⟩
  | cons p w ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨p :: w, h, hw⟩
    · exact ih (isWalk_cons.1 h).2 (List.nodup_cons.1 hw).2 hx

/-- Two vertices joined by a chain of adjacencies are joined by a path: a walk that visits no
vertex twice. -/
theorem exists_path_of_reflTransGen {G : Graph α β} {x y : α}
    (h : Relation.ReflTransGen G.Adj x y) (hy : y ∈ V(G)) :
    ∃ w, G.IsWalk x w y ∧ (x :: w.map Prod.snd).Nodup := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], ⟨rfl, hy⟩, by simp⟩
  | @head a c hac _ ih =>
    obtain ⟨w, hw, hnd⟩ := ih
    obtain ⟨f, hf⟩ := hac
    by_cases hmem : a ∈ c :: w.map Prod.snd
    · exact hw.exists_path_of_mem hnd hmem
    · exact ⟨(f, c) :: w, isWalk_cons.2 ⟨hf, hw⟩, List.nodup_cons.2 ⟨hmem, hnd⟩⟩

/-- `G` has the cycle that starts and ends at `x` and takes the steps `w`: a closed walk of at
least one step that uses no edge twice and visits no vertex twice, save that it ends where it
starts. A loop is a cycle of one step, two parallel edges form a cycle of two steps. -/
def IsCycle (G : Graph α β) (x : α) (w : List (β × α)) : Prop :=
  w ≠ [] ∧ G.IsWalk x w x ∧ (w.map Prod.fst).Nodup ∧ (w.map Prod.snd).Nodup

/-- An edge on a cycle is not an isthmus. -/
theorem IsCycle.not_isBridge {G : Graph α β} {x : α} {w : List (β × α)} (h : G.IsCycle x w)
    {p : β × α} (hp : p ∈ w) : ¬ G.IsBridge p.1 := by
  obtain ⟨-, hw, hnd, -⟩ := h
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hp
  obtain ⟨m, h1, h2⟩ := isWalk_append.1 hw
  rw [List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons] at hnd
  have havoid : p.1 ∉ (w₂ ++ w₁).map Prod.fst := fun hm => hnd.1 (by
    simp only [List.map_append, List.mem_append] at hm ⊢
    exact hm.symm)
  have hwalk : G.IsWalk p.2 (w₂ ++ w₁) m := isWalk_append.2 ⟨x, (isWalk_cons.1 h2).2, h1⟩
  have hdel : (G.deleteEdges {p.1}).IsWalk p.2 (w₂ ++ w₁) m :=
    hwalk.mono_of (fun _ h => h)
      (fun f _ _ hf hl => ⟨hl, fun hfe => havoid (Set.mem_singleton_iff.1 hfe ▸ hf)⟩)
  have hr := hdel.reflTransGen
  rintro ⟨a, b, hab, hn⟩
  apply hn
  rcases (isWalk_cons.1 h2).1.eq_and_eq_or_eq_and_eq hab with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · subst h3
    rw [← h4]
    exact ⟨hab.left_mem, reflTransGen_adj_symm hr⟩
  · subst h3
    rw [← h4]
    exact ⟨(isWalk_cons.1 h2).1.right_mem, hr⟩

/-- An edge of `G` is an isthmus iff it lies on no cycle of `G`. -/
theorem isBridge_iff_forall_isCycle_not_mem {G : Graph α β} {e : β} (he : e ∈ E(G)) :
    G.IsBridge e ↔ ∀ x w, G.IsCycle x w → e ∉ w.map Prod.fst := by
  constructor
  · intro hb x w hc hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
    exact hc.not_isBridge hq hb
  · intro h
    by_contra hb
    obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he
    have hr : (G.deleteEdges {e}).Reachable y x := by
      by_contra hc
      exact hb ⟨y, x, hxy.symm, hc⟩
    obtain ⟨w, hw, hnd⟩ := exists_path_of_reflTransGen hr.2 hxy.left_mem
    refine h x ((e, y) :: w) ⟨List.cons_ne_nil _ _,
      isWalk_cons.2 ⟨hxy, hw.mono_of (fun _ h => h) (fun _ _ _ _ hl => hl.1)⟩, ?_, hnd⟩ (by simp)
    refine List.nodup_cons.2 ⟨fun hm => ?_, hw.nodup_fst hnd⟩
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
    obtain ⟨u, -, hl⟩ := hw.exists_isLink_of_mem hq
    exact hl.2 hqe

/-- A graph is acyclic, every edge an isthmus, iff it has no cycle. -/
theorem isAcyclic_iff_forall_not_isCycle {G : Graph α β} :
    G.IsAcyclic ↔ ∀ x w, ¬ G.IsCycle x w := by
  constructor
  · intro h x w hc
    obtain ⟨p, w', rfl⟩ := List.exists_cons_of_ne_nil hc.1
    exact hc.not_isBridge (by simp) (h (isWalk_cons.1 hc.2.1).1.edge_mem)
  · intro h e he
    by_contra hb
    obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he
    have hr : (G.deleteEdges {e}).Reachable y x := by
      by_contra hc
      exact hb ⟨y, x, hxy.symm, hc⟩
    obtain ⟨w, hw, hnd⟩ := exists_path_of_reflTransGen hr.2 hxy.left_mem
    refine h x ((e, y) :: w) ⟨List.cons_ne_nil _ _,
      isWalk_cons.2 ⟨hxy, hw.mono_of (fun _ h => h) (fun _ _ _ _ hl => hl.1)⟩, ?_, hnd⟩
    refine List.nodup_cons.2 ⟨fun hm => ?_, hw.nodup_fst hnd⟩
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
    obtain ⟨u, -, hl⟩ := hw.exists_isLink_of_mem hq
    exact hl.2 hqe

/-- For a spanning subgraph `T` of `G`, an edge `e ∉ E(T)` of `G` with ends `x` and `y`, and a
path of `T` from `y` to `x`: the edge `e` followed by the path is a cycle of `T + e`. -/
theorem isCycle_cons_of_path {G T : Graph α β} {e : β} {x y : α} (hsub : T ≤s G)
    (heT : e ∉ E(T)) (hxy : G.IsLink e x y) {w : List (β × α)} (hw : T.IsWalk y w x)
    (hnd : (y :: w.map Prod.snd).Nodup) :
    (G.restrict (insert e E(T))).IsCycle x ((e, y) :: w) := by
  refine ⟨List.cons_ne_nil _ _, isWalk_cons.2 ⟨⟨Or.inl rfl, hxy⟩, hw.mono_of
    (fun _ h => hsub.vertexSet_eq ▸ h) (fun _ _ _ _ hl => ⟨Or.inr hl.edge_mem, hl.mono hsub.le⟩)⟩,
    List.nodup_cons.2 ⟨fun hm => ?_, hw.nodup_fst hnd⟩, hnd⟩
  obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
  obtain ⟨u, -, hl⟩ := hw.exists_isLink_of_mem hq
  have hqe' : q.1 = e := hqe
  exact heT (hqe' ▸ hl.edge_mem)

/-- For a spanning tree `T` of `G` and `e ∈ E(G) \ E(T)`: the edge set of any cycle of `T + e`
is `G.fundCycle T e`. -/
theorem fundCycle_eq_edges_of_isCycle {G T : Graph α β} {e : β} (hT : T.IsSpanningTree G)
    (he : e ∈ E(G)) (heT : e ∉ E(T)) {x : α} {w : List (β × α)}
    (hc : (G.restrict (insert e E(T))).IsCycle x w) :
    G.fundCycle T e = {f | f ∈ w.map Prod.fst} := by
  ext f
  constructor
  · intro hf
    have hW := (mem_fundCycle_iff hT he heT).1 hf
    by_contra hfw
    refine isAcyclic_iff_forall_not_isCycle.1 hW.2.2 x w
      ⟨hc.1, hc.2.1.mono_of (fun _ h => h) ?_, hc.2.2.1, hc.2.2.2⟩
    rintro g u v hg ⟨hgI, hl⟩
    refine ⟨⟨?_, fun hgf => hfw (Set.mem_singleton_iff.1 hgf ▸ hg)⟩, hl⟩
    rcases hgI with hgI | hgI
    · exact Or.inr hgI
    · exact Or.inl hgI
  · intro hf
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hf
    obtain ⟨u, -, hl⟩ := hc.2.1.exists_isLink_of_mem hq
    exact ⟨hl.edge_mem, hc.not_isBridge hq⟩

/-- For a spanning tree `T` of `G` and `e ∈ E(G) \ E(T)`, `G.fundCycle T e` is the edge set of
the unique cycle of `T + e`: `T + e` has a cycle, and every cycle of `T + e` has the edge set
`G.fundCycle T e`. -/
theorem fundCycle_eq_edges_of_unique_cycle {G T : Graph α β} {e : β}
    (hT : T.IsSpanningTree G) (he : e ∈ E(G)) (heT : e ∉ E(T)) :
    (∃ x w, (G.restrict (insert e E(T))).IsCycle x w) ∧
      ∀ x w, (G.restrict (insert e E(T))).IsCycle x w →
        G.fundCycle T e = {f | f ∈ w.map Prod.fst} := by
  refine ⟨?_, fun x w hc => fundCycle_eq_edges_of_isCycle hT he heT hc⟩
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he
  have hVT : V(T) = V(G) := hT.1.vertexSet_eq
  have hyT : y ∈ V(T) := hVT ▸ hxy.right_mem
  have hxT : x ∈ V(T) := hVT ▸ hxy.left_mem
  obtain ⟨w, hw, hnd⟩ := exists_path_of_reflTransGen (hT.2.1.2 hyT hxT).2 hxT
  exact ⟨x, (e, y) :: w, isCycle_cons_of_path hT.1 heT hxy hw hnd⟩

/-- For a spanning tree `T` of `G` and an edge `e ∉ E(T)` of `G` with ends `x` and `y`:
`G.fundCycle T e` is `e` together with the edges of any path of `T` joining `y` to `x`. -/
theorem fundCycle_eq_insert_path {G T : Graph α β} {e : β} {x y : α}
    (hT : T.IsSpanningTree G) (hxy : G.IsLink e x y) (heT : e ∉ E(T)) {w : List (β × α)}
    (hw : T.IsWalk y w x) (hnd : (y :: w.map Prod.snd).Nodup) :
    G.fundCycle T e = insert e {f | f ∈ w.map Prod.fst} := by
  rw [fundCycle_eq_edges_of_isCycle hT hxy.edge_mem heT (isCycle_cons_of_path hT.1 heT hxy hw hnd)]
  ext f
  simp

end Graph
