/-
Exchange of an edge in a spanning tree of a multigraph.
-/
import Canon.Combinatorics.Multigraph.TuttePolynomial

/-!
# Exchange of an edge in a spanning tree

When an edge `e` of a spanning tree is taken out, two components are left. An edge `f` of the graph
put in its place gives a spanning tree again exactly when it joins the two components. Sets of edges
stand for the spanning subgraphs with these edges.

## Main results

* `Graph.isTree_restrict_insert_iff`: the exchange of `e` for `f` in a spanning tree.
* `Graph.isTree_restrict_sdiff_iff`: the edges that can be taken out of a spanning tree with an edge
  added are those that are not bridges.
-/

namespace Graph

variable {α β : Type*} {G T : Graph α β} {S : Set β} {e f : β} {u v x y z : α}

/-- A walk with fewer edges allowed is a walk. -/
theorem reflTransGen_restrict_mono {S' : Set β} (h : S ⊆ S')
    (hxy : Relation.ReflTransGen (G.restrict S).Adj x y) :
    Relation.ReflTransGen (G.restrict S').Adj x y :=
  Relation.ReflTransGen.mono (fun _ _ ⟨g, hg, hl⟩ => ⟨g, h hg, hl⟩) _ _ hxy

/-- A walk that may use the edge `f` with ends `u` and `v` avoids it, or runs from its start to one
end of `f` and from the other end to its goal. -/
theorem reflTransGen_restrict_insert (hf : G.IsLink f u v)
    (h : Relation.ReflTransGen (G.restrict (insert f S)).Adj x y) :
    Relation.ReflTransGen (G.restrict S).Adj x y ∨
      (Relation.ReflTransGen (G.restrict S).Adj x u ∧
        Relation.ReflTransGen (G.restrict S).Adj v y) ∨
      (Relation.ReflTransGen (G.restrict S).Adj x v ∧
        Relation.ReflTransGen (G.restrict S).Adj u y) := by
  induction h with
  | refl => exact .inl .refl
  | @tail y z _ hyz ih =>
    obtain ⟨g, hg, hl⟩ := hyz
    rcases hg with rfl | hg
    · rcases hl.eq_and_eq_or_eq_and_eq hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with ih | ih | ih
        · exact .inr (.inl ⟨ih, .refl⟩)
        · exact .inr (.inl ⟨ih.1, .refl⟩)
        · exact .inl ih.1
      · rcases ih with ih | ih | ih
        · exact .inr (.inr ⟨ih, .refl⟩)
        · exact .inl ih.1
        · exact .inr (.inr ⟨ih.1, .refl⟩)
    · have h : (G.restrict S).Adj y z := ⟨g, hg, hl⟩
      exact ih.imp (·.tail h) (Or.imp (fun i => ⟨i.1, i.2.tail h⟩) fun i => ⟨i.1, i.2.tail h⟩)

/-- Deleting an edge of a spanning subgraph takes it out of the set of edges. -/
theorem deleteEdges_restrict_singleton (G : Graph α β) (S : Set β) (e : β) :
    (G.restrict S).deleteEdges {e} = G.restrict (S \ {e}) := by
  refine Graph.ext rfl fun g x y => ?_
  simp only [deleteEdges_isLink, restrict_isLink, Set.mem_singleton_iff, Set.mem_sdiff]
  tauto

/-- An edge of a spanning subgraph is a bridge when its ends are not joined by the other edges. -/
theorem isBridge_restrict_iff (he : G.IsLink e u v) :
    (G.restrict S).IsBridge e ↔
      e ∈ S ∧ ¬ Relation.ReflTransGen (G.restrict (S \ {e})).Adj u v := by
  rw [IsBridge, deleteEdges_restrict_singleton]
  constructor
  · rintro ⟨x, y, ⟨heS, hl⟩, h⟩
    refine ⟨heS, fun h' => h ⟨hl.left_mem, ?_⟩⟩
    rcases hl.eq_and_eq_or_eq_and_eq he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h'
    · exact symm h'
  · exact fun h => ⟨u, v, ⟨h.1, he⟩, fun h' => h.2 h'.2⟩

/-- A connected spanning subgraph stays connected when an edge that is not a bridge is taken out. -/
theorem Connected.restrict_sdiff (h : (G.restrict S).Connected) (he : G.IsLink e u v)
    (huv : Relation.ReflTransGen (G.restrict (S \ {e})).Adj u v) :
    (G.restrict (S \ {e})).Connected := by
  refine ⟨h.1, fun x hx y hy => ⟨hx, ?_⟩⟩
  have hxy := (h.2 hx hy).2
  rcases reflTransGen_restrict_insert he
    (reflTransGen_restrict_mono (S' := insert e (S \ {e})) (by simp) hxy) with h | h | h
  · exact h
  · exact h.1.trans (huv.trans h.2)
  · exact h.1.trans ((symm huv).trans h.2)

/-- **Exchange in a tree.** When the edge `e` of a spanning tree with edges `S` is taken out and the
edge `f` with ends `x` and `y` is put in, the result is a spanning tree exactly when `x` and `y` are
not joined in the tree without `e`. -/
theorem isTree_restrict_insert_iff (hS : (G.restrict S).IsTree) (heS : e ∈ S)
    (he : G.IsLink e u v) (hf : G.IsLink f x y) :
    (G.restrict (insert f (S \ {e}))).IsTree ↔
      ¬ Relation.ReflTransGen (G.restrict (S \ {e})).Adj x y := by
  have hb : ∀ {g a b}, g ∈ S → G.IsLink g a b →
      ¬ Relation.ReflTransGen (G.restrict (S \ {g})).Adj a b := fun hg hl =>
    ((isBridge_restrict_iff hl).1 (hS.2 ⟨hl.edge_mem, hg⟩)).2
  have huv := hb heS he
  have hne : ¬ (G.restrict (S \ {e})).Connected := fun h =>
    huv (h.2 he.left_mem he.right_mem).2
  constructor
  · intro h hxy
    by_cases hfe : f ∈ S \ {e}
    · rw [Set.insert_eq_of_mem hfe] at h
      exact hne h.1
    · refine ((isBridge_restrict_iff hf).1 (h.2 ⟨hf.edge_mem, by simp⟩)).2 ?_
      rwa [Set.insert_sdiff_self_of_notMem hfe]
  · intro hxy
    have hfe : f ∉ S \ {e} := fun h => hxy (.single ⟨f, h, hf⟩)
    have huse : Relation.ReflTransGen (G.restrict (insert f (S \ {e}))).Adj u v := by
      rcases reflTransGen_restrict_insert he (reflTransGen_restrict_mono (S' := insert e (S \ {e}))
        (by simp) (hS.1.2 hf.left_mem hf.right_mem).2) with h | h | h
      · exact (hxy h).elim
      · exact ((symm (reflTransGen_restrict_mono (Set.subset_insert _ _) h.1)).tail
          ⟨f, by simp, hf⟩).trans
            (symm (reflTransGen_restrict_mono (Set.subset_insert _ _) h.2))
      · exact (reflTransGen_restrict_mono (Set.subset_insert _ _) h.2).trans
          ((Relation.ReflTransGen.single ⟨f, by simp, hf.symm⟩).trans
            (reflTransGen_restrict_mono (Set.subset_insert _ _) h.1))
    refine ⟨⟨hS.1.1, fun a ha b hb => ⟨ha, ?_⟩⟩, fun g hg => ?_⟩
    · rcases reflTransGen_restrict_insert he (reflTransGen_restrict_mono (S' := insert e (S \ {e}))
        (by simp) (hS.1.2 ha hb).2) with h | h | h
      · exact reflTransGen_restrict_mono (Set.subset_insert _ _) h
      · exact (reflTransGen_restrict_mono (Set.subset_insert _ _) h.1).trans
          (huse.trans (reflTransGen_restrict_mono (Set.subset_insert _ _) h.2))
      · exact (reflTransGen_restrict_mono (Set.subset_insert _ _) h.1).trans
          ((symm huse).trans
            (reflTransGen_restrict_mono (Set.subset_insert _ _) h.2))
    · obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet hg.1
      refine (isBridge_restrict_iff hab).2 ⟨hg.2, fun h => ?_⟩
      rcases hg.2 with rfl | hgS
      · rw [Set.insert_sdiff_self_of_notMem hfe] at h
        rcases hab.eq_and_eq_or_eq_and_eq hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxy h
        · exact hxy (symm h)
      · have hgab := hb hgS.1 hab
        have hsub : (S \ {e}) \ {g} ⊆ S \ {g} := fun _ h => ⟨h.1.1, h.2⟩
        have hsub' : (S \ {e}) \ {g} ⊆ S \ {e} := fun _ h => h.1
        have hgf : g ≠ f := fun h => hfe (h ▸ hgS)
        rw [Set.insert_sdiff_of_notMem _ (by simpa using hgf.symm)] at h
        rcases reflTransGen_restrict_insert hf h with h | h | h
        · exact hgab (reflTransGen_restrict_mono hsub h)
        · exact hxy ((symm (reflTransGen_restrict_mono hsub' h.1)).trans
            ((Relation.ReflTransGen.single ⟨g, hgS, hab⟩).trans
              (symm (reflTransGen_restrict_mono hsub' h.2))))
        · exact hxy ((reflTransGen_restrict_mono hsub' h.2).trans
            ((Relation.ReflTransGen.single ⟨g, hgS, hab.symm⟩).trans
              (reflTransGen_restrict_mono hsub' h.1)))

/-- **Exchange in a cycle.** Let the edge `e` be added to a spanning tree with edges `S`. An edge
`f` of the result can be taken out, with a spanning tree left, exactly when it is not a bridge. -/
theorem isTree_restrict_sdiff_iff (hS : (G.restrict S).IsTree) (heS : e ∉ S) (he : e ∈ E(G))
    (hf : f ∈ E(G)) (hfS : f ∈ insert e S) :
    (G.restrict (insert e S \ {f})).IsTree ↔ ¬ (G.restrict (insert e S)).IsBridge f := by
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet hf
  rw [isBridge_restrict_iff hab, not_and, not_not]
  refine ⟨fun h _ => (h.1.2 hab.left_mem hab.right_mem).2, fun h => ?_⟩
  have h := h hfS
  rcases hfS with rfl | hfS
  · rwa [Set.insert_sdiff_self_of_notMem heS]
  · have hne : e ≠ f := fun h => heS (h ▸ hfS)
    rw [Set.insert_sdiff_of_notMem _ (by simpa using hne)] at h ⊢
    refine (isTree_restrict_insert_iff hS hfS hab hxy).2 fun hxy' => ?_
    refine ((isBridge_restrict_iff hab).1 (hS.2 ⟨hf, hfS⟩)).2 ?_
    rcases reflTransGen_restrict_insert hxy h with h | h | h
    · exact h
    · exact h.1.trans (hxy'.trans h.2)
    · exact h.1.trans ((symm hxy').trans h.2)

/-- A spanning subgraph is given by its edges. -/
theorem IsSpanningSubgraph.restrict_edgeSet (h : T ≤s G) : G.restrict E(T) = T :=
  Graph.ext h.vertexSet_eq.symm fun _ _ _ =>
    ⟨fun hl => (h.le.isLink_iff hl.1).2 hl.2, fun hl => ⟨hl.edge_mem, h.le.isLink_mono hl⟩⟩

/-- A spanning subgraph of an acyclic graph is acyclic. -/
theorem IsAcyclic.restrict_mono {S' : Set β} (h : (G.restrict S').IsAcyclic) (hS : S ⊆ S') :
    (G.restrict S).IsAcyclic := by
  intro g hg
  obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet hg.1
  exact (isBridge_restrict_iff hab).2 ⟨hg.2, fun h' =>
    ((isBridge_restrict_iff hab).1 (h ⟨hg.1, hS hg.2⟩)).2
      (reflTransGen_restrict_mono (Set.sdiff_subset_sdiff_left hS) h')⟩

/-- Vertices that are joined are joined by finitely many edges. -/
theorem exists_finset_reflTransGen (h : Relation.ReflTransGen (G.restrict S).Adj x y) :
    ∃ F : Finset β, ↑F ⊆ S ∧ Relation.ReflTransGen (G.restrict (F : Set β)).Adj x y := by
  classical
  induction h with
  | refl => exact ⟨∅, by simp, .refl⟩
  | tail _ h ih =>
    obtain ⟨F, hF, hxy⟩ := ih
    obtain ⟨g, hg, hl⟩ := h
    refine ⟨insert g F, by simp [Set.insert_subset_iff, hg, hF], ?_⟩
    exact (reflTransGen_restrict_mono (by simp) hxy).tail ⟨g, by simp, hl⟩

/-- In a tree two vertices are joined already by the edges that separate them. -/
theorem reflTransGen_of_separating (hS : (G.restrict S).IsAcyclic)
    (h : Relation.ReflTransGen (G.restrict S).Adj x y) :
    Relation.ReflTransGen (G.restrict
      {f ∈ S | ¬ Relation.ReflTransGen (G.restrict (S \ {f})).Adj x y}).Adj x y := by
  classical
  obtain ⟨F, hF, hxy⟩ := exists_finset_reflTransGen h
  induction F using Finset.strongInduction with
  | H F ih =>
    by_cases hmin : ∀ f ∈ F, ¬ Relation.ReflTransGen (G.restrict ((F : Set β) \ {f})).Adj x y
    · refine reflTransGen_restrict_mono (fun f hf => ⟨hF hf, fun hjoin => ?_⟩) hxy
      by_cases hfG : f ∈ E(G)
      · obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet hfG
        have hbr := ((isBridge_restrict_iff hab).1 (hS ⟨hfG, hF hf⟩)).2
        have hsub : (F : Set β) \ {f} ⊆ S \ {f} := Set.sdiff_subset_sdiff_left hF
        rcases reflTransGen_restrict_insert hab
          (reflTransGen_restrict_mono (S' := insert f ((F : Set β) \ {f})) (by simp) hxy)
          with h | h | h
        · exact hmin f hf h
        · exact hbr ((symm (reflTransGen_restrict_mono hsub h.1)).trans
            (hjoin.trans (symm (reflTransGen_restrict_mono hsub h.2))))
        · exact hbr ((reflTransGen_restrict_mono hsub h.2).trans
            ((symm hjoin).trans (reflTransGen_restrict_mono hsub h.1)))
      · refine hmin f hf (Relation.ReflTransGen.mono (fun _ _ ⟨g, hg, hl⟩ => ⟨g, ⟨hg, ?_⟩, hl⟩)
          _ _ hxy)
        rintro rfl
        exact hfG hl.edge_mem
    · push Not at hmin
      obtain ⟨f, hf, hj⟩ := hmin
      refine ih (F.erase f) (Finset.erase_ssubset hf)
        (fun g hg => hF (Finset.mem_of_mem_erase hg)) ?_
      rwa [Finset.coe_erase]

end Graph
