/-
Noncrossing forests as graphs and as sets of directed edges.
-/
import Canon.Lemmas.Links.Proofs.FareySet.CrossingChords
import Canon.Published.Combinatorics.NoncrossingForest

/-!
# Noncrossing forests as graphs and as sets of directed edges

`Published.Combinatorics.IsNoncrossingForest` is about a graph on the corners of a polygon and
`NoncrossingPartition.IsForest` about a finite set of ordered pairs of corners.  A set of ordered
pairs is a forest exactly when it never contains an edge in both directions and the graph of its
edges is a noncrossing forest.  The same holds for trees as soon as there is a corner: without
corners the empty set is a tree of ordered pairs, while a graph without vertices is not connected.

## Main results

* `Published.Links.NoncrossingForest.isForest_iff`, `isTree_iff`: from directed edges to graphs.
* `Published.Links.NoncrossingForest.isNoncrossingForest_iff`, `isNoncrossingTree_iff`: from graphs
  to directed edges.
* `Published.Links.NoncrossingForest.isTree_zero`, `not_isNoncrossingTree_zero`: no corners.
-/

namespace Published.Links.NoncrossingForest

open Published.Combinatorics

variable {n : ℕ}

/-- Two corners lie in one component of a set of directed edges exactly when the graph of these
edges joins them. -/
theorem edgeSpan_iff_reachable (T : Finset (Fin n × Fin n)) (x y : Fin n) :
    NoncrossingPartition.edgeSpan T x y ↔
      (SimpleGraph.fromRel fun x y => (x, y) ∈ T).Reachable x y := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      by_cases hxy : x = y
      · exact hxy ▸ .rfl
      · exact SimpleGraph.Adj.reachable ⟨hxy, .inl h⟩
    | refl x => exact .rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · rintro ⟨w⟩
    induction w with
    | nil => exact (NoncrossingPartition.edgeSpan T).refl _
    | cons h _ ih =>
      refine (NoncrossingPartition.edgeSpan T).trans ?_ ih
      rcases h.2 with h | h
      · exact .rel _ _ h
      · exact .symm _ _ (.rel _ _ h)

/-- A directed edge between two components of a set of directed edges lowers their number. -/
theorem card_quotient_insert_lt {T : Finset (Fin n × Fin n)} {e : Fin n × Fin n}
    (he : ¬ NoncrossingPartition.edgeSpan T e.1 e.2) :
    Nat.card (Quotient (NoncrossingPartition.edgeSpan (insert e T))) <
      Nat.card (Quotient (NoncrossingPartition.edgeSpan T)) := by
  have hle := NoncrossingPartition.edgeSpan_mono (Finset.subset_insert e T)
  let f : Quotient (NoncrossingPartition.edgeSpan T) →
      Quotient (NoncrossingPartition.edgeSpan (insert e T)) := Quotient.map' id fun _ _ h => hle h
  have hf : Function.Surjective f := fun z => Quotient.inductionOn z fun x => ⟨Quotient.mk _ x, rfl⟩
  refine lt_of_le_of_ne (Nat.card_le_card_of_surjective f hf) fun h => he ?_
  exact Quotient.exact ((hf.bijective_of_nat_card_le h.ge).injective
    (a₁ := Quotient.mk _ e.1) (a₂ := Quotient.mk _ e.2)
    (Quotient.sound (NoncrossingPartition.edgeSpan_of_mem (Finset.mem_insert_self e T))))

/-- The number of directed edges and the number of their components add up to the number of
corners exactly when no edge occurs in both directions and the graph of the edges has no cycle. -/
theorem card_add_iff (T : Finset (Fin n × Fin n)) (hT : ∀ e ∈ T, e.1 ≠ e.2) :
    T.card + Nat.card (Quotient (NoncrossingPartition.edgeSpan T)) = n ↔
      (∀ e ∈ T, e.swap ∉ T) ∧ (SimpleGraph.fromRel fun x y => (x, y) ∈ T).IsAcyclic := by
  induction T using Finset.induction_on with
  | empty =>
    have hbot : (SimpleGraph.fromRel fun _ _ : Fin n => False) = ⊥ := by ext; simp
    simp [NoncrossingPartition.card_quotient_edgeSpan_empty, hbot]
  | insert e T he ih =>
    replace ih := ih fun f hf => hT f (Finset.mem_insert_of_mem hf)
    have hne := hT e (Finset.mem_insert_self e T)
    have hgraph : (SimpleGraph.fromRel fun x y => (x, y) ∈ insert e T) =
        (SimpleGraph.fromRel fun x y => (x, y) ∈ T) ⊔ SimpleGraph.edge e.1 e.2 := by
      ext x y
      simp only [SimpleGraph.fromRel_adj, Finset.mem_insert, SimpleGraph.sup_adj,
        SimpleGraph.edge_adj, Prod.ext_iff]
      tauto
    have hlow := NoncrossingPartition.card_quotient_le_union (n := n) ∅ T
    rw [Finset.empty_union, NoncrossingPartition.card_quotient_edgeSpan_empty] at hlow
    have hstep := NoncrossingPartition.card_quotient_le_insert T e
    rw [hgraph, SimpleGraph.isAcyclic_sup_fromEdgeSet_iff, Finset.card_insert_of_notMem he,
      ← edgeSpan_iff_reachable]
    by_cases hs : NoncrossingPartition.edgeSpan T e.1 e.2
    · have heq : NoncrossingPartition.edgeSpan (insert e T) = NoncrossingPartition.edgeSpan T :=
        le_antisymm (NoncrossingPartition.edgeSpan_le_iff.2 fun f hf =>
          (Finset.mem_insert.1 hf).elim (fun h => h ▸ hs) NoncrossingPartition.edgeSpan_of_mem)
          (NoncrossingPartition.edgeSpan_mono (Finset.subset_insert e T))
      rw [heq]
      refine ⟨fun h => by omega, fun ⟨h, _, h'⟩ => absurd (h' hs) ?_⟩
      rintro (h' | ⟨-, h' | h'⟩)
      · exact hne h'
      · exact he h'
      · exact h e (Finset.mem_insert_self e T) (Finset.mem_insert_of_mem h')
    · have hlt := card_quotient_insert_lt hs
      rw [show T.card + 1 + Nat.card (Quotient (NoncrossingPartition.edgeSpan (insert e T))) =
        T.card + Nat.card (Quotient (NoncrossingPartition.edgeSpan T)) by omega, ih]
      have hsw : e.swap ∉ T := fun h =>
        hs ((NoncrossingPartition.edgeSpan T).symm (NoncrossingPartition.edgeSpan_of_mem h))
      have hsw' : e.swap ≠ e := fun h => hne (congrArg Prod.snd h)
      constructor
      · rintro ⟨h, h'⟩
        refine ⟨fun f hf hf' => ?_, h', fun h => absurd h hs⟩
        rcases Finset.mem_insert.1 hf with rfl | hf <;>
          rcases Finset.mem_insert.1 hf' with h₁ | hf'
        exacts [hsw' h₁, hsw hf', hsw (h₁ ▸ f.swap_swap.symm ▸ hf), h f hf hf']
      · rintro ⟨h, h', -⟩
        exact ⟨fun f hf hf' => h f (Finset.mem_insert_of_mem hf) (Finset.mem_insert_of_mem hf'), h'⟩

/-- The edges of the graph of a set of directed edges without loops. -/
theorem mem_edgeSet_iff {T : Finset (Fin n × Fin n)} (hT : ∀ e ∈ T, e.1 ≠ e.2) {s : Sym2 (Fin n)} :
    s ∈ (SimpleGraph.fromRel fun x y => (x, y) ∈ T).edgeSet ↔ ∃ e ∈ T, s(e.1, e.2) = s := by
  induction s with | _ x y
  rw [SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨-, h | h⟩
    exacts [⟨_, h, rfl⟩, ⟨_, h, Sym2.eq_swap⟩]
  · rintro ⟨e, he, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hT e he, .inl he⟩, ⟨(hT e he).symm, .inr he⟩]

/-- A finite set of directed edges is a forest in the sense of `NoncrossingPartition.IsForest`
exactly when no edge occurs in both directions and the graph of the edges is a noncrossing forest in
the sense of `Published.Combinatorics.IsNoncrossingForest`. -/
theorem isForest_iff (T : Finset (Fin n × Fin n)) :
    NoncrossingPartition.IsForest T ↔
      (∀ e ∈ T, e.swap ∉ T) ∧
        IsNoncrossingForest (SimpleGraph.fromRel fun x y => (x, y) ∈ T) := by
  have hcross : (∀ e ∈ T, e.1 ≠ e.2) → ((∀ e ∈ T, ∀ f ∈ T, ¬ NoncrossingPartition.Crosses e f) ↔
      ∀ e ∈ (SimpleGraph.fromRel fun x y => (x, y) ∈ T).edgeSet,
        ∀ f ∈ (SimpleGraph.fromRel fun x y => (x, y) ∈ T).edgeSet, ¬ FareySet.Crosses e f) := by
    intro hT
    simp only [CrossingChords.crosses_iff, mem_edgeSet_iff hT]
    refine ⟨?_, fun h e he f hf => h _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩⟩
    rintro h _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩
    exact h e he f hf
  constructor
  · rintro ⟨h, hne, hcard⟩
    obtain ⟨h₁, h₂⟩ := (card_add_iff T hne).1 hcard
    exact ⟨h₁, h₂, (hcross hne).1 h⟩
  · rintro ⟨h₁, h₂, h⟩
    have hne : ∀ e ∈ T, e.1 ≠ e.2 := fun e he h' => h₁ e he (by
      rwa [show e.swap = e from Prod.ext h'.symm h'])
    exact ⟨(hcross hne).2 h, hne, (card_add_iff T hne).2 ⟨h₁, h₂⟩⟩

/-- When there is at least one corner, a finite set of directed edges is a tree in the sense of
`NoncrossingPartition.IsTree` exactly when no edge occurs in both directions and the graph of the
edges is a noncrossing tree in the sense of `Published.Combinatorics.IsNoncrossingTree`. -/
theorem isTree_iff [NeZero n] (T : Finset (Fin n × Fin n)) :
    NoncrossingPartition.IsTree T ↔
      (∀ e ∈ T, e.swap ∉ T) ∧ IsNoncrossingTree (SimpleGraph.fromRel fun x y => (x, y) ∈ T) := by
  have hconn : NoncrossingPartition.edgeSpan T = ⊤ ↔
      (SimpleGraph.fromRel fun x y => (x, y) ∈ T).Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun h => ⟨fun x y => (edgeSpan_iff_reachable T x y).1 (h ▸ trivial), ⟨0⟩⟩, fun h => ?_⟩
    exact top_le_iff.1 fun x y _ => (edgeSpan_iff_reachable T x y).2 (h.1 x y)
  refine ⟨fun h => ?_, fun h => ⟨(isForest_iff T).2 ⟨h.1, h.2.1⟩, hconn.2 h.2.2⟩⟩
  exact ⟨((isForest_iff T).1 h.1).1, ((isForest_iff T).1 h.1).2, hconn.1 h.2⟩

/-- The empty set is a tree in the sense of `NoncrossingPartition.IsTree` on no corners. -/
theorem isTree_zero : NoncrossingPartition.IsTree (∅ : Finset (Fin 0 × Fin 0)) :=
  ⟨NoncrossingPartition.isForest_empty, Setoid.ext fun x => x.elim0⟩

/-- No graph on no corners is a noncrossing tree in the sense of
`Published.Combinatorics.IsNoncrossingTree`. -/
theorem not_isNoncrossingTree_zero (G : SimpleGraph (Fin 0)) : ¬ IsNoncrossingTree G :=
  fun h => h.2.nonempty.elim Fin.elim0

/-- The edges of a graph, each directed to the corner with the larger number. -/
def upward (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n × Fin n) :=
  {e | e.1 < e.2 ∧ G.Adj e.1 e.2}

theorem swap_notMem_upward (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ e ∈ upward G, e.swap ∉ upward G := fun _ he he' =>
  ((Finset.mem_filter.1 he).2.1.trans (Finset.mem_filter.1 he').2.1).false

theorem fromRel_upward (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (SimpleGraph.fromRel fun x y => (x, y) ∈ upward G) = G := by
  ext x y
  simp only [SimpleGraph.fromRel_adj, upward, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => h.2.elim And.right fun h => h.2.symm, fun h => ⟨h.ne, ?_⟩⟩
  exact (lt_or_gt_of_ne h.ne).imp (⟨·, h⟩) (⟨·, h.symm⟩)

/-- A graph is a noncrossing forest in the sense of `Published.Combinatorics.IsNoncrossingForest`
exactly when its edges, directed to the larger numbers, are a forest in the sense of
`NoncrossingPartition.IsForest`. -/
theorem isNoncrossingForest_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsNoncrossingForest G ↔ NoncrossingPartition.IsForest (upward G) := by
  rw [isForest_iff, fromRel_upward, and_iff_right (swap_notMem_upward G)]

/-- When there is at least one corner, a graph is a noncrossing tree in the sense of
`Published.Combinatorics.IsNoncrossingTree` exactly when its edges, directed to the larger numbers,
are a tree in the sense of `NoncrossingPartition.IsTree`. -/
theorem isNoncrossingTree_iff [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsNoncrossingTree G ↔ NoncrossingPartition.IsTree (upward G) := by
  rw [isTree_iff, fromRel_upward, and_iff_right (swap_notMem_upward G)]

end Published.Links.NoncrossingForest
