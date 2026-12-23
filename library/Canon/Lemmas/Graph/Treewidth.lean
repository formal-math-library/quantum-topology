import Canon.Graph.Treewidth
import Canon.Lemmas.Graph.TreeHelly

/-!
# Bounds for the treewidth of a multigraph

* `Graph.TreeDecomposition.exists_subset_bag_of_pairwise_adj`: vertices that are adjacent two by
  two lie in one bag of every tree decomposition.
* `Graph.TreeDecomposition.not_isLink_of_forall_notMem_bag`: the separation property of a rooted
  tree decomposition.
* `Graph.treewidth_le_width`: the treewidth is at most the width of every tree decomposition with
  finitely many nodes, whatever the type of the nodes.
* `Graph.card_sub_one_le_treewidth`, `Graph.treewidth_le_ncard_sub_one`: a clique with `k`
  vertices forces treewidth at least `k - 1`, and a graph with `n` vertices has treewidth at most
  `n - 1`.
* `Graph.treewidth_le_of_adj`: the treewidth only grows when vertices and adjacencies between
  distinct vertices are added; loops and parallel edges do not matter.
-/

namespace Graph

open scoped Graph

variable {α β γ : Type*} {G : Graph α β}

namespace TreeDecomposition

variable {ι κ : Type*}

/-- No bag has more vertices than the width plus one. -/
theorem card_bag_le [Fintype ι] (T : G.TreeDecomposition ι) (i : ι) :
    ((T.bag i).card : ℤ) ≤ T.width + 1 := by
  have h : (T.bag i).card ≤ Finset.univ.sup fun i => (T.bag i).card :=
    Finset.le_sup (f := fun i => (T.bag i).card) (Finset.mem_univ i)
  unfold width
  omega

/-- The width of a tree decomposition is at least `-1`. -/
theorem neg_one_le_width [Fintype ι] (T : G.TreeDecomposition ι) : -1 ≤ T.width := by
  unfold width
  omega

/-- Some bag has exactly the width plus one vertices. -/
theorem exists_card_bag_eq [Fintype ι] (T : G.TreeDecomposition ι) :
    ∃ i, ((T.bag i).card : ℤ) = T.width + 1 := by
  obtain ⟨i₀⟩ := T.isTree.1.nonempty
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩
    fun i => (T.bag i).card
  refine ⟨i, ?_⟩
  unfold width
  rw [hi]
  omega

/-- If every bag has at most `k + 1` vertices, the width is at most `k`. -/
theorem width_le_of_card_bag_le [Fintype ι] (T : G.TreeDecomposition ι) {k : ℤ}
    (h : ∀ i, ((T.bag i).card : ℤ) ≤ k + 1) : T.width ≤ k := by
  obtain ⟨i, hi⟩ := T.exists_card_bag_eq
  have := h i
  omega

/-- A tree decomposition carried along a bijection of the nodes. -/
def reindex (T : G.TreeDecomposition ι) (e : ι ≃ κ) : G.TreeDecomposition κ where
  tree := T.tree.comap e.symm
  isTree := (SimpleGraph.Iso.comap e.symm T.tree).isTree_iff.2 T.isTree
  bag j := T.bag (e.symm j)
  bag_subset j := T.bag_subset _
  exists_mem_bag v hv := by
    obtain ⟨i, hi⟩ := T.exists_mem_bag v hv
    exact ⟨e i, by simpa using hi⟩
  exists_bag_of_isLink := by
    intro e' x y h
    obtain ⟨i, hi⟩ := T.exists_bag_of_isLink h
    exact ⟨e i, by simpa using hi⟩
  preconnected v := by
    let f : T.tree.induce {i | v ∈ T.bag i} →g
        (T.tree.comap e.symm).induce {j | v ∈ T.bag (e.symm j)} :=
      ⟨fun x => ⟨e x.1, by
        show v ∈ T.bag (e.symm (e x.1))
        rw [Equiv.symm_apply_apply]
        exact x.2⟩, fun {a b} h => by
        show T.tree.Adj (e.symm (e a.1)) (e.symm (e b.1))
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact h⟩
    refine (T.preconnected v).map f ?_
    rintro ⟨j, hj⟩
    exact ⟨⟨e.symm j, hj⟩, Subtype.ext (e.apply_symm_apply j)⟩

/-- Carrying a tree decomposition along a bijection of the nodes does not change its width. -/
theorem width_reindex [Fintype ι] [Fintype κ] (T : G.TreeDecomposition ι) (e : ι ≃ κ) :
    (T.reindex e).width = T.width := by
  have h : (Finset.univ.sup fun j => ((T.reindex e).bag j).card) =
      Finset.univ.sup fun i => (T.bag i).card := by
    apply le_antisymm
    · exact Finset.sup_le fun j _ =>
        Finset.le_sup (f := fun i => (T.bag i).card) (Finset.mem_univ (e.symm j))
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun j => ((T.reindex e).bag j).card) (Finset.mem_univ (e i))
      simpa [reindex] using this
  unfold width
  rw [h]

/-- Vertices that are adjacent two by two lie in one bag of every tree decomposition: the parts of
the tree where they occur meet two by two, so they have a common node. -/
theorem exists_subset_bag_of_pairwise_adj [Finite ι] (T : G.TreeDecomposition ι) (K : Finset α)
    (hKV : (K : Set α) ⊆ V(G)) (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) :
    ∃ i, K ⊆ T.bag i := by
  have hpair : ∀ v w : K, ({i | (v : α) ∈ T.bag i} ∩ {i | (w : α) ∈ T.bag i}).Nonempty := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨i, hi⟩ := T.exists_mem_bag x (hKV hx)
      exact ⟨i, hi, hi⟩
    · obtain ⟨e, he⟩ := hK x hx y hy hxy
      obtain ⟨i, hi⟩ := T.exists_bag_of_isLink he
      exact ⟨i, hi.1, hi.2⟩
  obtain ⟨i, hi⟩ := T.isTree.exists_forall_mem_of_pairwise_inter
    (fun v : K => {i | (v : α) ∈ T.bag i}) hpair (fun v => T.preconnected v)
  exact ⟨i, fun v hv => hi ⟨v, hv⟩⟩

/-- A clique with `k` vertices forces width at least `k - 1`. -/
theorem card_sub_one_le_width [Fintype ι] (T : G.TreeDecomposition ι) (K : Finset α)
    (hKV : (K : Set α) ⊆ V(G)) (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) :
    (K.card : ℤ) - 1 ≤ T.width := by
  obtain ⟨i, hi⟩ := T.exists_subset_bag_of_pairwise_adj K hKV hK
  have h1 := T.card_bag_le i
  have h2 : (K.card : ℤ) ≤ (T.bag i).card := by exact_mod_cast Finset.card_le_card hi
  omega

/-- The decomposition of a graph with finitely many vertices into one bag. -/
noncomputable def single (hV : V(G).Finite) : G.TreeDecomposition (Fin 1) where
  tree := ⊥
  isTree := SimpleGraph.IsTree.of_subsingleton
  bag _ := hV.toFinset
  bag_subset _ := by simp
  exists_mem_bag v hv := ⟨0, by simpa using hv⟩
  exists_bag_of_isLink := by
    intro e x y h
    exact ⟨0, by simpa using h.left_mem, by simpa using h.right_mem⟩
  preconnected v := by
    have : Subsingleton ↥{i : Fin 1 | v ∈ hV.toFinset} := inferInstance
    exact SimpleGraph.Preconnected.of_subsingleton

/-- The width of the decomposition into one bag is the number of vertices minus one. -/
theorem width_single (hV : V(G).Finite) : (single hV).width = (V(G).ncard : ℤ) - 1 := by
  unfold width
  simp [single, Set.ncard_eq_toFinset_card _ hV]

/-- The bags of a decomposition of `G`, cut down to the vertices of a graph `H` with fewer
vertices and fewer adjacencies between distinct vertices, decompose `H`. -/
noncomputable def restrict (T : G.TreeDecomposition ι) (H : Graph α γ) (hV : V(H) ⊆ V(G))
    (hadj : ∀ x y, x ≠ y → H.Adj x y → G.Adj x y) : H.TreeDecomposition ι := by
  classical
  exact
  { tree := T.tree
    isTree := T.isTree
    bag := fun i => (T.bag i).filter (· ∈ V(H))
    bag_subset := fun i x hx => (Finset.mem_filter.1 hx).2
    exists_mem_bag := fun v hv => by
      obtain ⟨i, hi⟩ := T.exists_mem_bag v (hV hv)
      exact ⟨i, Finset.mem_filter.2 ⟨hi, hv⟩⟩
    exists_bag_of_isLink := by
      intro e x y h
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨i, hi⟩ := T.exists_mem_bag x (hV h.left_mem)
        exact ⟨i, Finset.mem_filter.2 ⟨hi, h.left_mem⟩, Finset.mem_filter.2 ⟨hi, h.left_mem⟩⟩
      · obtain ⟨e', he'⟩ := hadj x y hxy ⟨e, h⟩
        obtain ⟨i, hi⟩ := T.exists_bag_of_isLink he'
        exact ⟨i, Finset.mem_filter.2 ⟨hi.1, h.left_mem⟩, Finset.mem_filter.2 ⟨hi.2, h.right_mem⟩⟩
    preconnected := fun v => by
      by_cases hv : v ∈ V(H)
      · have h : {i | v ∈ (T.bag i).filter (· ∈ V(H))} = {i | v ∈ T.bag i} := by
          ext i
          simp [hv]
        rw [h]
        exact T.preconnected v
      · intro a
        exact absurd (Finset.mem_filter.1 a.2).2 hv }

/-- The decomposition of a graph in which no two distinct vertices are adjacent into one-element
bags, one for each vertex, along a star. -/
noncomputable def singletons (h : ∀ x y, G.Adj x y → x = y) (r : V(G)) :
    G.TreeDecomposition V(G) where
  tree := SimpleGraph.starGraph r
  isTree := SimpleGraph.isTree_starGraph r
  bag i := {(i : α)}
  bag_subset i := by simp
  exists_mem_bag v hv := ⟨⟨v, hv⟩, by simp⟩
  exists_bag_of_isLink := by
    intro e x y hxy
    obtain rfl := h x y ⟨e, hxy⟩
    exact ⟨⟨x, hxy.left_mem⟩, by simp⟩
  preconnected v := by
    refine SimpleGraph.preconnected_induce_starGraph (Or.inr ?_)
    intro i hi j hj
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton] at hi hj
    exact Subtype.ext (hi.symm.trans hj)

/-- Cutting the bags down does not increase the width. -/
theorem width_restrict_le [Fintype ι] (T : G.TreeDecomposition ι) (H : Graph α γ)
    (hV : V(H) ⊆ V(G)) (hadj : ∀ x y, x ≠ y → H.Adj x y → G.Adj x y) :
    (T.restrict H hV hadj).width ≤ T.width := by
  classical
  refine width_le_of_card_bag_le _ fun i => le_trans ?_ (T.card_bag_le i)
  exact_mod_cast Finset.card_filter_le _ _

/-- Two nodes whose bags contain a vertex are joined by a walk of the tree along which every bag
contains the vertex. -/
theorem exists_walk_forall_mem_bag (T : G.TreeDecomposition ι) {v : α} {i j : ι}
    (hi : v ∈ T.bag i) (hj : v ∈ T.bag j) :
    ∃ p : T.tree.Walk i j, ∀ k ∈ p.support, v ∈ T.bag k := by
  obtain ⟨q⟩ := T.preconnected v ⟨i, hi⟩ ⟨j, hj⟩
  let f : T.tree.induce {i | v ∈ T.bag i} →g T.tree := (SimpleGraph.Embedding.induce _).toHom
  refine ⟨q.map f, fun k hk => ?_⟩
  have hk' : k ∈ q.support.map f := by
    rw [← SimpleGraph.Walk.support_map]
    exact hk
  obtain ⟨k', -, rfl⟩ := List.mem_map.1 hk'
  exact k'.2

/-- A node whose bag contains neither end of an edge does not separate the bags of the two ends:
a walk of the tree joins them without passing through the node. -/
theorem exists_walk_notMem_support_of_isLink (T : G.TreeDecomposition ι) {e : β} {x y : α}
    (h : G.IsLink e x y) {b j k : ι} (hx : x ∉ T.bag b) (hy : y ∉ T.bag b)
    (hj : x ∈ T.bag j) (hk : y ∈ T.bag k) : ∃ p : T.tree.Walk j k, b ∉ p.support := by
  obtain ⟨m, hxm, hym⟩ := T.exists_bag_of_isLink h
  obtain ⟨p, hp⟩ := T.exists_walk_forall_mem_bag hj hxm
  obtain ⟨q, hq⟩ := T.exists_walk_forall_mem_bag hym hk
  refine ⟨p.append q, fun hb => ?_⟩
  rcases (SimpleGraph.Walk.mem_support_append_iff p q).1 hb with hb | hb
  · exact hx (hp b hb)
  · exact hy (hq b hb)

/-- The separation property of a tree decomposition rooted at `r`.  Say that a node lies below
`b` when every walk from it to the root passes through `b`.  A vertex outside the bag of `b` that
lies in a bag below `b` is not joined by an edge to a vertex that lies in no bag below `b`. -/
theorem not_isLink_of_forall_notMem_bag (T : G.TreeDecomposition ι) (r b : ι) {e : β} {x y : α}
    {j : ι} (hj : x ∈ T.bag j) (hjb : ∀ p : T.tree.Walk j r, b ∈ p.support) (hx : x ∉ T.bag b)
    (hy : ∀ k, (∀ p : T.tree.Walk k r, b ∈ p.support) → y ∉ T.bag k) : ¬G.IsLink e x y := by
  intro h
  obtain ⟨m, hxm, hym⟩ := T.exists_bag_of_isLink h
  obtain ⟨q, hq⟩ := T.exists_walk_forall_mem_bag hj hxm
  have hm : ¬∀ p : T.tree.Walk m r, b ∈ p.support := fun hm => hy m hm hym
  push Not at hm
  obtain ⟨p, hp⟩ := hm
  rcases (SimpleGraph.Walk.mem_support_append_iff q p).1 (hjb (q.append p)) with hb | hb
  · exact hx (hq b hb)
  · exact hp hb

end TreeDecomposition

/-- The widths of the tree decompositions of a graph are bounded below. -/
theorem bddBelow_width (G : Graph α β) :
    BddBelow {w | ∃ (n : ℕ) (T : G.TreeDecomposition (Fin n)), T.width = w} :=
  ⟨-1, by
    rintro w ⟨n, T, rfl⟩
    exact T.neg_one_le_width⟩

/-- The treewidth is at most the width of every tree decomposition with finitely many nodes: the
numbering of the nodes in the definition of the treewidth is no restriction. -/
theorem treewidth_le_width {ι : Type*} [Fintype ι] (T : G.TreeDecomposition ι) :
    G.treewidth ≤ T.width := by
  refine csInf_le G.bddBelow_width ⟨Fintype.card ι, T.reindex (Fintype.equivFin ι), ?_⟩
  exact T.width_reindex _

/-- A lower bound for the widths of all tree decompositions of a graph with finitely many vertices
is a lower bound for its treewidth. -/
theorem le_treewidth (hV : V(G).Finite) {k : ℤ}
    (h : ∀ (n : ℕ) (T : G.TreeDecomposition (Fin n)), k ≤ T.width) : k ≤ G.treewidth := by
  refine le_csInf ⟨_, 1, TreeDecomposition.single hV, rfl⟩ ?_
  rintro w ⟨n, T, rfl⟩
  exact h n T

/-- A graph with finitely many vertices has a tree decomposition whose width is the treewidth. -/
theorem exists_width_eq_treewidth (hV : V(G).Finite) :
    ∃ (n : ℕ) (T : G.TreeDecomposition (Fin n)), T.width = G.treewidth := by
  have hne : {w | ∃ (n : ℕ) (T : G.TreeDecomposition (Fin n)), T.width = w}.Nonempty :=
    ⟨_, 1, TreeDecomposition.single hV, rfl⟩
  exact Int.csInf_mem hne G.bddBelow_width

/-- The treewidth is at least `-1`. -/
theorem neg_one_le_treewidth (G : Graph α β) : -1 ≤ G.treewidth := by
  by_cases h : {w | ∃ (n : ℕ) (T : G.TreeDecomposition (Fin n)), T.width = w}.Nonempty
  · refine le_csInf h ?_
    rintro w ⟨n, T, rfl⟩
    exact T.neg_one_le_width
  · rw [Set.not_nonempty_iff_eq_empty] at h
    simp [treewidth, h]

/-- A graph with `n` vertices has treewidth at most `n - 1`. -/
theorem treewidth_le_ncard_sub_one (hV : V(G).Finite) : G.treewidth ≤ (V(G).ncard : ℤ) - 1 :=
  (treewidth_le_width _).trans_eq (TreeDecomposition.width_single hV)

/-- A clique with `k` vertices forces treewidth at least `k - 1`. -/
theorem card_sub_one_le_treewidth (hV : V(G).Finite) (K : Finset α) (hKV : (K : Set α) ⊆ V(G))
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) : (K.card : ℤ) - 1 ≤ G.treewidth :=
  le_treewidth hV fun _ T => T.card_sub_one_le_width K hKV hK

/-- A graph whose finitely many vertices are adjacent two by two has treewidth one less than the
number of its vertices. -/
theorem treewidth_eq_of_pairwise_adj (K : Finset α) (hKV : V(G) = K)
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) : G.treewidth = (K.card : ℤ) - 1 := by
  have hV : V(G).Finite := hKV ▸ K.finite_toSet
  apply le_antisymm
  · have h := treewidth_le_ncard_sub_one hV
    rwa [hKV, Set.ncard_coe_finset] at h
  · exact card_sub_one_le_treewidth hV K hKV.ge hK

/-- The treewidth only grows when vertices and adjacencies between distinct vertices are added.
In particular loops and parallel edges do not matter. -/
theorem treewidth_le_of_adj {H : Graph α γ} (hG : V(G).Finite) (hV : V(H) ⊆ V(G))
    (hadj : ∀ x y, x ≠ y → H.Adj x y → G.Adj x y) : H.treewidth ≤ G.treewidth := by
  obtain ⟨n, T, hT⟩ := exists_width_eq_treewidth hG
  rw [← hT]
  exact (treewidth_le_width _).trans (T.width_restrict_le H hV hadj)

/-- Two graphs with the same finitely many vertices and the same adjacencies between distinct
vertices have the same treewidth. -/
theorem treewidth_congr {H : Graph α γ} (hG : V(G).Finite) (hV : V(H) = V(G))
    (hadj : ∀ x y, x ≠ y → (H.Adj x y ↔ G.Adj x y)) : H.treewidth = G.treewidth :=
  le_antisymm (treewidth_le_of_adj hG hV.le fun x y h => (hadj x y h).1)
    (treewidth_le_of_adj (hV ▸ hG) hV.ge fun x y h => (hadj x y h).2)

/-- The graph without vertices has treewidth `-1`. -/
theorem treewidth_eq_neg_one (hV : V(G) = ∅) : G.treewidth = -1 := by
  have h := treewidth_eq_of_pairwise_adj (G := G) ∅ (by simpa using hV) (by simp)
  simpa using h

/-- A graph with finitely many vertices, at least one, has treewidth at least `0`. -/
theorem zero_le_treewidth (hV : V(G).Finite) (hne : V(G).Nonempty) : 0 ≤ G.treewidth := by
  obtain ⟨v, hv⟩ := hne
  have h := card_sub_one_le_treewidth hV {v} (by simpa using hv) (by simp)
  simpa using h

/-- A graph with finitely many vertices in which no two distinct vertices are adjacent has
treewidth at most `0`. -/
theorem treewidth_le_zero_of_adj_imp_eq (hV : V(G).Finite) (h : ∀ x y, G.Adj x y → x = y) :
    G.treewidth ≤ 0 := by
  rcases V(G).eq_empty_or_nonempty with he | ⟨v, hv⟩
  · rw [treewidth_eq_neg_one he]
    decide
  · have := hV.fintype
    refine (treewidth_le_width (TreeDecomposition.singletons h ⟨v, hv⟩)).trans ?_
    exact TreeDecomposition.width_le_of_card_bag_le _ fun i => by
      simp [TreeDecomposition.singletons]

/-- A graph with infinitely many vertices has no tree decomposition with finitely many finite
bags, and its treewidth is the default `0`. -/
theorem treewidth_of_infinite (hV : V(G).Infinite) : G.treewidth = 0 := by
  have h : {w | ∃ (n : ℕ) (T : G.TreeDecomposition (Fin n)), T.width = w} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro w ⟨n, T, -⟩
    have hfin : (⋃ i, (T.bag i : Set α)).Finite :=
      Set.finite_iUnion fun i => (T.bag i).finite_toSet
    refine hV (hfin.subset fun v hv => ?_)
    obtain ⟨i, hi⟩ := T.exists_mem_bag v hv
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  simp [treewidth, h]

end Graph
