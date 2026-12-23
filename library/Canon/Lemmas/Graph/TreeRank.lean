import Canon.Lemmas.Graph.FundamentalCutCycle
import Canon.Lemmas.Graph.TutteActivities

/-!
# Spanning trees and activities through the rank function

The notions of `Canon.Combinatorics.Multigraph.TuttePolynomial` (reachability, components,
bridges, trees, spanning trees, activities, and the Tutte polynomial as a sum over spanning trees)
are compared with those built on the rank function of a multigraph (`Graph.numComponentsB`,
`Graph.rank`, `Graph.tuttePolynomialB`):

* `Graph.numComponents_eq_numComponentsB`: the two counts of components agree;
* `Graph.connected_iff_numComponentsB_eq_one`: connected means one component;
* `Graph.isAcyclic_restrict_iff_rank_eq_card`: a set of edges is acyclic iff its rank is its
  number of elements;
* `Graph.isSpanningTree_restrict_iff`: in a finite graph the spanning trees are the connected
  sets of `|V| - 1` edges;
* `Graph.tuttePolynomial_eq_tuttePolynomialB`: Tutte's theorem, the sum over spanning trees is
  the rank generating polynomial, for every total order on the edges.
-/

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-! ### Reachability -/

/-- What a vertex reaches is a vertex. -/
theorem Reachable.right_mem {x y : α} (h : G.Reachable x y) : y ∈ V(G) := by
  obtain ⟨hx, h⟩ := h
  induction h with
  | refl => exact hx
  | tail _ hbc _ => exact hbc.right_mem

/-- Every vertex reaches itself. -/
theorem Reachable.refl {x : α} (hx : x ∈ V(G)) : G.Reachable x x :=
  ⟨hx, .refl⟩

/-- Reachability is symmetric. -/
theorem Reachable.symm {x y : α} (h : G.Reachable x y) : G.Reachable y x :=
  ⟨h.right_mem, reflTransGen_adj_symm h.2⟩

/-- Reachability is transitive. -/
theorem Reachable.trans {x y z : α} (h : G.Reachable x y) (h' : G.Reachable y z) :
    G.Reachable x z :=
  ⟨h.1, h.2.trans h'.2⟩

/-- The two ends of an edge reach each other. -/
theorem IsLink.reachable {e : β} {x y : α} (h : G.IsLink e x y) : G.Reachable x y :=
  ⟨h.left_mem, .single ⟨e, h⟩⟩

/-- A vertex reaches another one iff a path of Mathlib's simple graph of the multigraph joins
them. -/
theorem reachable_iff_toSimpleGraph_reachable {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    G.Reachable x y ↔ G.toSimpleGraph.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  constructor
  · rintro ⟨-, h⟩
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      have hb : b ∈ V(G) := hbc.left_mem
      refine (ih hb).trans ?_
      by_cases hne : (⟨b, hb⟩ : V(G)) = ⟨c, hy⟩
      · rw [hne]
      · exact SimpleGraph.Adj.reachable ⟨hne, hbc⟩
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    refine ⟨hx, ?_⟩
    have key : ∀ u v : V(G), Relation.ReflTransGen G.toSimpleGraph.Adj u v →
        Relation.ReflTransGen G.Adj u.1 v.1 := by
      intro u v huv
      induction huv with
      | refl => exact .refl
      | tail _ hbc ih => exact ih.tail hbc.2
    exact key _ _ h

/-- Reachability, for two vertices, as a statement about Mathlib's simple graph. -/
theorem reachable_iff_exists_toSimpleGraph_reachable {x y : α} :
    G.Reachable x y ↔
      ∃ (hx : x ∈ V(G)) (hy : y ∈ V(G)), G.toSimpleGraph.Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
  ⟨fun h => ⟨h.1, h.right_mem, (reachable_iff_toSimpleGraph_reachable h.1 h.right_mem).1 h⟩,
    fun ⟨hx, hy, h⟩ => (reachable_iff_toSimpleGraph_reachable hx hy).2 h⟩

/-! ### Components -/

/-- The count of the components of a finite multigraph by the sets that the vertices reach agrees
with the count by the classes of the equivalence relation that the links generate. -/
theorem numComponents_eq_numComponentsB [Finite α] [Finite β] (G : Graph α β) :
    G.numComponents = G.numComponentsB := by
  rw [numComponents_eq_natCard, numComponents, ← Nat.card_coe_set_eq]
  symm
  let f : G.toSimpleGraph.ConnectedComponent →
      {C : Set α | ∃ x ∈ V(G), C = {y | G.Reachable x y}} := fun c =>
    ⟨{y | ∃ hy : y ∈ V(G), G.toSimpleGraph.connectedComponentMk ⟨y, hy⟩ = c}, by
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v =>
        refine ⟨v.1, v.2, Set.ext fun y => ?_⟩
        simp only [Set.mem_ofPred_eq, SimpleGraph.ConnectedComponent.eq]
        constructor
        · rintro ⟨hy, h⟩
          exact (reachable_iff_toSimpleGraph_reachable v.2 hy).2 h.symm
        · intro h
          exact ⟨h.right_mem, ((reachable_iff_toSimpleGraph_reachable v.2 h.right_mem).1 h).symm⟩⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro c c' h
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      have hv : v.1 ∈ (f (G.toSimpleGraph.connectedComponentMk v)).1 := ⟨v.2, rfl⟩
      rw [h] at hv
      obtain ⟨_, hv'⟩ : ∃ hy : v.1 ∈ V(G),
          G.toSimpleGraph.connectedComponentMk ⟨v.1, hy⟩ = c' := hv
      exact hv'
  · rintro ⟨C, x, hx, rfl⟩
    refine ⟨G.toSimpleGraph.connectedComponentMk ⟨x, hx⟩, Subtype.ext (Set.ext fun y => ?_)⟩
    simp only [f, Set.mem_ofPred_eq, SimpleGraph.ConnectedComponent.eq]
    constructor
    · rintro ⟨hy, h⟩
      exact (reachable_iff_toSimpleGraph_reachable hx hy).2 h.symm
    · intro h
      exact ⟨h.right_mem, ((reachable_iff_toSimpleGraph_reachable hx h.right_mem).1 h).symm⟩

/-- A multigraph is connected iff it has exactly one component. -/
theorem connected_iff_numComponentsB_eq_one : G.Connected ↔ G.numComponentsB = 1 := by
  rw [numComponents_eq_natCard, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    refine ⟨⟨fun c c' => ?_⟩, ⟨G.toSimpleGraph.connectedComponentMk ⟨x, hx⟩⟩⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      induction c' using SimpleGraph.ConnectedComponent.ind with
      | h w =>
        exact SimpleGraph.ConnectedComponent.eq.2
          ((reachable_iff_toSimpleGraph_reachable v.2 w.2).1 (h v.2 w.2))
  · rintro ⟨hs, ⟨c⟩⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      refine ⟨⟨v.1, v.2⟩, fun x hx y hy => ?_⟩
      exact (reachable_iff_toSimpleGraph_reachable hx hy).2
        (SimpleGraph.ConnectedComponent.eq.1 (Subsingleton.elim _ _))

/-- A finite multigraph is connected iff it has exactly one component. -/
theorem connected_iff_numComponents_eq_one [Finite α] [Finite β] (G : Graph α β) :
    G.Connected ↔ G.numComponents = 1 := by
  rw [numComponents_eq_numComponentsB, connected_iff_numComponentsB_eq_one]

/-! ### Bridges, acyclic sets of edges and the rank -/

/-- Deleting an edge from the subgraph spanned by a set of edges gives the subgraph spanned by
the set without that edge. -/
theorem restrict_deleteEdges_singleton (G : Graph α β) (S : Set β) (e : β) :
    (G.restrict S).deleteEdges {e} = G.restrict (S \ {e}) := by
  refine Graph.ext rfl fun e' x y => ?_
  simp only [restrict_isLink, deleteEdges_isLink, Set.mem_singleton_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h3⟩, h2⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨⟨h1, h2⟩, h3⟩

/-- An edge `e` of a set `S` of edges of a finite multigraph is a bridge of the subgraph spanned
by `S` iff the rank of `S` drops when `e` is taken out. -/
theorem isBridge_restrict_iff_rank (hV : V(G).Finite) {S : Set β} {e : β} (he : e ∈ S)
    (heG : e ∈ E(G)) : (G.restrict S).IsBridge e ↔ G.rank S = G.rank (S \ {e}) + 1 := by
  obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet heG
  have hS : insert e (S \ {e}) = S := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem he]
  have hreach : ((G.restrict S).deleteEdges {e}).Reachable u v ↔
      (G.restrict (S \ {e})).toSimpleGraph.Reachable ⟨u, huv.left_mem⟩ ⟨v, huv.right_mem⟩ := by
    rw [restrict_deleteEdges_singleton]
    exact reachable_iff_toSimpleGraph_reachable _ _
  by_cases hr : (G.restrict (S \ {e})).toSimpleGraph.Reachable ⟨u, huv.left_mem⟩
      ⟨v, huv.right_mem⟩
  · have h1 := rank_insert_of_reachable huv hr
    rw [hS] at h1
    constructor
    · rintro ⟨x, y, hxy, hn⟩
      exfalso
      apply hn
      rcases huv.eq_and_eq_or_eq_and_eq hxy.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hreach.2 hr
      · exact (hreach.2 hr).symm
    · intro h
      omega
  · have h1 := rank_insert_of_not_reachable hV huv hr
    rw [hS] at h1
    exact ⟨fun _ => h1, fun _ => ⟨u, v, ⟨he, huv⟩, fun h => hr (hreach.1 h)⟩⟩

/-- In a multigraph with finitely many vertices the rank of a finite set of edges is at most its
number of elements. -/
theorem rank_coe_le_card (hV : V(G).Finite) (A : Finset β) : G.rank (A : Set β) ≤ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, rank_empty_eq_zero]
    exact Nat.zero_le _
  | insert a A ha ih =>
    rw [Finset.coe_insert, Finset.card_insert_of_notMem ha]
    exact (rank_insert_le hV _ a).trans (Nat.succ_le_succ ih)

/-- A finite set `S` of edges of a multigraph with finitely many vertices spans an acyclic
subgraph iff the rank of `S` is its number of elements. -/
theorem isAcyclic_restrict_iff_rank_eq_card (hV : V(G).Finite) {S : Finset β}
    (hS : (S : Set β) ⊆ E(G)) :
    (G.restrict (S : Set β)).IsAcyclic ↔ G.rank (S : Set β) = S.card := by
  classical
  constructor
  · intro hac
    have key : ∀ A : Finset β, A ⊆ S → G.rank (A : Set β) = A.card := by
      intro A
      induction A using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.coe_empty, rank_empty_eq_zero, Finset.card_empty]
      | insert a A ha ih =>
        intro hAS
        have haS : a ∈ S := hAS (Finset.mem_insert_self a A)
        have hA : A ⊆ S := (Finset.subset_insert a A).trans hAS
        have h1 := ih hA
        have h2 := rank_insert_le hV (A : Set β) a
        have h3 := rank_le_rank_of_subset hV (Set.subset_insert a (A : Set β))
        rw [Finset.coe_insert, Finset.card_insert_of_notMem ha]
        by_contra hne
        have h4 : G.rank (insert a (A : Set β)) = G.rank (A : Set β) := by omega
        have hsub : (A : Set β) ⊆ (S : Set β) \ {a} := fun b hb =>
          ⟨hA hb, fun hba => ha (Set.mem_singleton_iff.1 hba ▸ hb)⟩
        have h5 := rank_insert_eq_of_subset hV hsub h4
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (Finset.mem_coe.2 haS)] at h5
        have h6 := (isBridge_restrict_iff_rank hV (Finset.mem_coe.2 haS) (hS haS)).1
          (hac ⟨hS haS, haS⟩)
        omega
    exact key S (Finset.Subset.refl S)
  · intro hr e he
    have heS : e ∈ S := he.2
    refine (isBridge_restrict_iff_rank hV he.2 he.1).2 ?_
    have h1 := rank_coe_le_card hV (S.erase e)
    rw [Finset.coe_erase, Finset.card_erase_of_mem heS] at h1
    have h2 := rank_insert_le hV ((S : Set β) \ {e}) e
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (Finset.mem_coe.2 heS)] at h2
    have h3 : 0 < S.card := Finset.card_pos.2 ⟨e, heS⟩
    omega

/-- The subgraph spanned by a set of edges is a spanning subgraph. -/
theorem restrict_isSpanningSubgraph (G : Graph α β) (S : Set β) : G.restrict S ≤s G :=
  ⟨restrict_le, rfl⟩

/-- In a multigraph with finitely many vertices, a finite set `S` of edges spans a spanning tree
iff it spans a connected subgraph and has one element less than there are vertices. -/
theorem isSpanningTree_restrict_iff (hV : V(G).Finite) {S : Finset β}
    (hS : (S : Set β) ⊆ E(G)) :
    (G.restrict (S : Set β)).IsSpanningTree G ↔
      (G.restrict (S : Set β)).numComponentsB = 1 ∧ S.card + 1 = V(G).ncard := by
  have h1 := numComponents_restrict_le_ncard hV (S : Set β)
  have h2 := rank_eq_sub_numComponents G (S : Set β)
  constructor
  · rintro ⟨-, hc, hac⟩
    have h3 := connected_iff_numComponentsB_eq_one.1 hc
    have h4 := (isAcyclic_restrict_iff_rank_eq_card hV hS).1 hac
    exact ⟨h3, by omega⟩
  · rintro ⟨h3, h4⟩
    exact ⟨restrict_isSpanningSubgraph G _, connected_iff_numComponentsB_eq_one.2 h3,
      (isAcyclic_restrict_iff_rank_eq_card hV hS).2 (by omega)⟩

/-- A graph with a spanning tree is connected. -/
theorem IsSpanningTree.connected {T : Graph α β} (hT : T.IsSpanningTree G) : G.Connected := by
  obtain ⟨hsub, hconn, -⟩ := hT
  have hV : V(T) = V(G) := hsub.vertexSet_eq
  refine ⟨hV ▸ hconn.1, fun x hx y hy => ⟨hx, ?_⟩⟩
  exact reflTransGen_mono_of (fun p q ⟨e, he⟩ => ⟨e, he.mono hsub.le⟩)
    (hconn.2 (hV ▸ hx) (hV ▸ hy)).2

/-- A spanning tree of a finite multigraph has one edge less than the graph has vertices. -/
theorem IsSpanningTree.ncard_edgeSet_add_one {T : Graph α β} (hV : V(G).Finite)
    (hE : E(G).Finite) (hT : T.IsSpanningTree G) : E(T).ncard + 1 = V(G).ncard := by
  have hsub : E(T) ⊆ E(G) := hT.1.le.edgeSet_mono
  have hET : E(T).Finite := hE.subset hsub
  have hcoe : (hET.toFinset : Set β) = E(T) := hET.coe_toFinset
  have hT' : (G.restrict (hET.toFinset : Set β)).IsSpanningTree G := by
    rw [hcoe, ← hT.eq_restrict]
    exact hT
  have h := ((isSpanningTree_restrict_iff hV (by rw [hcoe]; exact hsub)).1 hT').2
  rwa [← Set.ncard_eq_toFinset_card E(T) hET] at h

/-- A loop lies in no spanning tree. -/
theorem IsSpanningTree.notMem_of_isLoopAt {T : Graph α β} (hT : T.IsSpanningTree G) {e : β}
    {x : α} (h : G.IsLoopAt e x) : e ∉ E(T) := by
  intro he
  obtain ⟨a, b, hab, hn⟩ := hT.2.2 he
  have hab' : G.IsLink e a b := hab.mono hT.1.le
  obtain ⟨rfl, rfl⟩ : a = x ∧ b = x := by
    rcases h.eq_and_eq_or_eq_and_eq hab' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.symm, h2.symm⟩
    · exact ⟨h2.symm, h1.symm⟩
  exact hn ⟨hab.left_mem, .refl⟩

/-- A bridge lies in every spanning tree. -/
theorem IsSpanningTree.mem_of_isBridge {T : Graph α β} (hT : T.IsSpanningTree G) {e : β}
    (h : G.IsBridge e) : e ∈ E(T) := by
  by_contra he
  obtain ⟨x, y, hxy, hn⟩ := h
  obtain ⟨hsub, hconn, -⟩ := hT
  have hV : V(T) = V(G) := hsub.vertexSet_eq
  refine hn ⟨hxy.left_mem, reflTransGen_mono_of ?_
    (hconn.2 (hV ▸ hxy.left_mem) (hV ▸ hxy.right_mem)).2⟩
  rintro p q ⟨f, hf⟩
  exact ⟨f, hf.mono hsub.le, fun hfe => he (Set.mem_singleton_iff.1 hfe ▸ hf.edge_mem)⟩

/-- A connected finite multigraph has a spanning tree. -/
theorem Connected.exists_isSpanningTree (hV : V(G).Finite) (hE : E(G).Finite)
    (hG : G.Connected) : ∃ T : Graph α β, T.IsSpanningTree G := by
  classical
  have hc := connected_iff_numComponentsB_eq_one.1 hG
  have h1 := one_le_eval_tuttePolynomial (R := ℤ) hV hE (x := 1) (y := 1) le_rfl le_rfl
  rw [Int.castRingHom_int, MvPolynomial.eval₂_id,
    eval_one_one_tuttePolynomial_of_connected hV hE hc] at h1
  have h2 : 0 < (hE.toFinset.powerset.filter fun A : Finset β =>
      (G.restrict (A : Set β)).numComponentsB = 1 ∧ A.card + 1 = V(G).ncard).card := by
    exact_mod_cast h1
  obtain ⟨A, hA⟩ := Finset.card_pos.1 h2
  rw [Finset.mem_filter, Finset.mem_powerset, Set.Finite.subset_toFinset] at hA
  exact ⟨_, (isSpanningTree_restrict_iff hV hA.1).2 hA.2⟩

/-- A finite multigraph has a spanning tree iff it is connected. -/
theorem exists_isSpanningTree_iff_connected (hV : V(G).Finite) (hE : E(G).Finite) :
    (∃ T : Graph α β, T.IsSpanningTree G) ↔ G.Connected :=
  ⟨fun ⟨_, hT⟩ => hT.connected, fun hG => hG.exists_isSpanningTree hV hE⟩

/-! ### The cyclomatic number -/

/-- The cyclomatic number of a finite multigraph is the nullity of its edge set. -/
theorem cyclomaticNumber_eq_nullity [Finite α] [Finite β] (G : Graph α β) :
    G.cyclomaticNumber = (G.nullity E(G) : ℤ) := by
  have hV : V(G).Finite := Set.toFinite _
  have hE : E(G).Finite := Set.toFinite _
  have h1 := numComponents_restrict_le_ncard hV E(G)
  rw [restrict_self] at h1
  have h2 := rank_le_ncard_edgeSet_inter hV hE E(G)
  rw [Set.inter_self, rank_edgeSet] at h2
  rw [cyclomaticNumber, nullity, rank_edgeSet, Set.inter_self, numComponents_eq_numComponentsB]
  omega

/-- A finite multigraph is acyclic iff its cyclomatic number is zero. -/
theorem isAcyclic_iff_cyclomaticNumber_eq_zero [Finite α] [Finite β] (G : Graph α β) :
    G.IsAcyclic ↔ G.cyclomaticNumber = 0 := by
  have hV : V(G).Finite := Set.toFinite _
  have hE : E(G).Finite := Set.toFinite _
  have h2 := rank_le_ncard_edgeSet_inter hV hE E(G)
  rw [Set.inter_self] at h2
  have h3 := isAcyclic_restrict_iff_rank_eq_card hV (S := hE.toFinset) hE.coe_toFinset.subset
  rw [hE.coe_toFinset, restrict_self, ← Set.ncard_eq_toFinset_card E(G) hE] at h3
  rw [h3, cyclomaticNumber_eq_nullity, nullity, Set.inter_self]
  omega

/-- The cyclomatic number of a finite multigraph is the number of edges outside any one of its
spanning trees. -/
theorem IsSpanningTree.cyclomaticNumber_eq [Finite α] [Finite β] {T : Graph α β}
    (hT : T.IsSpanningTree G) : G.cyclomaticNumber = ((E(G) \ E(T)).ncard : ℤ) := by
  have hV : V(G).Finite := Set.toFinite _
  have hE : E(G).Finite := Set.toFinite _
  have h1 := hT.ncard_edgeSet_add_one hV hE
  have h2 := (connected_iff_numComponents_eq_one G).1 hT.connected
  have h3 := Set.ncard_sdiff_add_ncard_of_subset hT.1.le.edgeSet_mono hE
  rw [cyclomaticNumber, h2]
  omega

/-! ### Activities -/

section Activities

variable [LinearOrder β]

/-- For a spanning tree of a finite multigraph given by the set `S` of its edges, and `g ∈ S`: an
edge `f` of `G` lies in the cut defined by `g` iff `S` with `g` replaced by `f` spans a connected
subgraph. -/
theorem mem_fundCut_restrict_iff (hV : V(G).Finite) {S : Finset β} (hS : (S : Set β) ⊆ E(G))
    (hT : (G.restrict (S : Set β)).IsSpanningTree G) {g f : β} (hg : g ∈ S) :
    f ∈ G.fundCut (G.restrict (S : Set β)) g ↔
      f ∈ E(G) ∧ (G.restrict ((insert f (S.erase g) : Finset β) : Set β)).numComponentsB = 1 := by
  have hcard := ((isSpanningTree_restrict_iff hV hS).1 hT).2
  have hset : insert f (E(G.restrict (S : Set β)) \ {g}) =
      ((insert f (S.erase g) : Finset β) : Set β) := by
    rw [Finset.coe_insert, Finset.coe_erase, edgeSet_restrict, Set.inter_eq_self_of_subset_right hS]
  rw [fundCut, Set.mem_ofPred_eq, hset]
  refine and_congr_right fun hf => ?_
  have hS' : ((insert f (S.erase g) : Finset β) : Set β) ⊆ E(G) := by
    intro b hb
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb) with rfl | hb
    · exact hf
    · exact hS (Finset.mem_of_mem_erase hb)
  rw [isSpanningTree_restrict_iff hV hS']
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have h1 := numComponents_restrict_le_ncard hV ((insert f (S.erase g) : Finset β) : Set β)
  have h2 := rank_eq_sub_numComponents G ((insert f (S.erase g) : Finset β) : Set β)
  have h3 := rank_coe_le_card hV (insert f (S.erase g))
  have h4 := Finset.card_insert_le f (S.erase g)
  have h5 := Finset.card_erase_of_mem hg
  have h6 : 0 < S.card := Finset.card_pos.2 ⟨g, hg⟩
  omega

/-- For a spanning tree of a finite multigraph given by the set `S` of its edges: an edge is
internally active iff it lies in `S` and comes before or is every edge `f` of `G` for which `S`
with `g` replaced by `f` spans a connected subgraph. -/
theorem isInternallyActive_restrict_iff (hV : V(G).Finite) {S : Finset β}
    (hS : (S : Set β) ⊆ E(G)) (hT : (G.restrict (S : Set β)).IsSpanningTree G) {g : β} :
    G.IsInternallyActive (G.restrict (S : Set β)) g ↔
      g ∈ S ∧ ∀ f ∈ E(G),
        (G.restrict ((insert f (S.erase g) : Finset β) : Set β)).numComponentsB = 1 → g ≤ f := by
  have hE : E(G.restrict (S : Set β)) = (S : Set β) := by
    rw [edgeSet_restrict, Set.inter_eq_self_of_subset_right hS]
  rw [IsInternallyActive, hE]
  constructor
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun f hf hc => ?_⟩
    by_cases hfg : f = g
    · exact hfg ▸ le_rfl
    · exact (h f ((mem_fundCut_restrict_iff hV hS hT hg).2 ⟨hf, hc⟩) hfg).le
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun f hf hfg => ?_⟩
    obtain ⟨hf1, hf2⟩ := (mem_fundCut_restrict_iff hV hS hT hg).1 hf
    exact lt_of_le_of_ne (h f hf1 hf2) (Ne.symm hfg)

/-- For a spanning tree of a finite multigraph given by the set `S` of its edges: an edge is
externally active iff it is an edge `g` of `G` outside `S` that comes before every `f ∈ S` for
which `S` with `f` replaced by `g` spans a connected subgraph. -/
theorem isExternallyActive_restrict_iff (hV : V(G).Finite) {S : Finset β}
    (hS : (S : Set β) ⊆ E(G)) (hT : (G.restrict (S : Set β)).IsSpanningTree G) {g : β} :
    G.IsExternallyActive (G.restrict (S : Set β)) g ↔
      g ∈ E(G) ∧ g ∉ S ∧ ∀ f ∈ S,
        (G.restrict (((insert g S).erase f : Finset β) : Set β)).numComponentsB = 1 → g ≤ f := by
  have hE : E(G.restrict (S : Set β)) = (S : Set β) := by
    rw [edgeSet_restrict, Set.inter_eq_self_of_subset_right hS]
  have hcard := ((isSpanningTree_restrict_iff hV hS).1 hT).2
  have hset : ∀ f, (E(G.restrict (S : Set β)) ∪ {g}) \ {f} =
      (((insert g S).erase f : Finset β) : Set β) := by
    intro f
    rw [Finset.coe_erase, Finset.coe_insert, hE, Set.union_singleton]
  have hS' : g ∈ E(G) → ∀ f, (((insert g S).erase f : Finset β) : Set β) ⊆ E(G) := by
    intro hg f b hb
    rcases Finset.mem_insert.1 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hb)) with rfl | hb
    · exact hg
    · exact hS hb
  rw [IsExternallyActive, hE]
  constructor
  · rintro ⟨hg, hgS, h⟩
    have hgS' : g ∉ S := hgS
    refine ⟨hg, hgS', fun f hf hc => ?_⟩
    have hfg : f ≠ g := fun h => hgS' (h ▸ hf)
    have hmem : f ∈ G.fundCycle (G.restrict (S : Set β)) g := by
      rw [mem_fundCycle_iff hT hg (by rw [hE]; exact hgS), hset f,
        isSpanningTree_restrict_iff hV (hS' hg f)]
      refine ⟨hc, ?_⟩
      rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hf),
        Finset.card_insert_of_notMem hgS']
      omega
    exact (h f hmem hfg).le
  · rintro ⟨hg, hgS, h⟩
    refine ⟨hg, hgS, fun f hf hfg => ?_⟩
    rw [mem_fundCycle_iff hT hg (by rw [hE]; exact hgS), hset f,
      isSpanningTree_restrict_iff hV (hS' hg f)] at hf
    obtain ⟨hc, hcd⟩ := hf
    have hfS : f ∈ S := by
      by_contra hfS
      have hfI : f ∉ insert g S := fun h => (Finset.mem_insert.1 h).elim hfg hfS
      rw [Finset.erase_eq_of_notMem hfI, Finset.card_insert_of_notMem hgS] at hcd
      omega
    exact lt_of_le_of_ne (h f hfS hc) (Ne.symm hfg)

/-- The internal activity of a spanning tree of a finite multigraph, given by the set `S` of its
edges, as the number of elements of a finite set defined through the numbers of components. -/
theorem internalActivity_restrict_eq_card [Finite β] (hV : V(G).Finite) (hE : E(G).Finite)
    {S : Finset β} (hS : (S : Set β) ⊆ E(G))
    (hT : (G.restrict (S : Set β)).IsSpanningTree G) :
    G.internalActivity (G.restrict (S : Set β)) hT =
      (S.filter fun g => ∀ f ∈ hE.toFinset,
        (G.restrict ((insert f (S.erase g) : Finset β) : Set β)).numComponentsB = 1 →
          g ≤ f).card := by
  rw [internalActivity, ← Set.ncard_coe_finset]
  congr 1
  ext g
  rw [Set.mem_ofPred_eq, isInternallyActive_restrict_iff hV hS hT, Finset.mem_coe,
    Finset.mem_filter]
  simp only [Set.Finite.mem_toFinset]

/-- The external activity of a spanning tree of a finite multigraph, given by the set `S` of its
edges, as the number of elements of a finite set defined through the numbers of components. -/
theorem externalActivity_restrict_eq_card [Finite β] (hV : V(G).Finite) (hE : E(G).Finite)
    {S : Finset β} (hS : (S : Set β) ⊆ E(G))
    (hT : (G.restrict (S : Set β)).IsSpanningTree G) :
    G.externalActivity (G.restrict (S : Set β)) hT =
      ((hE.toFinset \ S).filter fun g => ∀ f ∈ S,
        (G.restrict (((insert g S).erase f : Finset β) : Set β)).numComponentsB = 1 →
          g ≤ f).card := by
  rw [externalActivity, ← Set.ncard_coe_finset]
  congr 1
  ext g
  rw [Set.mem_ofPred_eq, isExternallyActive_restrict_iff hV hS hT, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_sdiff, Set.Finite.mem_toFinset, and_assoc]

end Activities

/-! ### The spanning tree expansion -/

/-- A connected multigraph with finitely many edges has finitely many vertices. -/
theorem Connected.finite_vertexSet [Finite β] (hG : G.Connected) : V(G).Finite := by
  obtain ⟨⟨x₀, hx₀⟩, h⟩ := hG
  have hinc : ∀ e : β, {x | G.Inc e x}.Finite := by
    intro e
    by_cases he : ∃ u v, G.IsLink e u v
    · obtain ⟨u, v, huv⟩ := he
      refine (Set.toFinite {u, v}).subset ?_
      rintro x ⟨z, hxz⟩
      exact hxz.left_eq_or_eq huv
    · refine Set.finite_empty.subset ?_
      rintro x ⟨z, hxz⟩
      exact he ⟨x, z, hxz⟩
  refine ((Set.finite_iUnion hinc).insert x₀).subset ?_
  intro y hy
  rcases Relation.ReflTransGen.cases_tail (h hx₀ hy).2 with rfl | ⟨b, -, e, hby⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨e, b, hby.symm⟩)

open MvPolynomial in
/-- Tutte's theorem: for a connected multigraph with finitely many edges and any total order on
the edges, the sum of `x ^ i * y ^ j` over the spanning trees, with `i` the internal and `j` the
external activity, is the rank generating form of the Tutte polynomial. -/
theorem tuttePolynomial_eq_tuttePolynomialB [Fintype β] [LinearOrder β] (hG : G.Connected) :
    G.tuttePolynomial hG = G.tuttePolynomialB := by
  have hV : V(G).Finite := hG.finite_vertexSet
  have hE : E(G).Finite := Set.toFinite _
  have hc := connected_iff_numComponentsB_eq_one.1 hG
  rw [tuttePolynomial_eq_sum_activities_of_connected hV hE hc, tuttePolynomial]
  rw [Finset.sum_subtype (p := fun S : Finset β => (S : Set β) ⊆ E(G) ∧
    (G.restrict (S : Set β)).IsSpanningTree G) _ (fun S => by
      rw [Finset.mem_filter, Finset.mem_powerset, Set.Finite.subset_toFinset]
      exact and_congr_right fun hS => (isSpanningTree_restrict_iff hV hS).symm)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [internalActivity_restrict_eq_card hV hE S.2.1 S.2.2,
    externalActivity_restrict_eq_card hV hE S.2.1 S.2.2]

end Graph
