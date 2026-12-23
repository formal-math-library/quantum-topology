import Canon.Graph.Rank
import Canon.Lemmas.Graph.ComponentMaps
import Canon.Lemmas.Graph.RankValues

/-!
# Rank and nullity under deletion and contraction of an edge, and in unions

For an edge `e` of a multigraph `G` with ends `u` and `v`, the rank and the nullity of sets of
edges are compared in `G`, in the graph `G.deleteEdges {e}` without `e`, and in the contraction
`(G.map f).deleteEdges {e}` of `e`, where `f` is any map of the vertices that identifies `u` with
`v` and nothing else. These are the facts behind the deletion and contraction rules of the Tutte
polynomial.

The last section treats a multigraph `K` that is the union of two multigraphs `G` and `H` with
disjoint edge sets whose vertex sets meet in at most one vertex (a disjoint union or a one-point
join): rank and nullity in `K` are the sums of those in `G` and `H`
(`rank_eq_add_of_union`, `nullity_eq_add_of_union`), and such a union always exists
(`exists_union_of_disjoint_edgeSet`).
-/

namespace Graph

variable {α α' β : Type*} {G : Graph α β}

/-- Deleting an edge does not change the subgraph spanned by a set of edges that does not contain
it. -/
theorem deleteEdges_singleton_restrict {e : β} {B : Set β} (he : e ∉ B) :
    (G.deleteEdges {e}).restrict B = G.restrict B := by
  refine Graph.ext rfl fun e' x y => ?_
  simp only [restrict_isLink, deleteEdges_isLink, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, fun h => he (h ▸ h1)⟩

/-- Deleting an edge does not change the rank of a set of edges that does not contain it. -/
theorem rank_deleteEdges_singleton {e : β} {B : Set β} (he : e ∉ B) :
    (G.deleteEdges {e}).rank B = G.rank B := by
  simp only [rank_eq_sub_numComponents]
  rw [deleteEdges_singleton_restrict he]
  rfl

/-- Deleting an edge does not change the nullity of a set of edges that does not contain it. -/
theorem nullity_deleteEdges_singleton {e : β} {B : Set β} (he : e ∉ B) :
    (G.deleteEdges {e}).nullity B = G.nullity B := by
  unfold nullity
  rw [rank_deleteEdges_singleton he]
  have : E(G.deleteEdges {e}) ∩ B = E(G) ∩ B := by
    ext a
    simp only [edgeSet_deleteEdges, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun h => he (h ▸ h2)⟩, h2⟩
  rw [this]

/-- The rank of the whole edge set is the number of vertices minus the number of components. -/
theorem rank_edgeSet (G : Graph α β) : G.rank E(G) = V(G).ncard - G.numComponentsB := by
  simp only [rank_eq_sub_numComponents]
  rw [restrict_self]

/-- The rank of all edges but `e` is the number of vertices minus the number of components of the
graph without `e`. -/
theorem rank_edgeSet_sdiff_singleton (G : Graph α β) (e : β) :
    G.rank (E(G) \ {e}) = V(G).ncard - (G.deleteEdges {e}).numComponentsB := by
  simp only [rank_eq_sub_numComponents]
  rw [restrict_edgeSet_sdiff_eq_deleteEdges]

/-- In a finite multigraph the rank of a set of edges is at most the number of the edges of the
graph in it. -/
theorem rank_le_ncard_edgeSet_inter (hV : V(G).Finite) (hE : E(G).Finite) (A : Set β) :
    G.rank A ≤ (E(G) ∩ A).ncard := by
  have : Finite (G.restrict A).vertexSet := hV.to_subtype
  have : Finite (G.restrict A).edgeSet := (hE.subset Set.inter_subset_left).to_subtype
  have h := (G.restrict A).natCard_vertexSet_le
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
  have h' : V(G).ncard ≤
      Nat.card (G.restrict A).toSimpleGraph.ConnectedComponent + (E(G) ∩ A).ncard := h
  simp only [rank_eq_sub_numComponents, numComponents_eq_natCard]
  omega

/-- In a multigraph with finitely many vertices the rank grows with the set of edges. -/
theorem rank_le_rank_of_subset (hV : V(G).Finite) {A B : Set β} (hAB : A ⊆ B) :
    G.rank A ≤ G.rank B := by
  have : Finite V(G) := hV
  have h := G.natCard_connectedComponent_restrict_le hAB
  simp only [rank_eq_sub_numComponents, numComponents_eq_natCard]
  omega

/-- In a multigraph with finitely many vertices the number of components of the subgraph spanned
by a set of edges is at most the number of vertices. -/
theorem numComponents_restrict_le_ncard (hV : V(G).Finite) (A : Set β) :
    (G.restrict A).numComponentsB ≤ V(G).ncard := by
  have : Finite (G.restrict A).vertexSet := hV.to_subtype
  have h := (G.restrict A).natCard_connectedComponent_le
  rw [numComponents_eq_natCard]
  rwa [Nat.card_coe_set_eq] at h

/-- Adding an edge whose two ends are joined by a path of edges of `A` does not change the
rank. -/
theorem rank_insert_of_reachable {A : Set β} {e : β} {u v : α} (h : G.IsLink e u v)
    (hr : (G.restrict A).toSimpleGraph.Reachable ⟨u, h.left_mem⟩ ⟨v, h.right_mem⟩) :
    G.rank (insert e A) = G.rank A := by
  simp only [rank_eq_sub_numComponents, numComponents_eq_natCard]
  rw [natCard_connectedComponent_restrict_insert_of_reachable h hr]

/-- Adding a loop to a set of edges does not change the rank. -/
theorem rank_insert_of_isLoopAt {A : Set β} {e : β} {u : α} (h : G.IsLoopAt e u) :
    G.rank (insert e A) = G.rank A :=
  rank_insert_of_reachable (u := u) (v := u) h (SimpleGraph.Reachable.refl _)

/-- Adding an edge whose two ends are not joined by a path of edges of `A` raises the rank by
one. -/
theorem rank_insert_of_not_reachable (hV : V(G).Finite) {A : Set β} {e : β} {u v : α}
    (h : G.IsLink e u v)
    (hr : ¬ (G.restrict A).toSimpleGraph.Reachable ⟨u, h.left_mem⟩ ⟨v, h.right_mem⟩) :
    G.rank (insert e A) = G.rank A + 1 := by
  have h1 := natCard_connectedComponent_restrict_insert_of_not_reachable hV h hr
  have h2 := numComponents_restrict_le_ncard hV A
  simp only [numComponents_eq_natCard] at h2
  simp only [rank_eq_sub_numComponents, numComponents_eq_natCard]
  omega

/-! ### Contraction of an edge -/

/-- A map of the vertices that identifies the two distinct ends of an edge and nothing else has
one vertex less in its image. -/
theorem ncard_image_vertexSet_add_one (hV : V(G).Finite) {u v : α} (hu : u ∈ V(G))
    (hv : v ∈ V(G)) (huv : u ≠ v) {f : α → α'}
    (hf : ∀ x ∈ V(G), ∀ y ∈ V(G), f x = f y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    (f '' V(G)).ncard + 1 = V(G).ncard := by
  have hfuv : f u = f v := (hf u hu v hv).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h1 : f '' V(G) = f '' (V(G) \ {v}) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hxv : x = v
      · exact ⟨u, ⟨hu, huv⟩, by rw [hxv, hfuv]⟩
      · exact ⟨x, ⟨hx, hxv⟩, rfl⟩
    · exact Set.image_mono Set.sdiff_subset
  have h2 : Set.InjOn f (V(G) \ {v}) := by
    rintro x ⟨hx, hxv⟩ y ⟨hy, hyv⟩ hxy
    rcases (hf x hx y hy).mp hxy with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h hyv
    · exact absurd h hxv
  rw [h1, h2.ncard_image]
  exact Set.ncard_sdiff_singleton_add_one hv hV

/-- Contracting an edge `e`: the subgraph of the contraction spanned by a set `A` of edges without
`e` has as many connected components as the subgraph of `G` spanned by `A` and `e`. -/
theorem natCard_connectedComponent_contract_restrict {A : Set β} {e : β} {u v : α}
    (h : G.IsLink e u v) (he : e ∉ A) {f : α → α'}
    (hf : ∀ x ∈ V(G), ∀ y ∈ V(G), f x = f y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    Nat.card (((G.map f).deleteEdges {e}).restrict A).toSimpleGraph.ConnectedComponent =
      Nat.card (G.restrict (insert e A)).toSimpleGraph.ConnectedComponent := by
  have hfuv : f u = f v :=
    (hf u h.left_mem v h.right_mem).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hlink : (G.restrict (insert e A)).IsLink e u v := ⟨Set.mem_insert e A, h⟩
  refine natCard_connectedComponent_eq_of_vertex_map (H := G.restrict (insert e A))
    (K := ((G.map f).deleteEdges {e}).restrict A) f rfl ?_ ?_ ?_
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    rcases (hf x hx y hy).mp hxy with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1
      exact SimpleGraph.Reachable.refl _
    · subst h1 h2
      exact hlink.reachable_toSimpleGraph
    · subst h1 h2
      exact hlink.reachable_toSimpleGraph.symm
  · rintro e' x y ⟨he', hl⟩ hx hy
    rcases he' with rfl | he'
    · have hxy : f x = f y := by
        rcases hl.eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hfuv
        · exact hfuv.symm
      have : (⟨f x, hx⟩ : V(((G.map f).deleteEdges {e'}).restrict A)) = ⟨f y, hy⟩ :=
        Subtype.ext hxy
      rw [this]
    · have hne : e' ≠ e := fun h' => he (h' ▸ he')
      exact IsLink.reachable_toSimpleGraph (G := ((G.map f).deleteEdges {e}).restrict A)
        (e := e') ⟨he', by
          simp only [deleteEdges_isLink, Set.mem_singleton_iff]
          exact ⟨hl.map f, hne⟩⟩
  · rintro e' a b ⟨he', hl⟩
    simp only [deleteEdges_isLink, Set.mem_singleton_iff] at hl
    obtain ⟨⟨x, y, hxy, rfl, rfl⟩, -⟩ := hl
    exact ⟨⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩, rfl, rfl,
      IsLink.reachable_toSimpleGraph (G := G.restrict (insert e A)) (e := e')
        ⟨Set.mem_insert_of_mem e he', hxy⟩⟩

/-- Contracting an edge `e` with distinct ends: a set `A` of edges without `e` has in the
contraction one less than the rank of `A` with `e` in `G`. -/
theorem rank_contract_add_one (hV : V(G).Finite) {A : Set β} {e : β} {u v : α}
    (h : G.IsLink e u v) (huv : u ≠ v) (he : e ∉ A) {f : α → α'}
    (hf : ∀ x ∈ V(G), ∀ y ∈ V(G), f x = f y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    ((G.map f).deleteEdges {e}).rank A + 1 = G.rank (insert e A) := by
  have h1 := natCard_connectedComponent_contract_restrict h he hf
  have h2 := ncard_image_vertexSet_add_one hV h.left_mem h.right_mem huv hf
  have : Finite (((G.map f).deleteEdges {e}).restrict A).vertexSet :=
    (hV.image f).to_subtype
  have h3 := (((G.map f).deleteEdges {e}).restrict A).natCard_connectedComponent_le
  rw [Nat.card_coe_set_eq] at h3
  have h3' : Nat.card (((G.map f).deleteEdges {e}).restrict A).toSimpleGraph.ConnectedComponent
      ≤ (f '' V(G)).ncard := h3
  simp only [rank_eq_sub_numComponents, numComponents_eq_natCard]
  show (f '' V(G)).ncard - _ + 1 = _
  omega

/-- Contracting an edge `e` with distinct ends of a finite multigraph: a set `A` of edges without
`e` has in the contraction the nullity of `A` with `e` in `G`. -/
theorem nullity_contract (hV : V(G).Finite) (hE : E(G).Finite) {A : Set β} {e : β} {u v : α}
    (h : G.IsLink e u v) (huv : u ≠ v) (he : e ∉ A) {f : α → α'}
    (hf : ∀ x ∈ V(G), ∀ y ∈ V(G), f x = f y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    ((G.map f).deleteEdges {e}).nullity A = G.nullity (insert e A) := by
  have h1 := rank_contract_add_one hV h huv he hf
  have h2 : E((G.map f).deleteEdges {e}) ∩ A = E(G) ∩ A := by
    ext a
    simp only [edgeSet_deleteEdges, edgeSet_map, Set.mem_inter_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun h' => he (h' ▸ h2)⟩, h2⟩
  have h3 : E(G) ∩ insert e A = insert e (E(G) ∩ A) := by
    rw [Set.inter_insert_of_mem h.edge_mem]
  have h4 : (insert e (E(G) ∩ A)).ncard = (E(G) ∩ A).ncard + 1 :=
    Set.ncard_insert_of_notMem (fun h' => he h'.2) (hE.subset Set.inter_subset_left)
  unfold nullity
  rw [h2, h3, h4]
  omega

/-! ### Unions of two graphs that meet in at most one vertex -/

variable {H K : Graph α β}

/-- Two vertices joined by a path in a multigraph are joined by a path in every multigraph that
contains its links. -/
theorem reachable_toSimpleGraph_of_isLink_imp (h : ∀ e x y, G.IsLink e x y → K.IsLink e x y)
    {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hx' : x ∈ V(K)) (hy' : y ∈ V(K))
    (hr : G.toSimpleGraph.Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    K.toSimpleGraph.Reachable ⟨x, hx'⟩ ⟨y, hy'⟩ := by
  have hR : Equivalence fun a b : α =>
      a = b ∨ ∃ (ha : a ∈ V(K)) (hb : b ∈ V(K)), K.toSimpleGraph.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · rintro a b (rfl | ⟨ha, hb, hab⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hb, ha, hab.symm⟩
    · rintro a b c (rfl | ⟨ha, hb, hab⟩) hbc
      · exact hbc
      · rcases hbc with rfl | ⟨hb', hc, hbc⟩
        · exact Or.inr ⟨ha, hb, hab⟩
        · exact Or.inr ⟨ha, hc, hab.trans hbc⟩
  have h1 := rel_of_reachable_toSimpleGraph (G := G) hR
    (fun e a b he => Or.inr ⟨(h e a b he).left_mem, (h e a b he).right_mem,
      (h e a b he).reachable_toSimpleGraph⟩) hr
  rcases h1 with h1 | ⟨_, _, h1⟩
  · have : (⟨x, hx'⟩ : V(K)) = ⟨y, hy'⟩ := Subtype.ext h1
    rw [this]
  · exact h1

open Classical in
/-- Let `K` be the union of two multigraphs `G` and `H` whose vertex sets meet in at most one
vertex. Two vertices of `G` joined by a path in `K` are joined by a path in `G`. -/
theorem reachable_toSimpleGraph_of_union (hW : (V(G) ∩ V(H)).Subsingleton)
    (hK : ∀ e x y, K.IsLink e x y → G.IsLink e x y ∨ H.IsLink e x y)
    {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hx' : x ∈ V(K)) (hy' : y ∈ V(K))
    (hr : K.toSimpleGraph.Reachable ⟨x, hx'⟩ ⟨y, hy'⟩) :
    G.toSimpleGraph.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  let c₀ : Option G.toSimpleGraph.ConnectedComponent :=
    if h : (V(G) ∩ V(H)).Nonempty then
      some (G.toSimpleGraph.connectedComponentMk ⟨h.some, h.some_mem.1⟩)
    else none
  let l : α → Option G.toSimpleGraph.ConnectedComponent := fun a =>
    if ha : a ∈ V(G) then some (G.toSimpleGraph.connectedComponentMk ⟨a, ha⟩) else c₀
  have hlG : ∀ a (ha : a ∈ V(G)), l a = some (G.toSimpleGraph.connectedComponentMk ⟨a, ha⟩) :=
    fun a ha => dif_pos ha
  have hlH : ∀ a, a ∈ V(H) → l a = c₀ := by
    intro a ha
    by_cases haG : a ∈ V(G)
    · have hne : (V(G) ∩ V(H)).Nonempty := ⟨a, haG, ha⟩
      have hsome : hne.some = a := hW hne.some_mem ⟨haG, ha⟩
      rw [hlG a haG]
      simp only [c₀, dif_pos hne]
      congr 3
      exact hsome.symm
    · exact dif_neg haG
  have hl : ∀ e a b, K.IsLink e a b → l a = l b := by
    intro e a b he
    rcases hK e a b he with h | h
    · rw [hlG a h.left_mem, hlG b h.right_mem]
      exact congrArg some (SimpleGraph.ConnectedComponent.eq.mpr h.reachable_toSimpleGraph)
    · rw [hlH a h.left_mem, hlH b h.right_mem]
  have h1 := rel_of_reachable_toSimpleGraph (G := K) (R := fun a b => l a = l b)
    ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩ hl hr
  rw [hlG x hx, hlG y hy] at h1
  exact SimpleGraph.ConnectedComponent.eq.mp (Option.some.inj h1)

/-- The rank of a set of edges does not change when an element that is no edge of the graph is
added to it. -/
theorem rank_insert_of_notMem_edgeSet {e : β} (he : e ∉ E(G)) (A : Set β) :
    G.rank (insert e A) = G.rank A := by
  have h : E(G) ∩ insert e A = E(G) ∩ A := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨ha, rfl | haA⟩
      · exact absurd ha he
      · exact ⟨ha, haA⟩
    · rintro ⟨ha, haA⟩
      exact ⟨ha, Or.inr haA⟩
  simp only [rank_eq_sub_numComponents]
  rw [← restrict_edgeSet_inter G (insert e A), ← restrict_edgeSet_inter G A, h]

/-- Let `K` be a multigraph whose links are those of two multigraphs `G` and `H` with disjoint
edge sets, whose vertex sets meet in at most one vertex, all three with finitely many vertices.
The rank in `K` of a finite set of edges is the sum of its ranks in `G` and in `H`. -/
theorem rank_eq_add_of_union (hW : (V(G) ∩ V(H)).Subsingleton) (hE : Disjoint E(G) E(H))
    (hK : ∀ e x y, K.IsLink e x y ↔ G.IsLink e x y ∨ H.IsLink e x y)
    (hVG : V(G).Finite) (hVH : V(H).Finite) (hVK : V(K).Finite) {A : Set β} (hA : A.Finite) :
    K.rank A = G.rank A + H.rank A := by
  have hW' : (V(H) ∩ V(G)).Subsingleton := by rwa [Set.inter_comm]
  induction A, hA using Set.Finite.induction_on with
  | empty => rw [rank_empty_eq_zero, rank_empty_eq_zero, rank_empty_eq_zero]
  | @insert e A heA hA ih =>
    have hGK : ∀ a x y, (G.restrict A).IsLink a x y → (K.restrict A).IsLink a x y := by
      intro a x y h
      rw [restrict_isLink] at h ⊢
      exact ⟨h.1, (hK a x y).mpr (Or.inl h.2)⟩
    have hHK : ∀ a x y, (H.restrict A).IsLink a x y → (K.restrict A).IsLink a x y := by
      intro a x y h
      rw [restrict_isLink] at h ⊢
      exact ⟨h.1, (hK a x y).mpr (Or.inr h.2)⟩
    have hKGH : ∀ a x y, (K.restrict A).IsLink a x y →
        (G.restrict A).IsLink a x y ∨ (H.restrict A).IsLink a x y := by
      intro a x y h
      rw [restrict_isLink] at h
      rw [restrict_isLink, restrict_isLink]
      rcases (hK a x y).mp h.2 with h' | h'
      · exact Or.inl ⟨h.1, h'⟩
      · exact Or.inr ⟨h.1, h'⟩
    by_cases heG : e ∈ E(G)
    · obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet heG
      have heH : e ∉ E(H) := fun h => Set.disjoint_left.mp hE heG h
      have hKuv : K.IsLink e u v := (hK e u v).mpr (Or.inl huv)
      rw [rank_insert_of_notMem_edgeSet heH]
      by_cases hr : (G.restrict A).toSimpleGraph.Reachable ⟨u, huv.left_mem⟩ ⟨v, huv.right_mem⟩
      · have hr' : (K.restrict A).toSimpleGraph.Reachable ⟨u, hKuv.left_mem⟩
            ⟨v, hKuv.right_mem⟩ :=
          reachable_toSimpleGraph_of_isLink_imp hGK huv.left_mem huv.right_mem _ _ hr
        rw [rank_insert_of_reachable huv hr, rank_insert_of_reachable hKuv hr', ih]
      · have hr' : ¬ (K.restrict A).toSimpleGraph.Reachable ⟨u, hKuv.left_mem⟩
            ⟨v, hKuv.right_mem⟩ := fun h =>
          hr (reachable_toSimpleGraph_of_union (G := G.restrict A) (H := H.restrict A) hW hKGH
            huv.left_mem huv.right_mem _ _ h)
        rw [rank_insert_of_not_reachable hVG huv hr, rank_insert_of_not_reachable hVK hKuv hr',
          ih]
        omega
    · by_cases heH : e ∈ E(H)
      · obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet heH
        have hKuv : K.IsLink e u v := (hK e u v).mpr (Or.inr huv)
        rw [rank_insert_of_notMem_edgeSet heG]
        by_cases hr : (H.restrict A).toSimpleGraph.Reachable ⟨u, huv.left_mem⟩
            ⟨v, huv.right_mem⟩
        · have hr' : (K.restrict A).toSimpleGraph.Reachable ⟨u, hKuv.left_mem⟩
              ⟨v, hKuv.right_mem⟩ :=
            reachable_toSimpleGraph_of_isLink_imp hHK huv.left_mem huv.right_mem _ _ hr
          rw [rank_insert_of_reachable huv hr, rank_insert_of_reachable hKuv hr', ih]
        · have hr' : ¬ (K.restrict A).toSimpleGraph.Reachable ⟨u, hKuv.left_mem⟩
              ⟨v, hKuv.right_mem⟩ := fun h =>
            hr (reachable_toSimpleGraph_of_union (G := H.restrict A) (H := G.restrict A) hW'
              (fun a x y h' => (hKGH a x y h').symm) huv.left_mem huv.right_mem _ _ h)
          rw [rank_insert_of_not_reachable hVH huv hr, rank_insert_of_not_reachable hVK hKuv hr',
            ih]
          omega
      · have heK : e ∉ E(K) := by
          intro h
          obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet h
          rcases (hK e u v).mp huv with h' | h'
          · exact heG h'.edge_mem
          · exact heH h'.edge_mem
        rw [rank_insert_of_notMem_edgeSet heG, rank_insert_of_notMem_edgeSet heH,
          rank_insert_of_notMem_edgeSet heK, ih]

/-- The rank of a set of edges only depends on the edges of the graph in it. -/
theorem rank_edgeSet_inter (G : Graph α β) (A : Set β) : G.rank (E(G) ∩ A) = G.rank A := by
  simp only [rank_eq_sub_numComponents]
  rw [restrict_edgeSet_inter]

/-- The nullity of a set of edges only depends on the edges of the graph in it. -/
theorem nullity_edgeSet_inter (G : Graph α β) (A : Set β) :
    G.nullity (E(G) ∩ A) = G.nullity A := by
  unfold nullity
  rw [rank_edgeSet_inter, ← Set.inter_assoc, Set.inter_self]

/-- A multigraph whose links are those of two multigraphs has the union of their edge sets as
its edge set. -/
theorem edgeSet_eq_union_of_isLink_iff
    (hK : ∀ e x y, K.IsLink e x y ↔ G.IsLink e x y ∨ H.IsLink e x y) : E(K) = E(G) ∪ E(H) := by
  ext e
  constructor
  · intro h
    obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet h
    rcases (hK e u v).mp huv with h' | h'
    · exact Or.inl h'.edge_mem
    · exact Or.inr h'.edge_mem
  · rintro (h | h)
    · obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet h
      exact ((hK e u v).mpr (Or.inl huv)).edge_mem
    · obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet h
      exact ((hK e u v).mpr (Or.inr huv)).edge_mem

/-- Let `K` be a finite multigraph whose links are those of two multigraphs `G` and `H` with
disjoint edge sets, whose vertex sets meet in at most one vertex. The nullity in `K` of a finite
set of edges is the sum of its nullities in `G` and in `H`. -/
theorem nullity_eq_add_of_union (hW : (V(G) ∩ V(H)).Subsingleton) (hE : Disjoint E(G) E(H))
    (hK : ∀ e x y, K.IsLink e x y ↔ G.IsLink e x y ∨ H.IsLink e x y)
    (hVG : V(G).Finite) (hVH : V(H).Finite) (hVK : V(K).Finite) (hEG : E(G).Finite)
    (hEH : E(H).Finite) {A : Set β} (hA : A.Finite) :
    K.nullity A = G.nullity A + H.nullity A := by
  have h1 := rank_eq_add_of_union hW hE hK hVG hVH hVK hA
  have h2 := rank_le_ncard_edgeSet_inter hVG hEG A
  have h3 := rank_le_ncard_edgeSet_inter hVH hEH A
  have h4 : (E(K) ∩ A).ncard = (E(G) ∩ A).ncard + (E(H) ∩ A).ncard := by
    rw [edgeSet_eq_union_of_isLink_iff hK, Set.union_inter_distrib_right]
    exact Set.ncard_union_eq (hE.mono Set.inter_subset_left Set.inter_subset_left)
      (hEG.subset Set.inter_subset_left) (hEH.subset Set.inter_subset_left)
  unfold nullity
  omega

/-- Two multigraphs with disjoint edge sets have a union: a multigraph whose vertices are those
of the two and whose links are those of the two. -/
theorem exists_union_of_disjoint_edgeSet (G H : Graph α β) (hE : Disjoint E(G) E(H)) :
    ∃ K : Graph α β, V(K) = V(G) ∪ V(H) ∧
      ∀ e x y, K.IsLink e x y ↔ G.IsLink e x y ∨ H.IsLink e x y := by
  refine ⟨{ vertexSet := V(G) ∪ V(H)
            IsLink := fun e x y => G.IsLink e x y ∨ H.IsLink e x y
            isLink_symm := ?_
            eq_or_eq_of_isLink_of_isLink := ?_
            left_mem_of_isLink := ?_ }, rfl, fun _ _ _ => Iff.rfl⟩
  · intro e _
    refine ⟨fun x y h => ?_⟩
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · intro e x y v w h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact h.left_eq_or_eq h'
    · exact absurd h'.edge_mem (Set.disjoint_left.mp hE h.edge_mem)
    · exact absurd h.edge_mem (Set.disjoint_left.mp hE h'.edge_mem)
    · exact h.left_eq_or_eq h'
  · intro e x y h
    rcases h with h | h
    · exact Or.inl h.left_mem
    · exact Or.inr h.left_mem

end Graph
