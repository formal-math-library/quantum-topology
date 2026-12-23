import Canon.Lemmas.Links3.Surface.MaximalForest

/-!
# Forests given by parents

In a forest every vertex but one in each component, the root, has an edge to its parent, and these
are all edges. In a finite multigraph the maximal forests are those given by parents in which all
roots lie in different components of the graph.

## Main results

* `Published3.ParentForest.IsParent`: the conditions on the edges to the parents.
* `Published3.ParentForest.maximal_restrict`, `Published3.ParentForest.exists_isParent`.
-/

open scoped Graph

namespace Published3.ParentForest

variable {α β : Type*} {G H : Graph α β} {p : α → Option β} {r : α → ℕ}

/-- Edges to parents in the multigraph `G`: the edge `p v` leads from `v` to a vertex of smaller
rank, and every component of `G` has at most one vertex without a parent. -/
structure IsParent (G : Graph α β) (p : α → Option β) (r : α → ℕ) : Prop where
  /-- The parent has a smaller rank. -/
  exists_isLink : ∀ v e, p v = some e → ∃ w, G.IsLink e v w ∧ r w < r v
  /-- There is one root in each component. -/
  eq_of_reachable : ∀ u v, G.Reachable u v → p u = none → p v = none → u = v

/-- Vertices that reach each other in a subgraph do so in the graph. -/
theorem reachable_mono (h : H ≤ G) {x y : α} (hxy : H.Reachable x y) : G.Reachable x y :=
  ⟨h.vertexSet_mono hxy.1,
    Relation.ReflTransGen.mono (fun _ _ ⟨e, he⟩ => ⟨e, h.isLink_mono he⟩) x y hxy.2⟩

/-- Every vertex reaches a root along the edges to the parents. -/
theorem exists_root (h : IsParent G p r)
    (hH : ∀ v e w, p v = some e → G.IsLink e v w → H.IsLink e v w) (v : α) (hv : v ∈ V(H)) :
    ∃ u, p u = none ∧ H.Reachable v u := by
  induction hn : r v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    cases hp : p v with
    | none => exact ⟨v, hp, .refl hv⟩
    | some e =>
      obtain ⟨w, hw, hr⟩ := h.exists_isLink v e hp
      have hl := hH v e w hp hw
      obtain ⟨u, hu, hwu⟩ := ih _ (hn ▸ hr) w hl.right_mem rfl
      exact ⟨u, hu, hl.reachable.trans hwu⟩

/-- Vertices that reach each other do so along the edges to the parents. -/
theorem reachable_of_reachable (h : IsParent G p r) (hHG : H ≤s G)
    (hH : ∀ v e w, p v = some e → G.IsLink e v w → H.IsLink e v w) {x y : α}
    (hxy : G.Reachable x y) : H.Reachable x y := by
  obtain ⟨u, hu, hxu⟩ := exists_root h hH x (hHG.vertexSet_eq ▸ hxy.1)
  obtain ⟨v, hv, hyv⟩ := exists_root h hH y (hHG.vertexSet_eq ▸ hxy.right_mem)
  obtain rfl := h.eq_of_reachable u v ((reachable_mono hHG.le hxu).symm.trans
    (hxy.trans (reachable_mono hHG.le hyv))) hu hv
  exact hxu.trans hyv.symm

/-- **Forests given by parents.**  The edges to the parents form a maximal forest. -/
theorem maximal_restrict (h : IsParent G p r) :
    Maximal (fun F => F ≤s G ∧ F.IsAcyclic) (G.restrict {e | ∃ v, p v = some e}) := by
  have hF := G.restrict_isSpanningSubgraph {e | ∃ v, p v = some e}
  refine ⟨⟨hF, ?_⟩, fun F' ⟨hF', hac⟩ hle => ⟨hF'.vertexSet_eq.le, fun e x y hxy => ?_⟩⟩
  · rintro e ⟨-, v, hv⟩
    obtain ⟨w, hw, hr⟩ := h.exists_isLink v e hv
    refine ⟨v, w, ⟨⟨v, hv⟩, hw⟩, fun hvw => ?_⟩
    -- `step a b` says that `b` is the parent of `a`
    let step (a b : α) : Prop := r b < r a ∧ ∃ e', p a = some e' ∧ G.IsLink e' a b
    have hle {a b : α} (hab : Relation.ReflTransGen step a b) : r b ≤ r a := by
      induction hab with
      | refl => exact le_rfl
      | tail _ hbc ih => exact hbc.1.le.trans ih
    -- the edges other than `e` do not leave the descendants of `v`
    have key {a : α} (ha : Relation.ReflTransGen
        ((G.restrict {e | ∃ v, p v = some e}).deleteEdges {e}).Adj v a) :
        Relation.ReflTransGen step a v := by
      induction ha with
      | refl => exact .refl
      | @tail a b _ hab ih =>
        obtain ⟨e', ⟨⟨u, hu⟩, hab⟩, he⟩ := hab
        obtain ⟨u', hu', hru⟩ := h.exists_isLink u e' hu
        rcases hab.eq_and_eq_or_eq_and_eq hu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases Relation.ReflTransGen.cases_head ih with rfl | ⟨c, ⟨-, e₁, he₁, hc⟩, hcv⟩
          · exact absurd (Option.some_injective _ (hu.symm.trans hv)) he
          · obtain rfl := Option.some_injective _ (hu.symm.trans he₁)
            exact hab.right_unique hc ▸ hcv
        · exact ih.head ⟨hru, e', hu, hab.symm⟩
    exact hr.not_ge (hle (key hvw.2))
  · refine ⟨by_contra fun he => ?_, hF'.le.isLink_mono hxy⟩
    obtain ⟨u, v, huv, hn⟩ := hac hxy.edge_mem
    have hle' : G.restrict {e | ∃ v, p v = some e} ≤ F'.deleteEdges {e} :=
      ⟨hle.vertexSet_mono, fun e' a b hab => by
        rw [Graph.deleteEdges_isLink]
        exact ⟨hle.isLink_mono hab, fun h => he (h ▸ hab.1)⟩⟩
    exact hn (reachable_mono hle' (reachable_of_reachable h hF
      (fun v e w hv hw => ⟨⟨v, hv⟩, hw⟩) (hF'.le.isLink_mono huv).reachable))

/-- In a finite multigraph the vertices that reach each other do so in every maximal forest. -/
theorem reachable_of_maximal (hV : V(G).Finite) (hE : E(G).Finite) {F : Graph α β}
    (hF : Maximal (fun F => F ≤s G ∧ F.IsAcyclic) F) {x y : α} (h : G.Reachable x y) :
    F.Reachable x y := by
  obtain ⟨hs, -, hr⟩ := (Graph.maximal_isAcyclic_iff hV hE).1 hF
  refine ⟨hs.vertexSet_eq ▸ h.1, ?_⟩
  have key {a b : α} (hab : G.Adj a b) : F.Reachable a b := by
    obtain ⟨e, he⟩ := hab
    by_contra hn
    rw [hs.eq_restrict_edgeSet, Graph.reachable_iff_toSimpleGraph_reachable
      (G := G.restrict E(F)) he.left_mem he.right_mem] at hn
    have h1 := Graph.rank_insert_of_not_reachable hV he hn
    have h2 := Graph.rank_le_rank_of_subset hV
      (Set.insert_subset he.edge_mem hs.le.edgeSet_mono)
    omega
  obtain ⟨-, h⟩ := h
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.trans (key hbc).2

/-- **Maximal forests are given by parents.** -/
theorem exists_isParent (hV : V(G).Finite) (hE : E(G).Finite) (hV' : V(G) = Set.univ)
    {F : Graph α β} (hF : Maximal (fun F => F ≤s G ∧ F.IsAcyclic) F) :
    ∃ p r, IsParent G p r ∧ E(F) = {e | ∃ v, p v = some e} := by
  classical
  have hs := hF.prop.1
  have hVF (v : α) : v ∈ V(F) := hs.vertexSet_eq ▸ hV' ▸ Set.mem_univ v
  -- the roots, one in each component
  let c : Setoid α := ⟨F.Reachable, fun v => .refl (hVF v), .symm, .trans⟩
  let root (v : α) : α := (Quotient.mk c v).out
  have hroot (v : α) : F.Reachable (root v) v := Quotient.mk_out (s := c) v
  have hroot' {u v : α} (h : F.Reachable u v) : root u = root v :=
    congrArg Quotient.out (Quotient.sound (s := c) h)
  -- the distance to the root
  let D (n : ℕ) : α → Prop := n.rec (fun v => v = root v) fun _ D v => ∃ u, F.Adj v u ∧ D u
  have hD {u v : α} (hu : u = root u) (h : F.Reachable u v) : ∃ n, D n v := by
    obtain ⟨-, h⟩ := h
    induction h with
    | refl => exact ⟨0, hu⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, hbc.symm, hn⟩
  let r (v : α) : ℕ := sInf {n | D n v}
  have hr (v : α) (h : v ≠ root v) : ∃ e w, F.IsLink e v w ∧ r w < r v := by
    have hv : D (r v) v := Nat.sInf_mem (hD (hroot' (hroot v)).symm (hroot v))
    cases hn : r v with
    | zero =>
      rw [hn] at hv
      exact absurd hv h
    | succ n =>
      rw [hn] at hv
      obtain ⟨w, ⟨e, he⟩, hw⟩ := hv
      exact ⟨e, w, he, (Nat.sInf_le hw).trans_lt n.lt_succ_self⟩
  choose e w he hw using hr
  let p (v : α) : Option β := if h : v = root v then none else some (e v h)
  have hp {v : α} {e' : β} (h : p v = some e') : ∃ w, F.IsLink e' v w ∧ r w < r v := by
    by_cases hv : v = root v
    · exact absurd ((dif_pos hv).symm.trans h) (by simp)
    · obtain rfl := Option.some_injective _ ((dif_neg hv).symm.trans h)
      exact ⟨_, he v hv, hw v hv⟩
  have hp' {v : α} (h : p v = none) : v = root v :=
    by_contra fun hv => absurd ((dif_neg hv).symm.trans h) (by simp)
  have hpar : IsParent G p r := ⟨fun v e h => (hp h).imp fun w hw => ⟨hs.le.isLink_mono hw.1, hw.2⟩,
    fun u v h hu hv => (hp' hu).trans ((hroot' (reachable_of_maximal hV hE hF h)).trans
      (hp' hv).symm)⟩
  refine ⟨p, r, hpar, Set.Subset.antisymm (fun e he => ?_) ?_⟩
  · by_contra hn
    obtain ⟨x, y, hxy, hb⟩ := hF.prop.2 he
    refine hb (reachable_of_reachable hpar ⟨Graph.deleteEdges_le.trans hs.le, hs.vertexSet_eq⟩
      (fun v e' w hv hw => ?_) (hs.le.isLink_mono hxy).reachable)
    obtain ⟨w', hw', -⟩ := hp hv
    rw [Graph.deleteEdges_isLink]
    exact ⟨(hs.le.isLink_mono hw').right_unique hw ▸ hw', fun h => hn ⟨v, h ▸ hv⟩⟩
  · rintro e ⟨v, hv⟩
    obtain ⟨w, hw, -⟩ := hp hv
    exact hw.edge_mem

end Published3.ParentForest
