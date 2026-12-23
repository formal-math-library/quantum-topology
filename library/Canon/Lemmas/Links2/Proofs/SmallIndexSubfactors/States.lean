import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.DepthMatching
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityTest

/-!
# Pairs of principal graphs written as states

The enumeration of pairs of principal graphs writes a pair as a state: for every depth from one on,
it lists the edges to the depth below, vertex by vertex, and the duals. A state determines the pair
up to isomorphism.

## Main results

* `Published2.Links.SmallIndexSubfactors.HasState`: the pairs that a state stands for.
* `Published2.Links.SmallIndexSubfactors.hasState_iff_isIsomorphic`: they are the pairs isomorphic
  to any one of them.
-/

namespace Published2.Links.SmallIndexSubfactors

open Published2.PointedGraph _root_.Subfactor.Gap
open _root_.SmallIndexSubfactors.Enumeration

variable {V W V₂ W₂ : Type}

/-- The two weighted graphs of the matching `D` have the depths and the edges of the two graphs of
the pair `P`, and `D` gives its duality. -/
structure IsReading {G : WGraph V} {G' : WGraph W} (P : PrincipalGraphPair V W)
    (D : DepthMatching G G') : Prop where
  /-- The depths of the first graph. -/
  depth_left : ∀ v, depth P.principal v = G.depth v
  /-- The depths of the second graph. -/
  depth_right : ∀ w, depth P.dualPrincipal w = G'.depth w
  /-- The edges of the first graph. -/
  adj_left : P.principal.adj = G.adj
  /-- The edges of the second graph. -/
  adj_right : P.dualPrincipal.adj = G'.adj
  /-- The duality. -/
  dual : IsDualityOf D P.dual

/-- The pair `P` is written as the state `s`, in some order of the vertices of each depth. -/
def HasState (P : PrincipalGraphPair V W) (s : List LevelUnits) : Prop :=
  ∃ (G : WGraph V) (G' : WGraph W) (D : DepthMatching G G') (lv : ℕ → List V) (lv' : ℕ → List W),
    IsReading P D ∧ IsTruncationFrom D 0 lv lv' s ∧ (∀ v, G.depth v ≤ s.length) ∧
      ∀ w, G'.depth w ≤ s.length

/-- Two pairs of principal graphs are isomorphic: bijections of the vertices of both graphs keep the
base vertices, the edges and the duals. -/
def IsIsomorphic (P : PrincipalGraphPair V W) (Q : PrincipalGraphPair V₂ W₂) : Prop :=
  ∃ (e : V ≃ V₂) (e' : W ≃ W₂), e P.principal.base = Q.principal.base ∧
    e' P.dualPrincipal.base = Q.dualPrincipal.base ∧
    (∀ v w, Q.principal.adj (e v) (e w) = P.principal.adj v w) ∧
    (∀ v w, Q.dualPrincipal.adj (e' v) (e' w) = P.dualPrincipal.adj v w) ∧
    ∀ x, Q.dual (Sum.map e e' x) = Sum.map e e' (P.dual x)

/-- Two graphs whose depths are enumerated by lists of equal lengths have a bijection of their
vertices that keeps the enumerations. -/
theorem exists_equiv_map {n : ℕ} {G : WGraph V} {H : WGraph V₂} {lv : ℕ → List V} {kv : ℕ → List V₂}
    (hl : ∀ i ≤ n, IsLevelList G i (lv i)) (hk : ∀ i ≤ n, IsLevelList H i (kv i))
    (hG : ∀ v, G.depth v ≤ n) (hH : ∀ v, H.depth v ≤ n)
    (hlen : ∀ i ≤ n, (lv i).length = (kv i).length) :
    ∃ e : V ≃ V₂, ∀ i ≤ n, (lv i).map e = kv i := by
  have key : ∀ {V V₂ : Type} {G : WGraph V} {lv : ℕ → List V} {kv : ℕ → List V₂},
      (∀ i ≤ n, IsLevelList G i (lv i)) → (∀ v, G.depth v ≤ n) →
      (∀ i ≤ n, (lv i).length = (kv i).length) → ∃ f : V → V₂, ∀ i ≤ n, (lv i).map f = kv i := by
    intro V V₂ G lv kv hl hG hlen
    have h : ∀ v, ∃ w, ∀ i ≤ n, ∀ m, (lv i)[m]? = some v → (kv i)[m]? = some w := fun v => by
      obtain ⟨m, hm, hv⟩ := List.mem_iff_getElem.1 (((hl _ (hG v)).2 v).2 rfl)
      refine ⟨(kv (G.depth v))[m]'(hlen _ (hG v) ▸ hm), fun i hi m' h => ?_⟩
      obtain ⟨hm', hv'⟩ := List.getElem?_eq_some_iff.1 h
      obtain rfl := ((hl i hi).2 v).1 (hv' ▸ List.getElem_mem hm')
      obtain rfl := ((hl _ hi).1.getElem_inj_iff (hi := hm) (hj := hm')).1 (hv.trans hv'.symm)
      exact List.getElem?_eq_getElem _
    choose f hf using h
    refine ⟨f, fun i hi => List.ext_getElem (by rw [List.length_map, hlen i hi]) fun m hm hm' => ?_⟩
    rw [List.length_map] at hm
    have := hf _ i hi m (List.getElem?_eq_getElem hm)
    rw [List.getElem?_eq_getElem hm'] at this
    rw [List.getElem_map, Option.some_inj.1 this]
  obtain ⟨f, hf⟩ := key hl hG hlen
  obtain ⟨g, hg⟩ := key hk hH fun i hi => (hlen i hi).symm
  refine ⟨⟨f, g, fun v => ?_, fun w => ?_⟩, hf⟩
  · have hv := hG v
    have : (lv (G.depth v)).map (g ∘ f) = (lv (G.depth v)).map id := by
      rw [← List.map_map, hf _ hv, hg _ hv, List.map_id]
    exact List.map_inj_left.1 this v (((hl _ hv).2 v).2 rfl)
  · have hw := hH w
    have : (kv (H.depth w)).map (f ∘ g) = (kv (H.depth w)).map id := by
      rw [← List.map_map, hg _ hw, hf _ hw, List.map_id]
    exact List.map_inj_left.1 this w (((hk _ hw).2 w).2 rfl)

/-- Edges of a pair of principal graphs join vertices of neighbouring depths. -/
theorem depth_eq_of_adj {G : PointedGraph V} {l : V → ℕ} (hl : ∀ v, depth G v = l v)
    (hne : ∀ v w, G.adj v w ≠ 0 → depth G v ≠ depth G w) {v w : V} (h : G.adj v w ≠ 0) :
    l w = l v + 1 ∨ l v = l w + 1 := by
  have h1 := depth_le_depth_add_one h
  have h2 := depth_le_depth_add_one (v := w) (w := v) (by rwa [G.adj_comm])
  have h3 := hne v w h
  rw [hl, hl] at h1 h2 h3
  norm_cast at h1 h2 h3
  omega

/-- A bijection that keeps the enumerations of the depths and the rows of edges keeps the edges and
the base vertex. -/
theorem adj_eq_of_rows {n : ℕ} {G : PointedGraph V} {H : PointedGraph V₂} {G' : WGraph V}
    {H' : WGraph V₂} {lv : ℕ → List V} {kv : ℕ → List V₂} {e : V ≃ V₂}
    (hG : ∀ v, depth G v = G'.depth v) (hH : ∀ v, depth H v = H'.depth v)
    (hGne : ∀ v w, G.adj v w ≠ 0 → depth G v ≠ depth G w)
    (hHne : ∀ v w, H.adj v w ≠ 0 → depth H v ≠ depth H w)
    (hGa : G.adj = G'.adj) (hHa : H.adj = H'.adj)
    (hl : ∀ i ≤ n, IsLevelList G' i (lv i)) (hk : ∀ i ≤ n, IsLevelList H' i (kv i))
    (hGn : ∀ v, G'.depth v ≤ n) (he : ∀ i ≤ n, (lv i).map e = kv i) (h0 : (lv 0).length = 1)
    (hrow : ∀ i < n, (lv (i + 1)).map (levelRow G' (lv i)) =
      (kv (i + 1)).map (levelRow H' (kv i))) :
    e G.base = H.base ∧ (∀ v w, H.adj (e v) (e w) = G.adj v w) ∧
      ∀ v, H'.depth (e v) = G'.depth v := by
  have hd : ∀ v, H'.depth (e v) = G'.depth v := fun v =>
    ((hk _ (hGn v)).2 _).1 (he _ (hGn v) ▸ List.mem_map_of_mem (((hl _ (hGn v)).2 v).2 rfl))
  have key : ∀ v w, G'.depth w = G'.depth v + 1 → H.adj (e v) (e w) = G.adj v w := by
    intro v w h
    have hi : G'.depth v + 1 ≤ n := h ▸ hGn w
    have hr := hrow _ hi
    rw [← he _ hi, ← he _ (Nat.le_of_succ_le hi), List.map_map] at hr
    have hw := List.map_inj_left.1 hr w (((hl _ hi).2 w).2 h)
    rw [Function.comp_apply, levelRow, levelRow, List.map_map] at hw
    rw [hGa, hHa]
    exact (List.map_inj_left.1 hw v (((hl _ (Nat.le_of_succ_le hi)).2 v).2 rfl)).symm
  refine ⟨?_, fun v w => ?_, hd⟩
  · obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h0
    have hb : G'.depth G.base = 0 := by exact_mod_cast (hG _).symm.trans (depth_base G)
    have hb' : H'.depth H.base = 0 := by exact_mod_cast (hH _).symm.trans (depth_base H)
    have h1 := ((hl 0 n.zero_le).2 _).2 hb
    have h2 := ((hk 0 n.zero_le).2 _).2 hb'
    rw [← he 0 n.zero_le, ha, List.map_singleton, List.mem_singleton] at h2
    rw [ha, List.mem_singleton] at h1
    rw [h1, h2]
  · by_cases h : G.adj v w = 0 ∧ H.adj (e v) (e w) = 0
    · rw [h.1, h.2]
    · have : G'.depth w = G'.depth v + 1 ∨ G'.depth v = G'.depth w + 1 := by
        rcases not_and_or.1 h with h | h
        · exact depth_eq_of_adj hG hGne h
        · simpa only [hd] using depth_eq_of_adj hH hHne h
      rcases this with h | h
      · exact key v w h
      · rw [H.adj_comm, G.adj_comm]
        exact key w v h

/-- A vertex of odd depth is matched with only one vertex. -/
theorem matched_unique {G : WGraph V} {G' : WGraph W} {D : DepthMatching G G'} {v : V} {w w' : W}
    (h : D.Matched v w) (h' : D.Matched v w') : w = w' := by
  obtain ⟨_, _, ⟨_, rfl⟩, rfl, rfl⟩ := h
  obtain ⟨_, _, ⟨_, rfl⟩, h, rfl⟩ := h'
  cases h
  rfl

/-- **States determine pairs of principal graphs.**  Two pairs that are written as the same state
are isomorphic. -/
theorem HasState.isIsomorphic {P : PrincipalGraphPair V W} {Q : PrincipalGraphPair V₂ W₂}
    {s : List LevelUnits} (hP : HasState P s) (hQ : HasState Q s) : IsIsomorphic P Q := by
  obtain ⟨G, G', D, lv, lv', hr, ht, hn, hn'⟩ := hP
  obtain ⟨H, H', E, kv, kv', hr₂, ht₂, hm, hm'⟩ := hQ
  have hl : ∀ i ≤ s.length, IsLevelList G i (lv i) := fun i hi => by
    simpa using ht.isLevelList_left i hi
  have hl' : ∀ i ≤ s.length, IsLevelList G' i (lv' i) := fun i hi => by
    simpa using ht.isLevelList_right i hi
  have hk : ∀ i ≤ s.length, IsLevelList H i (kv i) := fun i hi => by
    simpa using ht₂.isLevelList_left i hi
  have hk' : ∀ i ≤ s.length, IsLevelList H' i (kv' i) := fun i hi => by
    simpa using ht₂.isLevelList_right i hi
  have hrow := fun i hi => (ht.rows_levelAt (j := i) hi).1.symm.trans (ht₂.rows_levelAt hi).1
  have hrow' := fun i hi => (ht.rows_levelAt (j := i) hi).2.symm.trans (ht₂.rows_levelAt hi).2
  obtain ⟨e, he⟩ := exists_equiv_map hl hk hn hm fun i hi => by
    simpa using congrArg List.length (hrow i hi)
  obtain ⟨e', he'⟩ := exists_equiv_map hl' hk' hn' hm' fun i hi => by
    simpa using congrArg List.length (hrow' i hi)
  obtain ⟨hb, ha, hd⟩ := adj_eq_of_rows hr.depth_left hr₂.depth_left P.depth_ne_principal
    Q.depth_ne_principal hr.adj_left hr₂.adj_left hl hk hn he ht.length_left fun i hi => hrow _ hi
  obtain ⟨hb', ha', hd'⟩ := adj_eq_of_rows hr.depth_right hr₂.depth_right P.depth_ne_dualPrincipal
    Q.depth_ne_dualPrincipal hr.adj_right hr₂.adj_right hl' hk' hn' he' ht.length_right
    fun i hi => hrow' _ hi
  have hodd : ∀ v w, D.Matched v w → E.Matched (e v) (e' w) := by
    intro v w h
    obtain ⟨R, hR, hR', hRm⟩ := ht.exists_matched (hn v) h.depth.2
    obtain ⟨S, hS, hS', hSm⟩ := ht₂.exists_matched (hn v) h.depth.2
    have hRS : S = R.map (Prod.map e e') := by
      rw [← he _ (hn v), hR, List.map_map] at hS
      rw [← he' _ (hn v), hR', List.map_map] at hS'
      rw [← List.zip_unzip S, List.unzip_eq_map, ← hS, ← hS', List.zip_map']
      rfl
    obtain ⟨⟨_, w'⟩, hw, rfl⟩ := List.mem_map.1 (hR ▸ ((hl _ (hn v)).2 v).2 rfl)
    rw [matched_unique h (hRm _ hw)]
    exact hSm _ (hRS ▸ List.mem_map_of_mem hw)
  have hleft : ∀ v, Q.dual (.inl (e v)) = Sum.map e e' (P.dual (.inl v)) := fun v => by
    rcases Nat.even_or_odd (G.depth v) with hv | hv
    · have h3 := (ht.twinList_levelAt (hn v) hv).1 e
      have h4 := (ht₂.twinList_levelAt (hn v) hv).1 id
      rw [he _ (hn v)] at h3
      rw [List.map_id, h3, ← he _ (hn v), List.map_map] at h4
      rw [hr.dual.left _ hv ⟨v, rfl⟩, hr₂.dual.left _ (hd v ▸ hv) ⟨e v, rfl⟩]
      exact congrArg Sum.inl (List.map_inj_left.1 h4 v (((hl _ (hn v)).2 v).2 rfl)).symm
    · have hv' : Odd (H.depth (e v)) := hd v ▸ hv
      rw [hr.dual.left_odd _ hv ⟨v, rfl⟩, hr₂.dual.left_odd _ hv' ⟨e v, rfl⟩]
      exact congrArg Sum.inr (matched_unique ⟨_, hv', ⟨e v, rfl⟩, rfl, rfl⟩
        (hodd _ _ ⟨_, hv, ⟨v, rfl⟩, rfl, rfl⟩))
  refine ⟨e, e', hb, hb', ha, ha', ?_⟩
  rintro (v | w)
  · exact hleft v
  · rcases Nat.even_or_odd (G'.depth w) with hw | hw
    · have h3 := (ht.twinList_levelAt (hn' w) hw).2 e'
      have h4 := (ht₂.twinList_levelAt (hn' w) hw).2 id
      rw [he' _ (hn' w)] at h3
      rw [List.map_id, h3, ← he' _ (hn' w), List.map_map] at h4
      rw [hr.dual.right _ hw ⟨w, rfl⟩, Sum.map_inr, hr₂.dual.right _ (hd' w ▸ hw) ⟨e' w, rfl⟩]
      exact congrArg Sum.inr (List.map_inj_left.1 h4 w (((hl' _ (hn' w)).2 w).2 rfl)).symm
    · have h := hleft ((D.across _ hw).symm ⟨w, rfl⟩).1
      rw [← hr.dual.right_odd _ hw ⟨w, rfl⟩, P.dual_dual] at h
      rw [hr.dual.right_odd _ hw ⟨w, rfl⟩, Sum.map_inr, ← Sum.map_inr, ← h, Q.dual_dual]
      rfl

/-- The weighted graph `G` with its vertices renamed by `e`. -/
def rename (G : WGraph V) (e : V ≃ V₂) : WGraph V₂ where
  depth v := G.depth (e.symm v)
  adj v w := G.adj (e.symm v) (e.symm w)
  wt v := G.wt (e.symm v)
  base := e G.base

/-- The vertices of one depth, renamed. -/
def renameDepth (G : WGraph V) (e : V ≃ V₂) (n : ℕ) :
    {v // G.depth v = n} ≃ {v // (rename G e).depth v = n} :=
  e.subtypeEquiv fun v => by simp [rename]

/-- The matching `D` with the vertices renamed. -/
def renameMatching {G : WGraph V} {G' : WGraph W} (D : DepthMatching G G') (e : V ≃ V₂)
    (e' : W ≃ W₂) : DepthMatching (rename G e) (rename G' e') where
  left n v := renameDepth G e n (D.left n ((renameDepth G e n).symm v))
  left_left n v := by simp [D.left_left]
  right n v := renameDepth G' e' n (D.right n ((renameDepth G' e' n).symm v))
  right_right n v := by simp [D.right_right]
  across n hn := (renameDepth G e n).symm.trans ((D.across n hn).trans (renameDepth G' e' n))

/-- The rows of edges do not change. -/
theorem levelRow_rename (G : WGraph V) (e : V ≃ V₂) (l : List V) (v : V) :
    levelRow (rename G e) (l.map e) (e v) = levelRow G l v := by
  simp [levelRow, rename, Function.comp_def]

/-- The orbit of a renamed point of an involution. -/
theorem orbitList_rename {α β : Type} [DecidableEq α] [DecidableEq β] (f : α ≃ β) (τ : α → α)
    (v : α) :
    orbitList (fun w => f (τ (f.symm w))) (f v) = (orbitList τ v).map f := by
  by_cases h : τ v = v <;> simp [orbitList, h]

/-- The unit of a renamed point of an involution. -/
theorem orbitUnit_rename {α β γ : Type} [DecidableEq α] [DecidableEq β] (f : α ≃ β) (τ : α → α)
    (k : α → γ) (k' : β → γ) (hk : ∀ v, k' (f v) = k v) (v : α) :
    orbitUnit (fun w => f (τ (f.symm w))) k' (f v) = orbitUnit τ k v := by
  by_cases h : τ v = v <;> simp [orbitUnit, h, hk]

open Classical in
/-- The description of a depth does not change. -/
theorem describesLevel_rename {G : WGraph V} {G' : WGraph W} {D : DepthMatching G G'} (e : V ≃ V₂)
    (e' : W ≃ W₂) {n : ℕ} {prev next : List V} {prev' next' : List W} {u : LevelUnits}
    (h : DescribesLevel D n prev prev' next next' u) :
    DescribesLevel (renameMatching D e e') n (prev.map e) (prev'.map e') (next.map e)
      (next'.map e') u := by
  cases u with
  | odd u =>
    obtain ⟨ho, ws, rfl, rfl, rfl⟩ := h
    refine ⟨ho, ws.map (renameDepth G e _), ?_, ?_, ?_⟩
    · simp only [List.map_map]
      rfl
    · simp only [List.map_map]
      refine List.map_congr_left fun v _ => ?_
      simp only [renameMatching, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    · simp only [List.map_map]
      refine List.map_congr_left fun v _ => ?_
      simp only [renameMatching, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact congrArg₂ Prod.mk (levelRow_rename G e prev v.1).symm
        (levelRow_rename G' e' prev' _).symm
  | even l l' =>
    obtain ⟨he, os, os', rfl, rfl, rfl, rfl⟩ := h
    refine ⟨he, os.map (renameDepth G e _), os'.map (renameDepth G' e' _), ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_map, List.map_flatMap, List.map_flatMap, List.map_flatMap]
      refine List.flatMap_congr fun v _ => ?_
      rw [show orbitList ((renameMatching D e e').left (n + 1)) (renameDepth G e _ v) = _ from
        orbitList_rename (renameDepth G e _) (D.left (n + 1)) v, List.map_map, List.map_map]
      rfl
    · rw [List.flatMap_map, List.map_flatMap, List.map_flatMap, List.map_flatMap]
      refine List.flatMap_congr fun v _ => ?_
      rw [show orbitList ((renameMatching D e e').right (n + 1)) (renameDepth G' e' _ v) = _ from
        orbitList_rename (renameDepth G' e' _) (D.right (n + 1)) v, List.map_map, List.map_map]
      rfl
    · rw [List.map_map]
      exact List.map_congr_left fun v _ => (orbitUnit_rename (renameDepth G e _)
        (D.left (n + 1)) _ _ (fun v => levelRow_rename G e prev v.1) v).symm
    · rw [List.map_map]
      exact List.map_congr_left fun v _ => (orbitUnit_rename (renameDepth G' e' _)
        (D.right (n + 1)) _ _ (fun v => levelRow_rename G' e' prev' v.1) v).symm

/-- A bijection that keeps the edges and the base vertex does not enlarge depths. -/
theorem depth_map_le {G : PointedGraph V} {H : PointedGraph V₂} (e : V ≃ V₂)
    (hb : e G.base = H.base) (ha : ∀ v w, H.adj (e v) (e w) = G.adj v w) (v : V) :
    depth H (e v) ≤ depth G v := by
  let f : (SimpleGraph.fromRel fun v w => G.adj v w ≠ 0) →g
      SimpleGraph.fromRel fun v w => H.adj v w ≠ 0 :=
    ⟨e, fun {a b} h => ⟨e.injective.ne h.1, by simpa only [ha] using h.2⟩⟩
  refine le_iInf fun p => ?_
  rw [depth, ← hb]
  exact (SimpleGraph.edist_le (p.map f)).trans_eq (by rw [SimpleGraph.Walk.length_map])

/-- A bijection that keeps the edges and the base vertex keeps depths. -/
theorem depth_map {G : PointedGraph V} {H : PointedGraph V₂} (e : V ≃ V₂)
    (hb : e G.base = H.base) (ha : ∀ v w, H.adj (e v) (e w) = G.adj v w) (v : V) :
    depth H (e v) = depth G v := by
  refine le_antisymm (depth_map_le e hb ha v) ?_
  simpa using depth_map_le e.symm (by rw [← hb, Equiv.symm_apply_apply])
    (fun v w => by rw [← ha, Equiv.apply_symm_apply, Equiv.apply_symm_apply]) (e v)

/-- A pair that is isomorphic to one written as `s` is written as `s`. -/
theorem HasState.of_isIsomorphic {P : PrincipalGraphPair V W} {Q : PrincipalGraphPair V₂ W₂}
    {s : List LevelUnits} (hP : HasState P s) (h : IsIsomorphic P Q) : HasState Q s := by
  obtain ⟨G, G', D, lv, lv', hr, ht, hn, hn'⟩ := hP
  obtain ⟨e, e', hb, hb', ha, ha', hd⟩ := h
  refine ⟨rename G e, rename G' e', renameMatching D e e', fun i => (lv i).map e,
    fun i => (lv' i).map e', ⟨fun v => ?_, fun w => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨ht.even, by simpa using ht.length_left, by simpa using ht.length_right, fun i hi => ?_,
      fun i hi => ?_, fun i hi => describesLevel_rename e e' (ht.describes i hi)⟩, fun v => hn _,
    fun w => hn' _⟩
  · simpa [rename] using (depth_map e hb ha (e.symm v)).trans (hr.depth_left _)
  · simpa [rename] using (depth_map e' hb' ha' (e'.symm w)).trans (hr.depth_right _)
  · funext v w
    simpa [rename, hr.adj_left] using ha (e.symm v) (e.symm w)
  · funext v w
    simpa [rename, hr.adj_right] using ha' (e'.symm v) (e'.symm w)
  · intro n hn v
    obtain ⟨u, rfl⟩ := (renameDepth G e n).surjective v
    refine (hd (.inl u.1)).trans ?_
    rw [hr.dual.left n hn u]
    simp only [renameMatching, Equiv.symm_apply_apply]
    rfl
  · intro n hn w
    obtain ⟨u, rfl⟩ := (renameDepth G' e' n).surjective w
    refine (hd (.inr u.1)).trans ?_
    rw [hr.dual.right n hn u]
    simp only [renameMatching, Equiv.symm_apply_apply]
    rfl
  · intro n hn v
    obtain ⟨u, rfl⟩ := (renameDepth G e n).surjective v
    refine (hd (.inl u.1)).trans ?_
    rw [hr.dual.left_odd n hn u]
    simp only [renameMatching, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  · intro n hn w
    obtain ⟨u, rfl⟩ := (renameDepth G' e' n).surjective w
    refine (hd (.inr u.1)).trans ?_
    rw [hr.dual.right_odd n hn u]
    simp only [renameMatching, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    rfl
  · have := ht.isLevelList_left i hi
    refine ⟨this.1.map e.injective, fun v => ?_⟩
    obtain ⟨u, rfl⟩ := e.surjective v
    rw [List.mem_map_of_injective e.injective, this.2]
    simp [rename]
  · have := ht.isLevelList_right i hi
    refine ⟨this.1.map e'.injective, fun v => ?_⟩
    obtain ⟨u, rfl⟩ := e'.surjective v
    rw [List.mem_map_of_injective e'.injective, this.2]
    simp [rename]

/-- **The pairs of principal graphs of a state.**  If the pair `P` is written as the state `s`, the
pairs written as `s` are those isomorphic to `P`. -/
theorem hasState_iff_isIsomorphic {P : PrincipalGraphPair V W} {Q : PrincipalGraphPair V₂ W₂}
    {s : List LevelUnits} (hP : HasState P s) : HasState Q s ↔ IsIsomorphic P Q :=
  ⟨hP.isIsomorphic, hP.of_isIsomorphic⟩

end Published2.Links.SmallIndexSubfactors
