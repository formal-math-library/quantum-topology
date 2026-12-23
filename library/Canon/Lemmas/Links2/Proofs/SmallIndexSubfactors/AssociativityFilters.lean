/-
The associativity tests of the enumeration of graphs and the official test.
-/
import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.TwistedPaths
import Canon.Published2.PrincipalGraphPair.AssociativityTest

/-!
# The associativity tests of the enumeration

The enumeration of graphs records a pair of graphs up to some depth in a state, and tests the
associativity constraint on it when a depth is added.  Altogether these tests are the official
associativity test of the pair at the depth of the state.

## Main results

* `Published2.Links.SmallIndexSubfactors.wholeAssocTest_iff`: the test on two vertices of one depth.
* `Published2.Links.SmallIndexSubfactors.passesStep_iff`: the tests on a new depth.
* `Published2.Links.SmallIndexSubfactors.isAssociativeBelow_iff`: all tests together.
-/

namespace Published2.Links.SmallIndexSubfactors

open Published2.PointedGraph _root_.Subfactor.Gap _root_.SmallIndexSubfactors.Enumeration
open Published2.Links.Subfactor (toPointedGraph)

/-- What `sameDots` decides. -/
theorem sameDots_iff {a b : List ℕ} : ∀ {A B : List (List ℕ)},
    sameDots a b A B = true ↔ A.map (dot a) = B.map (dot b)
  | [], [] => iff_of_true rfl rfl
  | [], _ :: _ => iff_of_false Bool.false_ne_true (by simp)
  | _ :: _, [] => iff_of_false Bool.false_ne_true (by simp)
  | x :: A, y :: B => by
    rw [List.map_cons, List.map_cons, List.cons.injEq, ← sameDots_iff, ← Nat.beq_eq]
    exact Bool.and_eq_true_iff

variable {V V' : Type} {G : WGraph V} {G' : WGraph V'} {d d' : ℝ}

/-- The constraint is the same for the dual vertices. -/
theorem isBalanced_dual (P : PrincipalGraphPair V V') (x y : V ⊕ V') :
    IsBalanced P (P.dual x) (P.dual y) ↔ IsBalanced P x y := by
  let e : V ⊕ V' ≃ V ⊕ V' := ⟨P.dual, P.dual, P.dual_dual, P.dual_dual⟩
  have key : ∀ x y, IsBalanced P x y → IsBalanced P (P.dual x) (P.dual y) := fun x y ⟨f⟩ => by
    have h₁ : (Σ z, Fin (P.adj (P.dual x) (P.dual z)) × Fin (P.adj z y)) ≃
        Σ z, Fin (P.adj (P.dual x) z) × Fin (P.adj (P.dual z) (P.dual (P.dual y))) :=
      (Equiv.sigmaCongrRight fun z => Equiv.prodCongr (Equiv.refl _) (finCongr (by
        change P.adj z y = P.adj (P.dual (P.dual z)) (P.dual (P.dual y))
        rw [P.dual_dual, P.dual_dual]))).trans (Equiv.sigmaCongrLeft
          (β := fun z => Fin (P.adj (P.dual x) z) × Fin (P.adj (P.dual z) (P.dual (P.dual y)))) e)
    have h₂ : (Σ z, Fin (P.adj x z) × Fin (P.adj (P.dual z) (P.dual y))) ≃
        Σ z, Fin (P.adj (P.dual (P.dual x)) (P.dual z)) × Fin (P.adj z (P.dual y)) :=
      (Equiv.sigmaCongrRight fun z => Equiv.prodCongr (finCongr (by
        change P.adj x z = P.adj (P.dual (P.dual x)) (P.dual (P.dual z))
        rw [P.dual_dual, P.dual_dual])) (Equiv.refl _)).trans (Equiv.sigmaCongrLeft
          (β := fun z => Fin (P.adj (P.dual (P.dual x)) (P.dual z)) × Fin (P.adj z (P.dual y))) e)
    exact ⟨h₁.symm.trans (f.symm.trans h₂)⟩
  refine ⟨fun h => ?_, key x y⟩
  have := key _ _ h
  rwa [P.dual_dual, P.dual_dual] at this

variable {D : DepthMatching G G'}

/-- The constraint is void for vertices whose depths are not equal and do not differ by two. -/
theorem isBalanced_of_depth (hG : G.IsGraded d) (hG' : G'.IsGraded d') {w : V} {v : V'}
    (h : G.depth w ≠ G'.depth v ∧ G.depth w ≠ G'.depth v + 2 ∧ G'.depth v ≠ G.depth w + 2) :
    IsBalanced (matchingPair hG hG' D) (.inl w) (.inr v) :=
  (isBalanced_iff hG hG' D List.nodup_nil List.nodup_nil (fun x h₁ h₂ => by omega)
    fun x h₁ h₂ => by omega).2 rfl

section Whole

variable {lv : ℕ → List V} {lv' : ℕ → List V'} {s : List LevelUnits} {k : ℕ}

/-- The neighbours of the vertices of a depth that a state records. -/
theorem mem_neighbours {W : Type} {H : WGraph W} {l : ℕ → List W} {n : ℕ}
    (h : ∀ i, i ≤ n → IsLevelList H (0 + i) (l i)) (hk : k + 1 ≤ n) :
    (l (k + 1) ++ belowList l k).Nodup ∧
      ∀ x, x ∈ l (k + 1) ++ belowList l k ↔ H.depth x = k + 1 ∨ k = H.depth x + 1 := by
  simp only [zero_add] at h
  rcases k with _ | i
  · simpa [belowList, IsLevelList] using h 1 hk
  · obtain ⟨h₁, h₂⟩ := nodup_append_of_isLevelList (h i (by omega)) (h (i + 2) (by omega))
    refine ⟨h₁, fun x => (h₂ x).trans ?_⟩
    omega

/-- The neighbours of the vertices of an even depth are matched in pairs. -/
theorem exists_matched_neighbours (h : IsTruncationFrom D 0 lv lv' s) (hk : k + 1 ≤ s.length)
    (he : Even k) : ∃ P : List (V × V'), lv (k + 1) ++ belowList lv k = P.map Prod.fst ∧
      lv' (k + 1) ++ belowList lv' k = P.map Prod.snd ∧ ∀ p ∈ P, D.Matched p.1 p.2 := by
  obtain ⟨P, hP, hP', hPm⟩ := h.exists_matched hk he.add_one
  rcases k with _ | i
  · exact ⟨P, by simp [belowList, hP], by simp [belowList, hP'], hPm⟩
  · obtain ⟨Q, hQ, hQ', hQm⟩ := h.exists_matched (j := i) (by omega)
      (Nat.not_even_iff_odd.1 (Nat.even_add_one.1 he))
    exact ⟨P ++ Q, by simp [belowList, hP, hQ], by simp [belowList, hP', hQ'],
      fun p hp => (List.mem_append.1 hp).elim (hPm p) (hQm p)⟩

/-- **The test on a whole state** with one depth more than `k` decides the associativity constraint
for the vertices of depth `k`. -/
theorem wholeAssocTest_iff (hG : G.IsGraded d) (hG' : G'.IsGraded d')
    (h : IsTruncationFrom D 0 lv lv' s) (hk : s.length = k + 1) :
    wholeAssocTest s = true ↔ ∀ w v, G.depth w = k → G'.depth v = k →
      IsBalanced (matchingPair hG hG' D) (.inl w) (.inr v) := by
  have hl := h.isLevelList_left k (by omega)
  have hl' := h.isLevelList_right k (by omega)
  rw [zero_add] at hl hl'
  obtain ⟨hn, hm⟩ := mem_neighbours h.isLevelList_left hk.ge
  obtain ⟨hn', hm'⟩ := mem_neighbours h.isLevelList_right hk.ge
  have htop := h.rows_levelAt (j := k + 1) hk.ge
  have hmid := h.rows_levelAt (j := k) (by omega)
  have hb : ∀ {w v}, G.depth w = k → G'.depth v = k →
      (IsBalanced (matchingPair hG hG' D) (.inl w) (.inr v) ↔ _) := fun {w v} hw hv =>
    isBalanced_iff hG hG' D hn hn' (fun x h₁ _ => (hm x).2 (by omega))
      fun x h₁ _ => (hm' x).2 (by omega)
  simp only [wholeAssocTest, hk, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, htop.1, htop.2,
    hmid.1, hmid.2]
  rw [show belowList lv (k + 1) = lv k from rfl, show belowList lv' (k + 1) = lv' k from rfl,
    fullRows_map_levelRow G hG.adj_comm, fullRows_map_levelRow G' hG'.adj_comm]
  rcases Nat.even_or_odd k with hke | hko
  · rw [if_pos (Nat.odd_iff.1 hke.add_one), beq_iff_eq]
    obtain ⟨P, hP, hP', hPm⟩ := exists_matched_neighbours h hk.ge hke
    rw [(h.twinList_levelAt (j := k) (by omega) hke).1,
      (h.twinList_levelAt (j := k) (by omega) hke).2]
    have key : ∀ a ∈ lv' k, ∀ b ∈ lv k,
        ((P.map fun x => G'.adj (D.rightMap a) x.2 * G.adj b x.1).sum =
          (P.map fun x => G'.adj a x.2 * G.adj (D.leftMap b) x.1).sum ↔
        IsBalanced (matchingPair hG hG' D) (.inl b) (.inr a)) := fun a ha b hb' => by
      have ha := (hl'.2 a).1 ha
      have hb' := (hl.2 b).1 hb'
      rw [hb hb' ha, hP, hP', List.map_map, List.map_map]
      refine iff_of_eq (congrArg₂ (fun a b : List ℕ => a.sum = b.sum)
        (List.map_congr_left fun z hz => ?_) (List.map_congr_left fun z hz => ?_))
      · rw [Function.comp_apply, verticalEdges_of_matched' hG hG' D (hPm z hz) (ha ▸ hke),
          hG'.adj_comm, hG.adj_comm]
      · rw [Function.comp_apply, verticalEdges_of_matched hG hG' D (hPm z hz) (hb' ▸ hke)]
    simp only [gram_eq, List.map_map, List.map_inj_left, Function.comp_apply, hP, hP', dot_map]
    exact ⟨fun H w v hw hv => (key v ((hl'.2 v).2 hv) w ((hl.2 w).2 hw)).1
      (H v ((hl'.2 v).2 hv) w ((hl.2 w).2 hw)), fun H a ha b hb => (key a ha b hb).2
        (H b a ((hl.2 b).1 hb) ((hl'.2 a).1 ha))⟩
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by
      have := Nat.odd_iff.1 hko
      omega⟩
    have heven : Even (i + 1 + 1) := hko.add_one
    have hie : Even i := Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 hko)
    rw [if_neg (by rw [Nat.even_iff.1 heven]; omega), beq_iff_eq]
    obtain ⟨P, hP, hP', hPm⟩ := h.exists_matched (j := i + 1) (by omega) hko
    have htwl : ∀ f : V → ℕ,
        twinList ((levelAt s (i + 1 + 1)).leftUnits ++ (levelAt s i).leftUnits)
          ((lv (i + 1 + 1) ++ lv i).map f) =
        (lv (i + 1 + 1) ++ lv i).map fun x => f (D.leftMap x) := fun f => by
      rw [List.map_append, twinList_append _ _ _ _ (by
          rw [List.length_map, (h.length_units (j := i + 1 + 1) (by omega) heven).1]),
        (h.twinList_levelAt (j := i + 1 + 1) (by omega) heven).1,
        (h.twinList_levelAt (j := i) (by omega) hie).1, List.map_append]
    have htwr : ∀ f : V' → ℕ,
        twinList ((levelAt s (i + 1 + 1)).rightUnits ++ (levelAt s i).rightUnits)
          ((lv' (i + 1 + 1) ++ lv' i).map f) =
        (lv' (i + 1 + 1) ++ lv' i).map fun x => f (D.rightMap x) := fun f => by
      rw [List.map_append, twinList_append _ _ _ _ (by
          rw [List.length_map, (h.length_units (j := i + 1 + 1) (by omega) heven).2]),
        (h.twinList_levelAt (j := i + 1 + 1) (by omega) heven).2,
        (h.twinList_levelAt (j := i) (by omega) hie).2, List.map_append]
    have hmem : ∀ a ∈ P, a.1 ∈ lv (i + 1) ∧ a.2 ∈ lv' (i + 1) := fun a ha =>
      ⟨hP ▸ List.mem_map.2 ⟨a, ha, rfl⟩, hP' ▸ List.mem_map.2 ⟨a, ha, rfl⟩⟩
    have key : ∀ a ∈ P, ∀ b ∈ P,
        (((lv (i + 1 + 1) ++ lv i).map fun x => G.adj a.1 (D.leftMap x) * G.adj b.1 x).sum =
          ((lv' (i + 1 + 1) ++ lv' i).map fun x => G'.adj a.2 x * G'.adj b.2 (D.rightMap x)).sum ↔
        IsBalanced (matchingPair hG hG' D) (.inl b.1) (.inr a.2)) := fun a ha b hb' => by
      rw [hb ((hl.2 _).1 (hmem b hb').1) ((hl'.2 _).1 (hmem a ha).2)]
      refine iff_of_eq (congrArg₂ (fun a b : List ℕ => a.sum = b.sum)
        (List.map_congr_left fun x hx => ?_) (List.map_congr_left fun x hx => ?_))
      · have hx' : Even (G.depth x) := by
          rcases (hm x).1 hx with h | h
          · exact h ▸ heven
          · rwa [show G.depth x = i by omega]
        rw [verticalEdges_of_matched hG hG' D (hPm a ha) hx', hG.adj_comm a.1, hG.adj_comm b.1]
      · have hx' : Even (G'.depth x) := by
          rcases (hm' x).1 hx with h | h
          · exact h ▸ heven
          · rwa [show G'.depth x = i by omega]
        rw [verticalEdges_of_matched' hG hG' D (hPm b hb') hx']
    simp only [gram_eq, List.map_map, List.map_inj_left, hP, hP', show i + 1 + 1 - 2 = i by omega,
      show belowList lv (i + 1) = lv i from rfl, show belowList lv' (i + 1) = lv' i from rfl,
      Function.comp_def, htwl, htwr, dot_map]
    refine ⟨fun H w v hw hv => ?_, fun H a ha b hb' => (key a ha b hb').2
      (H _ _ ((hl.2 _).1 (hmem b hb').1) ((hl'.2 _).1 (hmem a ha).2))⟩
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (hP ▸ (hl.2 w).2 hw)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hP' ▸ (hl'.2 v).2 hv)
    exact (key a ha b hb').1 (H a ha b hb')

end Whole

section Step

variable {lv : ℕ → List V} {lv' : ℕ → List V'} {s : List LevelUnits}

/-- **The test on a new odd depth** decides the associativity constraint for its vertices and those
two depths below. -/
theorem pairedAssocTest_iff (hG : G.IsGraded d) (hG' : G'.IsGraded d')
    (h : IsTruncationFrom D 0 lv lv' s) (hodd : Odd (0 + s.length + 1))
    (ws : List {v // G.depth v = 0 + s.length + 1}) :
    pairedAssocTest s (ws.map fun w => (levelRow G (lv s.length) w.1,
        levelRow G' (lv' s.length) (D.across _ hodd w).1)) = true ↔
      ∀ w ∈ ws, ∀ v, G'.depth v + 1 = s.length →
        IsBalanced (matchingPair hG hG' D) (.inl w.1) (.inr v) := by
  obtain ⟨n, hn⟩ : ∃ n, s.length = n := ⟨_, rfl⟩
  simp only [pairedAssocTest, List.all_eq_true, List.forall_mem_map, sameDots_iff]
  refine forall₂_congr fun w hw => ?_
  rcases n with _ | k
  · -- at depth one there is nothing below
    refine iff_of_true ?_ fun v hv => by omega
    have hs : s = [] := List.length_eq_zero_iff.1 hn
    subst hs
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h.length_left
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 h.length_right
    simp [levelAt, LevelUnits.leftRows, LevelUnits.rightRows, LevelUnits.leftUnits,
      LevelUnits.rightUnits, twinList, columns_eq, unitRows, levelRow, dot, List.range_succ, ha, hb]
  have heven : Even (k + 1) := by
    have := Nat.odd_iff.1 hodd
    exact Nat.even_iff.2 (by omega)
  obtain ⟨P, hP, hP', hPm⟩ := h.exists_matched (j := k) (by omega)
    (Nat.not_even_iff_odd.1 (Nat.even_add_one.1 heven))
  have hl := h.isLevelList_left (k + 1) (by omega)
  have hl' := h.isLevelList_right (k + 1) (by omega)
  have hk := h.isLevelList_left k (by omega)
  have hk' := h.isLevelList_right k (by omega)
  rw [zero_add] at hl hl' hk hk'
  have hrows := h.rows_levelAt (j := k + 1) (by omega)
  have htw := h.twinList_levelAt (j := k + 1) (by omega) heven (α := List ℕ)
  simp only [hn, Nat.add_sub_cancel]
  have e₁ : columns ((lv (k + 1)).map fun v => levelRow G (lv k) (D.leftMap v)) (lv k).length =
      (lv k).map fun p => ((lv (k + 1)).map D.leftMap).map fun x => G.adj p x := by
    rw [← columns_map_levelRow, List.map_map]
    rfl
  have e₂ : columns ((lv' (k + 1)).map fun v => levelRow G' (lv' k) (D.rightMap v)) (lv k).length =
      (lv' k).map fun p => ((lv' (k + 1)).map D.rightMap).map fun x => G'.adj p x := by
    rw [show (lv k).length = (lv' k).length by rw [hP, hP', List.length_map, List.length_map],
      ← columns_map_levelRow, List.map_map]
    rfl
  rw [(h.rows_levelAt (j := k) (by omega)).1, List.length_map, hrows.1, hrows.2,
    htw.1, htw.2, show belowList lv (k + 1) = lv k from rfl,
    show belowList lv' (k + 1) = lv' k from rfl, e₁, e₂, hP, hP']
  have hwd : G.depth w.1 = k + 2 := w.2.trans (by omega)
  have hwm : D.Matched w.1 (D.across _ hodd w).1 := ⟨_, hodd, w, rfl, rfl⟩
  have key : ∀ z ∈ P, (((lv (k + 1)).map fun x => G.adj x w.1 * G.adj z.1 (D.leftMap x)).sum =
      ((lv' (k + 1)).map fun x =>
        G'.adj x (D.across _ hodd w).1 * G'.adj z.2 (D.rightMap x)).sum ↔
      IsBalanced (matchingPair hG hG' D) (.inl w.1) (.inr z.2)) := fun z hz => by
    have hzd : G'.depth z.2 = k := (hk'.2 _).1 (hP' ▸ List.mem_map.2 ⟨z, hz, rfl⟩)
    rw [isBalanced_iff hG hG' D hl.1 hl'.1 (fun x _ _ => (hl.2 x).2 (by omega))
      fun x _ _ => (hl'.2 x).2 (by omega)]
    have hperm := (perm_map_of_involutive hl' D.rightMap_rightMap D.depth_rightMap).map
      fun x => G'.adj z.2 x * verticalEdges (matchingPair hG hG' D) x w.1
    rw [← hperm.sum_eq, List.map_map]
    refine iff_of_eq (congrArg₂ (fun a b : List ℕ => a.sum = b.sum)
      (List.map_congr_left fun x hx => ?_) (List.map_congr_left fun x hx => ?_))
    · rw [verticalEdges_of_matched hG hG' D (hPm z hz) ((hl.2 x).1 hx ▸ heven), mul_comm,
        hG.adj_comm z.1]
    · rw [Function.comp_apply, verticalEdges_of_matched' hG hG' D hwm
        ((D.depth_rightMap x).trans ((hl'.2 x).1 hx) ▸ heven), D.rightMap_rightMap, mul_comm,
        hG'.adj_comm x]
  simp only [List.map_map, List.map_inj_left, levelRow, Function.comp_def, dot_map]
  refine ⟨fun H v hv => ?_, fun H z hz => (key z hz).2 (H _ ?_)⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (hP' ▸ (hk'.2 v).2 (Nat.succ_injective hv))
    exact (key z hz).1 (H z hz)
  · rw [(hk'.2 _).1 (hP' ▸ List.mem_map.2 ⟨z, hz, rfl⟩)]

/-- The two rows of the unit of a vertex are those of the vertex and of its partner. -/
theorem elim_orbitUnit {W : Type} [DecidableEq W] {τ : W → W} (key : W → List ℕ) (v : W) :
    (orbitUnit τ key v).elim id Prod.fst = key v ∧
      (orbitUnit τ key v).elim id Prod.snd = key (τ v) := by
  rw [orbitUnit]
  split_ifs with h
  · exact ⟨rfl, congrArg key h.symm⟩
  · exact ⟨rfl, rfl⟩

open Classical in
/-- **The test on a new even depth of the first graph** decides the associativity constraint for its
vertices and those of the second graph two depths below. -/
theorem orbitLeftAssocTest_iff (hG : G.IsGraded d) (hG' : G'.IsGraded d')
    (h : IsTruncationFrom D 0 lv lv' s) (heven : Even (0 + s.length + 1))
    (os : List {v // G.depth v = 0 + s.length + 1}) :
    orbitLeftAssocTest s (os.map (orbitUnit (D.left _) fun v => levelRow G (lv s.length) v.1)) =
        true ↔ ∀ w ∈ os, ∀ v, G'.depth v + 1 = s.length →
      IsBalanced (matchingPair hG hG' D) (.inl w.1) (.inr v) := by
  obtain ⟨k, hn⟩ : ∃ k, s.length = k + 1 := ⟨s.length - 1, by
    have := Nat.even_iff.1 heven
    omega⟩
  have hodd : Odd (k + 1) := by
    have := Nat.even_iff.1 heven
    exact Nat.odd_iff.2 (by omega)
  have hke : Even k := Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 hodd)
  obtain ⟨P, hP, hP', hPm⟩ := h.exists_matched (j := k + 1) (by omega) hodd
  have hl := h.isLevelList_left (k + 1) (by omega)
  have hl' := h.isLevelList_right (k + 1) (by omega)
  have hk' := h.isLevelList_right k (by omega)
  rw [zero_add] at hl hl' hk'
  simp only [orbitLeftAssocTest, orbitUnitAssocTest, List.all_eq_true, List.forall_mem_map,
    sameDots_iff, (elim_orbitUnit _ _).1, (elim_orbitUnit _ _).2]
  refine forall₂_congr fun w hw => ?_
  simp only [hn, Nat.add_sub_cancel]
  rw [(h.length_units (j := k) (by omega) hke).2,
    (h.rows_levelAt (j := k + 1) (by omega)).2, show belowList lv' (k + 1) = lv' k from rfl,
    columns_map_levelRow, (h.twinList_levelAt (j := k) (by omega) hke).2]
  have hwd : G.depth w.1 = k + 2 := w.2.trans (by omega)
  have key : ∀ i, G'.depth i = k →
      ((P.map fun x => G.adj x.1 w.1 * G'.adj (D.rightMap i) x.2).sum =
        (P.map fun x => G.adj x.1 (D.left _ w).1 * G'.adj i x.2).sum ↔
      IsBalanced (matchingPair hG hG' D) (.inl w.1) (.inr i)) := fun i hi => by
    rw [isBalanced_iff hG hG' D hl.1 hl'.1 (fun x _ _ => (hl.2 x).2 (by omega))
      fun x _ _ => (hl'.2 x).2 (by omega), hP, hP', List.map_map, List.map_map]
    refine iff_of_eq (congrArg₂ (fun a b : List ℕ => a.sum = b.sum)
      (List.map_congr_left fun x hx => ?_) (List.map_congr_left fun x hx => ?_))
    · rw [Function.comp_apply, verticalEdges_of_matched' hG hG' D (hPm x hx) (hi ▸ hke), mul_comm,
        hG'.adj_comm]
    · rw [Function.comp_apply, verticalEdges_of_matched hG hG' D (hPm x hx)
        (hwd ▸ hke.add_one.add_one), mul_comm, hG.adj_comm, D.leftMap_coe]
  simp only [levelRow, List.map_map, List.map_inj_left, Function.comp_def, hP, hP', dot_map]
  exact ⟨fun H v hv => (key v (Nat.succ_injective hv)).1
    (H v ((hk'.2 v).2 (Nat.succ_injective hv))),
    fun H v hv => (key v ((hk'.2 v).1 hv)).2 (H v (by rw [(hk'.2 v).1 hv]))⟩

open Classical in
/-- **The test on a new even depth of the second graph** decides the associativity constraint for
its vertices and those of the first graph two depths below. -/
theorem orbitRightAssocTest_iff (hG : G.IsGraded d) (hG' : G'.IsGraded d')
    (h : IsTruncationFrom D 0 lv lv' s) (heven : Even (0 + s.length + 1))
    (os : List {v // G'.depth v = 0 + s.length + 1}) :
    orbitRightAssocTest s (os.map (orbitUnit (D.right _) fun v => levelRow G' (lv' s.length) v.1)) =
        true ↔ ∀ v ∈ os, ∀ w, G.depth w + 1 = s.length →
      IsBalanced (matchingPair hG hG' D) (.inl w) (.inr v.1) := by
  obtain ⟨k, hn⟩ : ∃ k, s.length = k + 1 := ⟨s.length - 1, by
    have := Nat.even_iff.1 heven
    omega⟩
  have hodd : Odd (k + 1) := by
    have := Nat.even_iff.1 heven
    exact Nat.odd_iff.2 (by omega)
  have hke : Even k := Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 hodd)
  obtain ⟨P, hP, hP', hPm⟩ := h.exists_matched (j := k + 1) (by omega) hodd
  have hl := h.isLevelList_left (k + 1) (by omega)
  have hl' := h.isLevelList_right (k + 1) (by omega)
  have hk := h.isLevelList_left k (by omega)
  rw [zero_add] at hl hl' hk
  simp only [orbitRightAssocTest, orbitUnitAssocTest, List.all_eq_true, List.forall_mem_map,
    sameDots_iff, (elim_orbitUnit _ _).1, (elim_orbitUnit _ _).2]
  refine forall₂_congr fun v hv => ?_
  simp only [hn, Nat.add_sub_cancel]
  rw [(h.length_units (j := k) (by omega) hke).1,
    (h.rows_levelAt (j := k + 1) (by omega)).1, show belowList lv (k + 1) = lv k from rfl,
    columns_map_levelRow, (h.twinList_levelAt (j := k) (by omega) hke).1]
  have hvd : G'.depth v.1 = k + 2 := v.2.trans (by omega)
  have key : ∀ i, G.depth i = k →
      ((P.map fun x => G'.adj x.2 v.1 * G.adj (D.leftMap i) x.1).sum =
        (P.map fun x => G'.adj x.2 (D.right _ v).1 * G.adj i x.1).sum ↔
      IsBalanced (matchingPair hG hG' D) (.inl i) (.inr v.1)) := fun i hi => by
    rw [isBalanced_iff hG hG' D hl.1 hl'.1 (fun x _ _ => (hl.2 x).2 (by omega))
      fun x _ _ => (hl'.2 x).2 (by omega), hP, hP', List.map_map, List.map_map, eq_comm]
    refine iff_of_eq (congrArg₂ (fun a b : List ℕ => a.sum = b.sum)
      (List.map_congr_left fun x hx => ?_) (List.map_congr_left fun x hx => ?_))
    · rw [Function.comp_apply, verticalEdges_of_matched' hG hG' D (hPm x hx)
        (hvd ▸ hke.add_one.add_one), D.rightMap_coe, hG.adj_comm i]
    · rw [Function.comp_apply, verticalEdges_of_matched hG hG' D (hPm x hx) (hi ▸ hke),
        hG'.adj_comm v.1]
  simp only [levelRow, List.map_map, List.map_inj_left, Function.comp_def, hP, hP', dot_map]
  exact ⟨fun H w hw => (key w (Nat.succ_injective hw)).1 (H w ((hk.2 w).2 (Nat.succ_injective hw))),
    fun H w hw => (key w ((hk.2 w).1 hw)).2 (H w (by rw [(hk.2 w).1 hw]))⟩

/-- The constraint for two vertices of the same odd depth or of odd depths that differ by two can be
read at their matched vertices. -/
theorem isBalanced_matched (hG : G.IsGraded d) (hG' : G'.IsGraded d') {w z : V} {v z' : V'}
    (hw : D.Matched w z') (hv : D.Matched z v) :
    IsBalanced (matchingPair hG hG' D) (.inl w) (.inr v) ↔
      IsBalanced (matchingPair hG hG' D) (.inl z) (.inr z') := by
  have key : ∀ {a b}, D.Matched a b → (matchingPair hG hG' D).dual (.inl a) = .inr b := by
    rintro a b ⟨n, hn, x, rfl, rfl⟩
    exact (isDualityOf_matchingPair hG hG' D).left_odd _ hn x
  rw [← isBalanced_dual, key hw, ← key hv, PrincipalGraphPair.dual_dual, isBalanced_comm]

/-- The constraint for two vertices of even depths can be read at their partners. -/
theorem isBalanced_partner (hG : G.IsGraded d) (hG' : G'.IsGraded d') {w : V} {v : V'}
    (hw : Even (G.depth w)) (hv : Even (G'.depth v)) :
    IsBalanced (matchingPair hG hG' D) (.inl (D.leftMap w)) (.inr (D.rightMap v)) ↔
      IsBalanced (matchingPair hG hG' D) (.inl w) (.inr v) := by
  have h₁ : (matchingPair hG hG' D).dual (.inl w) = .inl (D.leftMap w) :=
    (isDualityOf_matchingPair hG hG' D).left _ hw ⟨w, rfl⟩
  have h₂ : (matchingPair hG hG' D).dual (.inr v) = .inr (D.rightMap v) :=
    (isDualityOf_matchingPair hG hG' D).right _ hv ⟨v, rfl⟩
  rw [← isBalanced_dual _ (.inl w), h₁, h₂]

/-- The vertices of an orbit are a vertex and its partner. -/
theorem eq_or_eq_of_mem_orbitList {W : Type} [DecidableEq W] {τ : W → W} {v x : W}
    (h : x ∈ orbitList τ v) : x = v ∨ x = τ v := by
  rw [orbitList] at h
  split_ifs at h <;> simp_all

/-- A new depth of a state passes the tests for such a depth. -/
def PassesStep (F : StateFilters) (s : List LevelUnits) : LevelUnits → Prop
  | .odd u => F.paired s u = true
  | .even l r => F.orbitLeft s l = true ∧ F.orbitRight s r = true

/-- **The tests on a new depth** decide the associativity constraint for its vertices and those of
the other graph two depths below. -/
theorem passesStep_iff (hG : G.IsGraded d) (hG' : G'.IsGraded d')
    (h : IsTruncationFrom D 0 lv lv' s) {next : List V} {next' : List V'} {u : LevelUnits}
    (hn : IsLevelList G (0 + s.length + 1) next) (hn' : IsLevelList G' (0 + s.length + 1) next')
    (hu : DescribesLevel D (0 + s.length) (lv s.length) (lv' s.length) next next' u) :
    PassesStep assocFilters s u ↔
      ∀ w v, (G.depth w = s.length + 1 ∧ G'.depth v + 1 = s.length) ∨
        (G'.depth v = s.length + 1 ∧ G.depth w + 1 = s.length) →
      IsBalanced (matchingPair hG hG' D) (.inl w) (.inr v) := by
  classical
  cases u with
  | odd u =>
    obtain ⟨ho, ws, rfl, rfl, rfl⟩ := hu
    refine (pairedAssocTest_iff hG hG' h ho ws).trans ⟨fun H w v hwv => ?_, fun H w hw v hv =>
      H w.1 v (.inl ⟨w.2.trans (by omega), hv⟩)⟩
    have hmem : ∀ w, G.depth w = s.length + 1 → ∀ v, G'.depth v + 1 = s.length →
        IsBalanced (matchingPair hG hG' D) (.inl w) (.inr v) := fun w hw v hv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((hn.2 w).2 (hw.trans (by omega)))
      exact H x hx v hv
    rcases hwv with ⟨hw, hv⟩ | ⟨hv, hw⟩
    · exact hmem w hw v hv
    · have := Nat.odd_iff.1 ho
      have hw' : Odd (G.depth w) := Nat.odd_iff.2 (by omega)
      have hv' : Odd (G'.depth v) := Nat.odd_iff.2 (by omega)
      have h₁ : D.Matched w (D.across _ hw' ⟨w, rfl⟩).1 := ⟨_, hw', _, rfl, rfl⟩
      have h₂ : D.Matched ((D.across _ hv').symm ⟨v, rfl⟩).1 v := ⟨_, hv', _, rfl, by simp⟩
      refine (isBalanced_matched hG hG' h₁ h₂).2 (hmem _ ?_ _ ?_)
      · rw [← h₂.depth.1, hv]
      · rw [h₁.depth.1, hw]
  | even l r =>
    obtain ⟨he, os, os', rfl, rfl, rfl, rfl⟩ := hu
    refine (and_congr (orbitLeftAssocTest_iff hG hG' h he os)
      (orbitRightAssocTest_iff hG hG' h he os')).trans ⟨?_, fun H => ⟨fun w _ v hv =>
        H w.1 v (.inl ⟨w.2.trans (by omega), hv⟩), fun v _ w hw =>
        H w v.1 (.inr ⟨v.2.trans (by omega), hw⟩)⟩⟩
    have := Nat.even_iff.1 he
    rintro ⟨H, H'⟩ w v (⟨hw, hv⟩ | ⟨hv, hw⟩)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ((hn.2 w).2 (hw.trans (by omega)))
      obtain ⟨x, hx, hxy⟩ := List.mem_flatMap.1 hy
      rcases eq_or_eq_of_mem_orbitList hxy with rfl | rfl
      · exact H y hx v hv
      · rw [← D.leftMap_coe, ← D.rightMap_rightMap v]
        exact (isBalanced_partner hG hG' (Nat.even_iff.2 (by omega))
          (Nat.even_iff.2 (by rw [D.depth_rightMap]; omega))).2
            (H x hx _ (by rwa [D.depth_rightMap]))
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ((hn'.2 v).2 (hv.trans (by omega)))
      obtain ⟨x, hx, hxy⟩ := List.mem_flatMap.1 hy
      rcases eq_or_eq_of_mem_orbitList hxy with rfl | rfl
      · exact H' y hx w hw
      · rw [← D.rightMap_coe, ← D.leftMap_leftMap w]
        exact (isBalanced_partner hG hG' (Nat.even_iff.2 (by rw [D.depth_leftMap]; omega))
          (Nat.even_iff.2 (by omega))).2 (H' x hx _ (by rwa [D.depth_leftMap]))

end Step

/-- The first depths of a state form a state. -/
theorem isTruncationFrom_take {lv : ℕ → List V} {lv' : ℕ → List V'} {s : List LevelUnits}
    (h : IsTruncationFrom D 0 lv lv' s) (j : ℕ) : IsTruncationFrom D 0 lv lv' (s.take j) where
  even := h.even
  length_left := h.length_left
  length_right := h.length_right
  isLevelList_left i hi := h.isLevelList_left i (hi.trans (List.length_take_le' _ _))
  isLevelList_right i hi := h.isLevelList_right i (hi.trans (List.length_take_le' _ _))
  describes i hi := by
    rw [List.getElem_take]
    exact h.describes i (hi.trans_le (List.length_take_le' _ _))

/-- **The associativity test.**  Let a state record a pair of principal graphs up to some depth.
The pair passes the official associativity test at this depth exactly when the state passes the
associativity filters each time that a depth is added. -/
theorem isAssociativeBelow_iff (hG : G.IsGraded d) (hG' : G'.IsGraded d')
    {P : PrincipalGraphPair V V'} (h₁ : P.principal = toPointedGraph hG)
    (h₂ : P.dualPrincipal = toPointedGraph hG') (hP : IsDualityOf D P.dual) {lv : ℕ → List V}
    {lv' : ℕ → List V'} {s : List LevelUnits} (h : IsTruncationFrom D 0 lv lv' s) :
    P.IsAssociativeBelow s.length ↔ ∀ j (hj : j < s.length),
      PassesStep assocFilters (s.take j) s[j] ∧ assocFilters.whole (s.take (j + 1)) = true := by
  obtain rfl := eq_matchingPair hG hG' h₁ h₂ hP
  have hstep : ∀ j (hj : j < s.length), PassesStep assocFilters (s.take j) s[j] ∧
      assocFilters.whole (s.take (j + 1)) = true ↔ ∀ w v,
        ((G.depth w = j + 1 ∧ G'.depth v + 1 = j) ∨ (G'.depth v = j + 1 ∧ G.depth w + 1 = j) ∨
          (G.depth w = j ∧ G'.depth v = j)) →
        IsBalanced (matchingPair hG hG' D) (.inl w) (.inr v) := fun j hj => by
    have hj' : (s.take j).length = j := List.length_take_of_le hj.le
    have h₁ := passesStep_iff hG hG' (isTruncationFrom_take h j) (next := lv (j + 1))
      (next' := lv' (j + 1)) (u := s[j]) (by rw [hj']; exact h.isLevelList_left (j + 1) hj)
      (by rw [hj']; exact h.isLevelList_right (j + 1) hj) (by rw [hj']; exact h.describes j hj)
    have h₂ := wholeAssocTest_iff hG hG' (isTruncationFrom_take h (j + 1))
      (List.length_take_of_le hj)
    rw [hj'] at h₁
    refine (and_congr h₁ h₂).trans ⟨?_, fun H => ⟨fun w v hwv => H w v (hwv.imp_right .inl),
      fun w v hw hv => H w v (.inr (.inr ⟨hw, hv⟩))⟩⟩
    rintro ⟨H, H'⟩ w v (hwv | hwv | ⟨hw, hv⟩)
    exacts [H w v (.inl hwv), H w v (.inr hwv), H' w v hw hv]
  rw [forall₂_congr hstep]
  constructor
  · intro H j hj w v hwv
    have H' : ∀ x y, Sum.elim G.depth G'.depth x < s.length →
        Sum.elim G.depth G'.depth y ≤ s.length →
        IsBalanced (matchingPair hG hG' D) x y := fun x y hx hy =>
      H x y (by rw [depth_matchingPair]; exact_mod_cast hx)
        (by rw [depth_matchingPair]; exact_mod_cast hy)
    rcases hwv with ⟨hw, hv⟩ | ⟨hv, hw⟩ | ⟨hw, hv⟩
    · exact (isBalanced_comm _ _ _).1 (H' (.inr v) (.inl w) (by simp; omega) (by simp; omega))
    · exact H' (.inl w) (.inr v) (by simp; omega) (by simp; omega)
    · exact H' (.inl w) (.inr v) (by simp; omega) (by simp; omega)
  · intro H
    have key : ∀ w v, G.depth w ≤ s.length → G'.depth v ≤ s.length →
        (G.depth w < s.length ∨ G'.depth v < s.length) →
        IsBalanced (matchingPair hG hG' D) (.inl w) (.inr v) := fun w v hw hv hwv => by
      by_cases h₀ : G.depth w = G'.depth v
      · exact H _ (by omega) w v (.inr (.inr ⟨rfl, h₀.symm⟩))
      by_cases h₁ : G.depth w = G'.depth v + 2
      · exact H (G'.depth v + 1) (by omega) w v (.inl ⟨h₁, rfl⟩)
      by_cases h₂ : G'.depth v = G.depth w + 2
      · exact H (G.depth w + 1) (by omega) w v (.inr (.inl ⟨h₂, rfl⟩))
      exact isBalanced_of_depth hG hG' ⟨h₀, h₁, h₂⟩
    rintro (w | v) (w' | v') hx hy <;> rw [depth_matchingPair] at hx hy <;> norm_cast at hx hy
    · exact isBalanced_inl_inl _ _ _
    · exact key w v' hx.le hy (.inl hx)
    · exact (isBalanced_comm _ _ _).1 (key w' v hy hx.le (.inr hx))
    · exact isBalanced_inr_inr _ _ _

end Published2.Links.SmallIndexSubfactors
