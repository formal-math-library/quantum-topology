/-
Vertex bases for the gappy families with a vector of norm four or five after the gappy one.
-/
import Canon.Lemmas.Greene.BergeList.SmallFamilies
import Canon.Lemmas.Greene.VertexBasis.GappyVectors

/-!
# The gappy families with a long vector after the gappy one

Vertex bases and parameters for Proposition 7.5(3) and for the two families missing there.
-/

namespace Greene.Gappy

open Finset Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ} {g k j : ℕ}

/-- The vertex basis of Proposition 7.5(3). -/
def triangleBasis (n a c : ℕ) : List (Fin (n + 1) → ℤ) :=
  (seg 0 (a + 2) - unit (a + 2)) :: stepVec (a + 3) :: -(unit 0 + unit (a + 2) - unit (a + 4)) ::
    (stepRun 1 (a + 1) ++ tailList (seg (a + 1) (a + 5) - unit (a + 5)) (a + 5) c)

/-- It is a chain. -/
theorem isChainList_triangleBasis (a c : ℕ) : IsChainList (triangleBasis (a + 4 + c) a c) := by
  refine (((isChainList_stepRun_append le_rfl (by omega) (isChainList_tailList (by omega) ?_)
    ?_ ?_ ?_).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_
  on_goal 1 =>
    intros
    simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  all_goals
    simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq',
      List.forall_mem_cons, List.forall_mem_append, forall_mem_head?_stepRun_append,
      forall_mem_tail_stepRun_append, forall_mem_stepRun, forall_mem_tailList,
      forall_mem_head?_tailList, forall_mem_tail_tailList]
  all_goals and_intros
  all_goals intros
  all_goals and_intros
  all_goals intros
  all_goals and_intros
  all_goals intros
  all_goals simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
    (try split_ifs) <;> first | omega | contradiction

/-- Its norms and entries at `0`. -/
theorem decoration_triangleBasis (a c : ℕ) :
    decoration (triangleBasis (a + 4 + c) a c) =
      ((a : ℤ) + 3, 1) :: (2, 0) :: (3, -1) :: (2, 1) :: (List.replicate a (2, 0) ++
        (tailTwos 5 c).map fun y => (y, (0 : ℤ))) := by
  simp only [triangleBasis, stepRun_succ, List.cons_append,
    decoration_stepRun (n := a + 4 + c) (a := 2) (c := a) (by omega) (by omega),
    decoration_append, decoration_cons,
    decoration_tailList (n := a + 4 + c) (m := a + 5) (c := c) (z := 5) (x := seg (a + 1) (a + 5)
      - unit (a + 5)) (by omega)
      (by omega)
      (fun hc => by
        simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction)
      (fun hc => by
        simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction),
    List.cons.injEq, List.append_cancel_left_eq, Prod.mk.injEq, and_true]
  and_intros <;> simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
    (try split_ifs) <;> first | omega | contradiction

/-- The vertex basis of the family extending Lemma 7.2(5). -/
def extraBasis₁ (n a c : ℕ) : List (Fin (n + 1) → ℤ) :=
  -(unit 0 + seg 2 (a + 3) - unit (a + 3)) :: stepVec 1 ::
    -(unit 0 + unit (a + 3) - unit (a + 4)) :: (seg 0 2 - unit 2) ::
      (stepRun 3 a ++ tailList (seg (a + 2) (a + 5) - unit (a + 5)) (a + 5) c)

/-- It is a chain. -/
theorem isChainList_extraBasis₁ (a c : ℕ) : IsChainList (extraBasis₁ (a + 4 + c) a c) := by
  refine ((((isChainList_stepRun_append (by omega) (by omega) (isChainList_tailList (by omega) ?_)
    ?_ ?_ ?_).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_
  on_goal 1 =>
    intros
    simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  all_goals
    simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq',
      List.forall_mem_cons, List.forall_mem_append, forall_mem_head?_stepRun_append,
      forall_mem_tail_stepRun_append, forall_mem_stepRun, forall_mem_tailList,
      forall_mem_head?_tailList, forall_mem_tail_tailList]
  all_goals and_intros
  all_goals intros
  all_goals and_intros
  all_goals intros
  all_goals and_intros
  all_goals intros
  all_goals simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
    (try split_ifs) <;> first | omega | contradiction

/-- Its norms and entries at `0`. -/
theorem decoration_extraBasis₁ (a c : ℕ) :
    decoration (extraBasis₁ (a + 4 + c) a c) =
      ((a : ℤ) + 3, -1) :: (2, 1) :: (3, -1) :: (3, 1) :: (List.replicate a (2, 0) ++
        (tailTwos 4 c).map fun y => (y, (0 : ℤ))) := by
  simp only [extraBasis₁,
    decoration_stepRun (n := a + 4 + c) (a := 3) (c := a) (by omega) (by omega),
    decoration_append, decoration_cons,
    decoration_tailList (n := a + 4 + c) (m := a + 5) (c := c) (z := 4) (x := seg (a + 2) (a + 5)
      - unit (a + 5)) (by omega)
      (by omega)
      (fun hc => by
        simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction)
      (fun hc => by
        simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction),
    List.cons.injEq, List.append_cancel_left_eq, Prod.mk.injEq, and_true]
  and_intros <;> simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
    (try split_ifs) <;> first | omega | contradiction

/-- The vertex basis of the family extending Lemma 7.2(2). -/
def extraBasis₂ (n a c : ℕ) : List (Fin (n + 1) → ℤ) :=
  (stepRun 1 (a + 1)).map (-·) ++ -(unit (a + 1) + unit (a + 3) - unit (a + 4)) ::
    -stepVec (a + 3) :: (seg 0 (a + 2) - unit (a + 3)) ::
      tailList (seg (a + 2) (a + 5) - unit (a + 5)) (a + 5) c

/-- It is a chain. -/
theorem isChainList_extraBasis₂ (a c : ℕ) : IsChainList (extraBasis₂ (a + 4 + c) a c) := by
  refine isChainList_neg_stepRun_append le_rfl (by omega) ((((isChainList_tailList (by omega)
    ?_).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_) ?_ ?_ ?_
  on_goal 1 =>
    intros
    simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  all_goals
    simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq',
      List.forall_mem_cons, List.forall_mem_append, forall_mem_head?_stepRun_append,
      forall_mem_tail_stepRun_append, forall_mem_stepRun, forall_mem_tailList,
      forall_mem_head?_tailList, forall_mem_tail_tailList]
  all_goals and_intros
  all_goals intros
  all_goals and_intros
  all_goals intros
  all_goals and_intros
  all_goals intros
  all_goals simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
    (try split_ifs) <;> first | omega | contradiction

/-- Its norms and entries at `0`. -/
theorem decoration_extraBasis₂ (a c : ℕ) :
    decoration (extraBasis₂ (a + 4 + c) a c) =
      (2, -1) :: (List.replicate a (2, 0) ++ (3, 0) :: (2, 0) :: ((a : ℤ) + 3, 1) ::
        (tailTwos 4 c).map fun y => (y, (0 : ℤ))) := by
  simp only [extraBasis₂, stepRun_succ, List.map_cons, List.cons_append,
    decoration_neg_stepRun (n := a + 4 + c) (a := 2) (c := a) (by omega) (by omega),
      decoration_append, decoration_cons,
    decoration_tailList (n := a + 4 + c) (m := a + 5) (c := c) (z := 4) (x := seg (a + 2) (a + 5)
      - unit (a + 5)) (by omega)
      (by omega)
      (fun hc => by
        simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction)
      (fun hc => by
        simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction),
    List.cons.injEq, List.append_cancel_left_eq, Prod.mk.injEq, and_true]
  and_intros <;> simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
    (try split_ifs) <;> first | omega | contradiction

/-- **Proposition 7.5(3): a Berge basis.** -/
theorem HasOneGap.hasBergeBasis_of_isTriangleShape (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i)
    (hS : IsTriangleShape low g k j n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hk, hj, hg, hgn, hbelow, l0, l1, l2, hsmall⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  obtain rfl : k = a + 1 := by omega
  obtain rfl : j = a + 3 := by omega
  obtain rfl : g = a + 4 := by omega
  obtain ⟨c, rfl⟩ : ∃ c, n = a + 4 + c := ⟨n - (a + 4), by omega⟩
  simp only [Nat.add_assoc, Nat.reduceAdd] at l1 l2
  have hrun : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i := fun i h1 h2 =>
    hG.stdVec_eq_stepVec hnt h1 (by omega) (by omega) (hbelow i h1 (by omega))
  have e0 : stdVec σ (a + 2) = seg 0 (a + 2) - unit (a + 2) := by
    rw [hG.stdVec_eq hnt (by omega) (by omega) (by omega), l0]
  have e1 : stdVec σ (a + 3) = stepVec (a + 3) :=
    hG.stdVec_eq_stepVec hnt (by omega) (by omega) (by omega) (by omega)
  have e3 : stdVec σ (a + 4) = unit (a + 1) + unit (a + 3) - unit (a + 4) := by
    rw [hG.stdVec_gap hnt, seg_self_succ]
  have e5 : stdVec σ (a + 5) = seg (a + 1) (a + 5) - unit (a + 5) := by
    rw [hG.stdVec_eq hnt (by omega) (by omega) (by omega), show low (a + 5) = a + 1 by omega]
  have hX : (unit 0 + unit (a + 2) - unit (a + 4) : Fin (a + 4 + c + 1) → ℤ) =
      stdVec σ (a + 4) + (unit 0 - unit (a + 1)) + stdVec σ (a + 3) := by
    rw [e3, e1, stepVec, show a + 3 - 1 = a + 2 by omega]
    abel
  refine HasBergeBasis.of_decoration h (isChainList_triangleBasis a c)
    (decoration_triangleBasis a c) ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    and_intros
    all_goals first
      | omega
      | exact fun x hx => two_le_of_mem_tailTwos (by norm_num) hx
      | simp
  · have hstd : ∀ i, 1 ≤ i → i ≤ a + 4 + c → stdVec σ i ∈
        Submodule.span ℤ {y | ∃ i, 1 ≤ i ∧ i ≤ a + 4 + c ∧ y = stdVec σ i} :=
      fun i h1 h2 => Submodule.subset_span ⟨i, h1, h2, rfl⟩
    simp only [triangleBasis, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      forall_mem_neg_stepRun, neg_mem_iff]
    exact ⟨e0 ▸ hstd _ (by omega) (by omega), e1 ▸ hstd _ (by omega) (by omega),
      hX ▸ Submodule.add_mem _ (Submodule.add_mem _ (hstd _ (by omega) (by omega))
        (unit_sub_unit_mem (Nat.zero_le _) fun i h1 h2 => hrun i h1 h2 ▸ hstd i h1 (by omega)))
          (hstd _ (by omega) (by omega)),
      fun i h1 h2 => hrun i h1 (by omega) ▸ hstd i h1 (by omega),
      e5 ▸ hG.tailList_mem hnt (by omega) hsmall (by omega) hstd⟩
  · intro i h1 h2
    have hmem : ∀ y ∈ triangleBasis (a + 4 + c) a c,
        y ∈ Submodule.span ℤ {y | y ∈ triangleBasis (a + 4 + c) a c} := fun y hy =>
      Submodule.subset_span hy
    simp only [triangleBasis, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      forall_mem_neg_stepRun, neg_mem_iff] at hmem ⊢
    obtain ⟨m1, m2, m3, m4, m5⟩ := hmem
    rcases (show i ≤ a + 1 ∨ i = a + 2 ∨ i = a + 3 ∨ i = a + 4 ∨ a + 5 ≤ i by omega) with
      e | rfl | rfl | rfl | e
    · rw [hrun i h1 e]; exact m4 i h1 (by omega)
    · rwa [e0]
    · rwa [e1]
    · rw [show stdVec σ (a + 4) = unit 0 + unit (a + 2) - unit (a + 4) - stdVec σ (a + 3) -
          (unit 0 - unit (a + 1)) by rw [hX]; abel, e1]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ m3 m2)
        (unit_sub_unit_mem (Nat.zero_le _) fun i h1 h2 => m4 i h1 (by omega))
    · exact hG.stdVec_mem_of_tailList (c := c) hnt (Nat.lt_succ_self _) hsmall (by omega)
        (e5 ▸ m5) e h2
  · refine Or.inl ?_
    convert isBergeParameter_gappy_triangle a c using 2
    · simp [Function.comp_def, List.replicate_succ]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero]
      try ring

/-- **The family extending Lemma 7.2(5): a Berge basis.** -/
theorem HasOneGap.hasBergeBasis_of_isExtraShape₁ (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i)
    (hS : IsExtraShape₁ low g k j n) : HasBergeBasis σ := by
  obtain ⟨hk, hg, hgn, l1, l2, hlow, l3, l5, hsmall⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 3 := ⟨j - 3, by have := hG.2.2.1; omega⟩
  obtain rfl : g = a + 4 := by omega
  obtain ⟨c, rfl⟩ : ∃ c, n = a + 4 + c := ⟨n - (a + 4), by omega⟩
  subst hk
  simp only [Nat.add_assoc, Nat.reduceAdd] at l5
  have hrun : ∀ i, 3 ≤ i → i ≤ a + 2 → stdVec σ i = stepVec i := fun i h1 h2 =>
    hG.stdVec_eq_stepVec hnt (by omega) (by omega) (by omega) (hlow i h1 (by omega))
  have e1 : stdVec σ 1 = stepVec 1 :=
    hG.stdVec_eq_stepVec hnt le_rfl (by omega) (by omega) (by omega)
  have e2 : stdVec σ 2 = seg 0 2 - unit 2 := by
    rw [hG.stdVec_eq hnt (by omega) (by omega) (by omega), l2]
  have e3 : (unit 0 + seg 2 (a + 3) - unit (a + 3) : Fin (a + 4 + c + 1) → ℤ) =
      stdVec σ (a + 3) + stdVec σ 1 := by
    rw [hG.stdVec_eq hnt (by omega) (by omega) (by omega), l3, e1]
    funext i
    simp only [stepVec, Pi.add_apply, Pi.sub_apply, seg_apply, unit_apply]
    split_ifs <;> omega
  have e4 : (unit 0 + unit (a + 3) - unit (a + 4) : Fin (a + 4 + c + 1) → ℤ) =
      stdVec σ (a + 4) + stdVec σ 1 := by
    rw [hG.stdVec_gap hnt, seg_self_succ, e1, stepVec]
    abel
  have e5 : stdVec σ (a + 5) = seg (a + 2) (a + 5) - unit (a + 5) := by
    rw [hG.stdVec_eq hnt (by omega) (by omega) (by omega), show low (a + 5) = a + 2 by omega]
  refine HasBergeBasis.of_decoration h (isChainList_extraBasis₁ a c)
    (decoration_extraBasis₁ a c) ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    and_intros
    all_goals first
      | omega
      | exact fun x hx => two_le_of_mem_tailTwos (by norm_num) hx
      | simp
  · have hstd : ∀ i, 1 ≤ i → i ≤ a + 4 + c → stdVec σ i ∈
        Submodule.span ℤ {y | ∃ i, 1 ≤ i ∧ i ≤ a + 4 + c ∧ y = stdVec σ i} :=
      fun i h1 h2 => Submodule.subset_span ⟨i, h1, h2, rfl⟩
    simp only [extraBasis₁, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      forall_mem_neg_stepRun, neg_mem_iff]
    exact ⟨e3 ▸ Submodule.add_mem _ (hstd _ (by omega) (by omega)) (hstd _ le_rfl (by omega)),
      e1 ▸ hstd _ le_rfl (by omega),
      e4 ▸ Submodule.add_mem _ (hstd _ (by omega) (by omega)) (hstd _ le_rfl (by omega)),
      e2 ▸ hstd _ (by omega) (by omega),
      fun i h1 h2 => hrun i h1 (by omega) ▸ hstd i (by omega) (by omega),
      e5 ▸ hG.tailList_mem hnt (by omega) hsmall (by omega) hstd⟩
  · intro i h1 h2
    have hmem : ∀ y ∈ extraBasis₁ (a + 4 + c) a c,
        y ∈ Submodule.span ℤ {y | y ∈ extraBasis₁ (a + 4 + c) a c} := fun y hy =>
      Submodule.subset_span hy
    simp only [extraBasis₁, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      forall_mem_neg_stepRun, neg_mem_iff] at hmem ⊢
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hmem
    rcases (show i = 1 ∨ i = 2 ∨ (3 ≤ i ∧ i ≤ a + 2) ∨ i = a + 3 ∨ i = a + 4 ∨ a + 5 ≤ i by omega)
      with rfl | rfl | e | rfl | rfl | e
    · rwa [e1]
    · rwa [e2]
    · rw [hrun i e.1 e.2]; exact m5 i e.1 (by omega)
    · rw [eq_sub_of_add_eq e3.symm, e1]
      exact Submodule.sub_mem _ m1 m2
    · rw [eq_sub_of_add_eq e4.symm, e1]
      exact Submodule.sub_mem _ m3 m2
    · exact hG.stdVec_mem_of_tailList (c := c) hnt (Nat.lt_succ_self _) hsmall (by omega)
        (e5 ▸ m6) e h2
  · refine Or.inl ?_
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    convert isBergeParameter_gappy_extra_fst a d using 2
    · simp [Function.comp_def]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero]
      try ring

/-- **The family extending Lemma 7.2(2): a Berge basis.** -/
theorem HasOneGap.hasBergeBasis_of_isExtraShape₂ (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i)
    (hS : IsExtraShape₂ low g k j n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hk, hj, hg, hgn, hbelow, l0, l1, l2, hsmall⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  obtain rfl : k = a + 1 := by omega
  obtain rfl : j = a + 3 := by omega
  obtain rfl : g = a + 4 := by omega
  obtain ⟨c, rfl⟩ : ∃ c, n = a + 4 + c := ⟨n - (a + 4), by omega⟩
  simp only [Nat.add_assoc, Nat.reduceAdd] at l1 l2
  have hrun : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i := fun i h1 h2 =>
    hG.stdVec_eq_stepVec hnt h1 (by omega) (by omega) (hbelow i h1 (by omega))
  have e0 : stdVec σ (a + 2) = seg 0 (a + 2) - unit (a + 2) := by
    rw [hG.stdVec_eq hnt (by omega) (by omega) (by omega), l0]
  have e1 : stdVec σ (a + 3) = stepVec (a + 3) :=
    hG.stdVec_eq_stepVec hnt (by omega) (by omega) (by omega) (by omega)
  have e3 : stdVec σ (a + 4) = unit (a + 1) + unit (a + 3) - unit (a + 4) := by
    rw [hG.stdVec_gap hnt, seg_self_succ]
  have e5 : stdVec σ (a + 5) = seg (a + 2) (a + 5) - unit (a + 5) := by
    rw [hG.stdVec_eq hnt (by omega) (by omega) (by omega), show low (a + 5) = a + 2 by omega]
  have eZ : (seg 0 (a + 2) - unit (a + 3) : Fin (a + 4 + c + 1) → ℤ) =
      stdVec σ (a + 2) + stdVec σ (a + 3) := by
    rw [e0, e1, stepVec, show a + 3 - 1 = a + 2 by omega]
    abel
  refine HasBergeBasis.of_decoration h (isChainList_extraBasis₂ a c)
    (decoration_extraBasis₂ a c) ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    and_intros
    all_goals first
      | omega
      | exact fun x hx => two_le_of_mem_tailTwos (by norm_num) hx
      | simp
  · have hstd : ∀ i, 1 ≤ i → i ≤ a + 4 + c → stdVec σ i ∈
        Submodule.span ℤ {y | ∃ i, 1 ≤ i ∧ i ≤ a + 4 + c ∧ y = stdVec σ i} :=
      fun i h1 h2 => Submodule.subset_span ⟨i, h1, h2, rfl⟩
    simp only [extraBasis₂, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      forall_mem_neg_stepRun, neg_mem_iff]
    exact ⟨fun i h1 h2 => hrun i h1 (by omega) ▸ hstd i h1 (by omega),
      e3 ▸ hstd _ (by omega) (by omega), e1 ▸ hstd _ (by omega) (by omega),
      eZ ▸ Submodule.add_mem _ (hstd _ (by omega) (by omega)) (hstd _ (by omega) (by omega)),
      e5 ▸ hG.tailList_mem hnt (by omega) hsmall (by omega) hstd⟩
  · intro i h1 h2
    have hmem : ∀ y ∈ extraBasis₂ (a + 4 + c) a c,
        y ∈ Submodule.span ℤ {y | y ∈ extraBasis₂ (a + 4 + c) a c} := fun y hy =>
      Submodule.subset_span hy
    simp only [extraBasis₂, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      forall_mem_neg_stepRun, neg_mem_iff] at hmem ⊢
    obtain ⟨m1, m2, m3, m4, m5⟩ := hmem
    rcases (show i ≤ a + 1 ∨ i = a + 2 ∨ i = a + 3 ∨ i = a + 4 ∨ a + 5 ≤ i by omega) with
      e | rfl | rfl | rfl | e
    · rw [hrun i h1 e]; exact m1 i h1 (by omega)
    · rw [eq_sub_of_add_eq eZ.symm, e1]
      exact Submodule.sub_mem _ m4 m3
    · rwa [e1]
    · rwa [e3]
    · exact hG.stdVec_mem_of_tailList (c := c) hnt (Nat.lt_succ_self _) hsmall (by omega)
        (e5 ▸ m5) e h2
  · refine Or.inl ?_
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    convert isBergeParameter_gappy_extra_snd a d using 2
    · simp [Function.comp_def, List.replicate_succ]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ]
      try ring

end Greene.Gappy
