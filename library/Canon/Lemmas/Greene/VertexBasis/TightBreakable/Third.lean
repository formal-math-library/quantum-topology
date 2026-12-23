/-
Vertex bases for the families of Proposition 8.8.
-/
import Canon.Lemmas.Greene.BergeList.TightFamilies
import Canon.Lemmas.Greene.VertexBasis.TightBreakable.Basic

/-!
# The families of Proposition 8.8

Their vertex bases and their parameters, of types III and IV.  A family is given by the standard
vectors; the last vector of norm at least three may be absent, and then the tail is empty.
-/

namespace Greene

open Finset Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

set_option maxHeartbeats 1600000 in
/-- **Proposition 8.8(1): a Berge basis**, with `t = a + 2` and `m = t + b + 4`. -/
theorem hasBergeBasis_of_tight_third_fst (h : IsChangemaker σ) {a b c : ℕ} (hn : n = a + b + 5 + c)
    (hlow : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i)
    (et : stdVec σ (a + 2) = unit 0 + seg 0 (a + 2) - unit (a + 2))
    (e3 : stdVec σ (a + 3) = stepVec (a + 3))
    (e4 : stdVec σ (a + 4) = unit (a + 3) + seg 0 (a + 2) - unit (a + 4))
    (e5 : stdVec σ (a + 5) = unit (a + 1) + seg (a + 4) (a + 5) - unit (a + 5))
    (hhigh : ∀ i, a + 6 ≤ i → i ≤ n → i ≠ a + b + 6 → stdVec σ i = stepVec i)
    (em : 0 < c → stdVec σ (a + b + 6) = seg (a + 3) (a + b + 6) - unit (a + b + 6)) :
    HasBergeBasis σ := by
  let X : Fin (n + 1) → ℤ := unit (a + b + 5) - unit (a + 2) - unit (a + 3)
  let x : Fin (n + 1) → ℤ := seg (a + 3) (a + b + 6) - unit (a + b + 6)
  let xs : List (Fin (n + 1) → ℤ) :=
    stepVec 1 :: (stepRun 2 a ++ (unit (a + 1) + seg (a + 4) (a + 5) - unit (a + 5)) ::
      (stepRun (a + 6) b ++ X :: (unit (a + 3) + seg 0 (a + 2) - unit (a + 4)) ::
        stepVec (a + 3) :: tailList x (a + b + 6) c))
  have hX : X = stdVec σ (a + 2) - (unit 0 - unit (a + 1)) - stdVec σ (a + 4) - stdVec σ (a + 5) -
      (unit (a + 5) - unit (a + b + 5)) := by
    rw [et, e4, e5, seg_self_succ]
    simp only [X]
    abel
  refine HasBergeBasis.of_decoration h (xs := xs)
    (d := ((2 : ℤ), (1 : ℤ)) :: (List.replicate a (2, 0) ++ (3, 0) :: (List.replicate b (2, 0) ++
      (3, 0) :: ((a : ℤ) + 4, 1) :: (2, 0) ::
        (tailTwos ((b : ℤ) + 4) c).map fun y => (y, (0 : ℤ)))))
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [xs]
    refine (isChainList_stepRun_append (by omega) (by omega)
      ((isChainList_stepRun_append (by omega) (by omega)
        ((((isChainList_tailList (by omega) ?_).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_) ?_ ?_ ?_).cons
          ?_ ?_) ?_ ?_ ?_).cons ?_ ?_
    on_goal 1 =>
      intros
      simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction
    all_goals
      simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq', List.map_cons,
        List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
        forall_mem_head?_stepRun_append, forall_mem_tail_stepRun_append, forall_mem_stepRun,
        forall_mem_tailList, forall_mem_head?_tailList, forall_mem_tail_tailList]
    all_goals and_intros
    all_goals intros
    all_goals and_intros
    all_goals intros
    all_goals and_intros
    all_goals intros
    all_goals (simp (disch := omega) only [X, x, segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [xs, decoration_cons, decoration_append, decoration_reverse, decoration_map_neg,
      List.map_cons, List.map_append,
      decoration_stepRun (n := n) (a := 2) (c := a) (by omega) (by omega),
      decoration_stepRun (n := n) (a := a + 6) (c := b) (by omega) (by omega),
      decoration_tailList (n := n) (m := a + b + 6) (c := c) (z := (b : ℤ) + 4) (x := x)
        (by omega) (by omega)
        (fun hb => by
          simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction)
        (fun hb => by
          simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction),
      List.reverse_replicate, List.map_replicate, List.map_map, Function.comp_def, neg_zero,
      List.cons.injEq, List.append_cancel_left_eq, Prod.mk.injEq, and_true]
    and_intros <;> (simp (disch := omega) only [X, segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    and_intros
    all_goals first
      | omega
      | exact fun y hy => two_le_of_mem_tailTwos (by omega) hy
      | simp
  · have hstd : ∀ j, 1 ≤ j → j ≤ n → stdVec σ j ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun j h1 h2 =>
      Submodule.subset_span ⟨j, h1, h2, rfl⟩
    have hlo : ∀ i, 1 ≤ i → i ≤ a + 1 → stepVec i ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun i h1 h2 =>
      hlow i h1 h2 ▸ hstd i h1 (by omega)
    have hrun : ∀ i, a + 6 ≤ i → i ≤ n → i ≠ a + b + 6 → stepVec i ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun i h1 h2 h3 =>
      hhigh i h1 h2 h3 ▸ hstd i (by omega) h2
    have hxm : 0 < c →
        x ∈ Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun hb => by
      rw [← show stdVec σ (a + b + 6) = x from em hb]
      exact hstd _ (by omega) (by omega)
    simp only [xs, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
      List.mem_reverse, neg_mem_iff, forall_mem_stepRun, forall_mem_tailList]
    refine ⟨hlo 1 le_rfl (by omega), fun i h1 h2 => hlo i (by omega) (by omega),
      e5 ▸ hstd _ (by omega) (by omega),
      fun i h1 h2 => hrun i h1 (by omega) (by omega), ?_, e4 ▸ hstd _ (by omega) (by omega),
      e3 ▸ hstd _ (by omega) (by omega),
      hxm,
      fun i h1 h2 => hrun i (by omega) (by omega) (by omega)⟩
    rw [hX]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (hstd _ (by omega) (by omega)) (unit_sub_unit_mem (Nat.zero_le _) fun i h1 h2 => hlo i h1 h2))
      (hstd _ (by omega) (by omega))) (hstd _ (by omega) (by omega)))
      (unit_sub_unit_mem (by omega) fun i h1 h2 => hrun i h1 (by omega) (by omega))
  · intro j h1 h2
    have hg : ∀ z ∈ xs, z ∈ Submodule.span ℤ {z | z ∈ xs} :=
      fun z hz => Submodule.subset_span hz
    simp only [xs, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
      List.mem_reverse, neg_mem_iff, forall_mem_stepRun, forall_mem_tailList] at hg
    obtain ⟨hone, hlo, h5, hrun, hXm, h4, h3, hx, htl⟩ := hg
    have hsum : (unit 0 - unit (a + 1) : Fin (n + 1) → ℤ) ∈ Submodule.span ℤ {z | z ∈ xs} :=
      unit_sub_unit_mem (Nat.zero_le _) fun i h1 h2 => by
        rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | h2i
        exacts [hone, hlo i h2i (by omega)]
    rcases (show (1 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 ∨ j = a + 3 ∨ j = a + 4 ∨ j = a + 5 ∨
      (a + 6 ≤ j ∧ j < a + b + 6) ∨ j = a + b + 6 ∨ a + b + 6 < j by omega) with
      hj | rfl | rfl | rfl | rfl | hj | rfl | hj
    · rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | h2j
      · exact hlow 1 le_rfl (by omega) ▸ hone
      · exact hlow j hj.1 hj.2 ▸ hlo j h2j (by omega)
    · rw [show stdVec σ (a + 2) = X + (unit 0 - unit (a + 1)) + stdVec σ (a + 4) +
        stdVec σ (a + 5) + (unit (a + 5) - unit (a + b + 5)) by rw [hX]; abel, e4, e5]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hXm
        hsum) h4) h5) (unit_sub_unit_mem (by omega) fun i h1 h2 => hrun i h1 (by omega))
    · exact e3 ▸ h3
    · exact e4 ▸ h4
    · exact e5 ▸ h5
    · exact hhigh j hj.1 h2 (by omega) ▸ hrun j hj.1 (by omega)
    · exact (em (by omega)) ▸ hx (by omega)
    · exact hhigh j (by omega) h2 (by omega) ▸ htl j hj (by omega)
  · refine Or.inl ?_
    convert isBergeParameter_tight_third_fst a b c using 2
    · simp [Function.comp_def, List.replicate_succ]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ]

set_option maxHeartbeats 1600000 in
/-- **Proposition 8.8(2): a Berge basis**, with `t = a + 2` and `m = t + b + 4`. -/
theorem hasBergeBasis_of_tight_third_snd (h : IsChangemaker σ) {a b c : ℕ} (hn : n = a + b + 5 + c)
    (hlow : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i)
    (et : stdVec σ (a + 2) = unit 0 + seg 0 (a + 2) - unit (a + 2))
    (e3 : stdVec σ (a + 3) = (seg (a + 1) (a + 3) - unit (a + 3)))
    (e4 : stdVec σ (a + 4) = unit (a + 3) + seg 0 (a + 2) - unit (a + 4))
    (e5 : stdVec σ (a + 5) = unit (a + 1) + seg (a + 4) (a + 5) - unit (a + 5))
    (hhigh : ∀ i, a + 6 ≤ i → i ≤ n → i ≠ a + b + 6 → stdVec σ i = stepVec i)
    (em : 0 < c → stdVec σ (a + b + 6) = seg (a + 3) (a + b + 6) - unit (a + b + 6)) :
    HasBergeBasis σ := by
  let X : Fin (n + 1) → ℤ := unit (a + b + 5) - unit (a + 2) - unit (a + 3)
  let x : Fin (n + 1) → ℤ := seg (a + 3) (a + b + 6) - unit (a + b + 6)
  let xs : List (Fin (n + 1) → ℤ) :=
    (unit (a + 3) + seg 0 (a + 2) - unit (a + 4)) :: X ::
      ((stepRun (a + 6) b).reverse ++ (unit 0 + unit (a + 4) - unit (a + 5)) ::
      (stepVec 1 :: (stepRun 2 a ++ (seg (a + 1) (a + 3) - unit (a + 3)) ::
        tailList x (a + b + 6) c)).map (-·))
  have hX : X = stdVec σ (a + 2) - (unit 0 - unit (a + 1)) - stdVec σ (a + 4) - stdVec σ (a + 5) -
      (unit (a + 5) - unit (a + b + 5)) := by
    rw [et, e4, e5, seg_self_succ]
    simp only [X]
    abel
  refine HasBergeBasis.of_decoration h (xs := xs)
    (d := ((a : ℤ) + 4, (1 : ℤ)) :: (3, 0) :: (List.replicate b (2, 0) ++ (3, 1) :: (2, -1) ::
      (List.replicate a (2, 0) ++ (3, 0) :: (tailTwos ((b : ℤ) + 4) c).map fun y => (y, (0 : ℤ)))))
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [xs]
    refine ((isChainList_reverse_stepRun_append (by omega) (by omega)
      ((((isChainList_stepRun_append (by omega) (by omega)
        ((isChainList_tailList (by omega) ?_).cons ?_ ?_) ?_ ?_ ?_).cons ?_ ?_).map_neg).cons
          ?_ ?_) ?_ ?_ ?_).cons ?_ ?_).cons ?_ ?_
    on_goal 1 =>
      intros
      simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction
    all_goals
      simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq', List.map_cons,
        List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.mem_reverse,
        forall_mem_head?_reverse_stepRun_append, forall_mem_tail_reverse_stepRun_append,
        forall_mem_head?_stepRun_append, forall_mem_tail_stepRun_append, forall_mem_stepRun,
        forall_mem_tailList, forall_mem_head?_tailList, forall_mem_tail_tailList]
    all_goals and_intros
    all_goals intros
    all_goals and_intros
    all_goals intros
    all_goals and_intros
    all_goals intros
    all_goals (simp (disch := omega) only [X, x, segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [xs, decoration_cons, decoration_append, decoration_reverse, decoration_map_neg,
      List.map_cons, List.map_append,
      decoration_stepRun (n := n) (a := 2) (c := a) (by omega) (by omega),
      decoration_stepRun (n := n) (a := a + 6) (c := b) (by omega) (by omega),
      decoration_tailList (n := n) (m := a + b + 6) (c := c) (z := (b : ℤ) + 4) (x := x)
        (by omega) (by omega)
        (fun hb => by
          simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction)
        (fun hb => by
          simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction),
      List.reverse_replicate, List.map_replicate, List.map_map, Function.comp_def, neg_zero,
      List.cons.injEq, List.append_cancel_left_eq, Prod.mk.injEq, and_true]
    and_intros <;> (simp (disch := omega) only [X, segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    and_intros
    all_goals first
      | omega
      | exact fun y hy => two_le_of_mem_tailTwos (by omega) hy
      | simp
  · have hstd : ∀ j, 1 ≤ j → j ≤ n → stdVec σ j ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun j h1 h2 =>
      Submodule.subset_span ⟨j, h1, h2, rfl⟩
    have hlo : ∀ i, 1 ≤ i → i ≤ a + 1 → stepVec i ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun i h1 h2 =>
      hlow i h1 h2 ▸ hstd i h1 (by omega)
    have hrun : ∀ i, a + 6 ≤ i → i ≤ n → i ≠ a + b + 6 → stepVec i ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun i h1 h2 h3 =>
      hhigh i h1 h2 h3 ▸ hstd i (by omega) h2
    have hxm : 0 < c →
        x ∈ Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun hb => by
      rw [← show stdVec σ (a + b + 6) = x from em hb]
      exact hstd _ (by omega) (by omega)
    simp only [xs, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
      List.mem_reverse, neg_mem_iff, forall_mem_stepRun, forall_mem_tailList]
    refine ⟨e4 ▸ hstd _ (by omega) (by omega), ?_, fun i h1 h2 => hrun i h1 (by omega) (by omega),
      ?_,
      hlo 1 le_rfl (by omega), fun i h1 h2 => hlo i (by omega) (by omega),
        e3 ▸ hstd _ (by omega) (by omega),
      hxm,
      fun i h1 h2 => hrun i (by omega) (by omega) (by omega)⟩
    swap
    · rw [show (unit 0 + unit (a + 4) - unit (a + 5)) = stdVec σ (a + 5) + (unit 0 -
        unit (a + 1)) by
        rw [e5, seg_self_succ]; abel]
      exact Submodule.add_mem _ (hstd _ (by omega) (by omega))
        (unit_sub_unit_mem (Nat.zero_le _) fun i h1 h2 => hlo i h1 h2)
    rw [hX]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (hstd _ (by omega) (by omega)) (unit_sub_unit_mem (Nat.zero_le _) fun i h1 h2 => hlo i h1 h2))
      (hstd _ (by omega) (by omega))) (hstd _ (by omega) (by omega)))
      (unit_sub_unit_mem (by omega) fun i h1 h2 => hrun i h1 (by omega) (by omega))
  · intro j h1 h2
    have hg : ∀ z ∈ xs, z ∈ Submodule.span ℤ {z | z ∈ xs} :=
      fun z hz => Submodule.subset_span hz
    simp only [xs, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
      List.mem_reverse, neg_mem_iff, forall_mem_stepRun, forall_mem_tailList] at hg
    obtain ⟨h4, hXm, hrun, hW, hone, hlo, h3, hx, htl⟩ := hg
    have hsum : (unit 0 - unit (a + 1) : Fin (n + 1) → ℤ) ∈ Submodule.span ℤ {z | z ∈ xs} :=
      unit_sub_unit_mem (Nat.zero_le _) fun i h1 h2 => by
        rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | h2i
        exacts [hone, hlo i h2i (by omega)]
    have h5 : (unit (a + 1) + seg (a + 4) (a + 5) - unit (a + 5)) ∈
        Submodule.span ℤ {z | z ∈ xs} := by
      rw [show (unit (a + 1) + seg (a + 4) (a + 5) - unit (a + 5)) =
        (unit 0 + unit (a + 4) - unit (a + 5)) - (unit 0 -
          unit (a + 1)) by rw [seg_self_succ]; abel]
      exact Submodule.sub_mem _ hW hsum
    rcases (show (1 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 ∨ j = a + 3 ∨ j = a + 4 ∨ j = a + 5 ∨
      (a + 6 ≤ j ∧ j < a + b + 6) ∨ j = a + b + 6 ∨ a + b + 6 < j by omega) with
      hj | rfl | rfl | rfl | rfl | hj | rfl | hj
    · rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | h2j
      · exact hlow 1 le_rfl (by omega) ▸ hone
      · exact hlow j hj.1 hj.2 ▸ hlo j h2j (by omega)
    · rw [show stdVec σ (a + 2) = X + (unit 0 - unit (a + 1)) + stdVec σ (a + 4) +
        stdVec σ (a + 5) + (unit (a + 5) - unit (a + b + 5)) by rw [hX]; abel, e4, e5]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hXm
        hsum) h4) h5) (unit_sub_unit_mem (by omega) fun i h1 h2 => hrun i h1 (by omega))
    · exact e3 ▸ h3
    · exact e4 ▸ h4
    · exact e5 ▸ h5
    · exact hhigh j hj.1 h2 (by omega) ▸ hrun j hj.1 (by omega)
    · exact (em (by omega)) ▸ hx (by omega)
    · exact hhigh j (by omega) h2 (by omega) ▸ htl j hj (by omega)
  · refine Or.inr ?_
    convert isBergeParameter_tight_third_snd a b c using 2
    · simp [Function.comp_def, List.replicate_succ]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ]
      ring

set_option maxHeartbeats 1600000 in
/-- **Proposition 8.8(3): a Berge basis**, with `t = a + 2` and `m = t + b + 3`. -/
theorem hasBergeBasis_of_tight_third_thd (h : IsChangemaker σ) {a b c : ℕ} (hn : n = a + b + 4 + c)
    (hlow : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i)
    (et : stdVec σ (a + 2) = unit 0 + seg 0 (a + 2) - unit (a + 2))
    (e3 : stdVec σ (a + 3) = stepVec (a + 3))
    (e4 : stdVec σ (a + 4) = unit (a + 3) + seg 0 (a + 2) - unit (a + 4))
    (hhigh : ∀ i, a + 5 ≤ i → i ≤ n → i ≠ a + b + 5 → stdVec σ i = stepVec i)
    (em : 0 < c → stdVec σ (a + b + 5) = seg (a + 3) (a + b + 5) - unit (a + b + 5)) :
    HasBergeBasis σ := by
  let X : Fin (n + 1) → ℤ := unit 0 - unit (a + 2) - unit (a + 3) + unit (a + b + 4)
  let x : Fin (n + 1) → ℤ := seg (a + 3) (a + b + 5) - unit (a + b + 5)
  let xs : List (Fin (n + 1) → ℤ) :=
    (stepRun 2 a).reverse ++ stepVec 1 :: (X :: ((stepRun (a + 5) b).reverse ++
      (unit (a + 3) + seg 0 (a + 2) - unit (a + 4)) :: stepVec (a + 3) ::
        tailList x (a + b + 5) c)).map (-·)
  have hX : X = stdVec σ (a + 2) - stdVec σ (a + 4) - (unit (a + 4) - unit (a + b + 4)) := by
    rw [et, e4]
    simp only [X]
    abel
  refine HasBergeBasis.of_decoration h (xs := xs)
    (d := List.replicate a ((2 : ℤ), (0 : ℤ)) ++ (2, 1) :: (4, -1) :: (List.replicate b (2, 0) ++
      ((a : ℤ) + 4, -1) :: (2, 0) :: (tailTwos ((b : ℤ) + 3) c).map fun y => (y, (0 : ℤ))))
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [xs]
    refine isChainList_reverse_stepRun_append (by omega) (by omega)
      ((((isChainList_reverse_stepRun_append (by omega) (by omega)
        (((isChainList_tailList (by omega) ?_).cons ?_ ?_).cons ?_ ?_) ?_ ?_ ?_).cons ?_
          ?_).map_neg).cons
          ?_ ?_) ?_ ?_ ?_
    on_goal 1 =>
      intros
      simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction
    all_goals
      simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq', List.map_cons,
        List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.mem_reverse,
        forall_mem_head?_reverse_stepRun_append, forall_mem_tail_reverse_stepRun_append,
        forall_mem_stepRun, forall_mem_tailList, forall_mem_head?_tailList,
        forall_mem_tail_tailList]
    all_goals and_intros
    all_goals intros
    all_goals and_intros
    all_goals intros
    all_goals and_intros
    all_goals intros
    all_goals (simp (disch := omega) only [X, x, segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [xs, decoration_cons, decoration_append, decoration_reverse, decoration_map_neg,
      List.map_cons, List.map_append,
      decoration_stepRun (n := n) (a := 2) (c := a) (by omega) (by omega),
      decoration_stepRun (n := n) (a := a + 5) (c := b) (by omega) (by omega),
      decoration_tailList (n := n) (m := a + b + 5) (c := c) (z := (b : ℤ) + 3) (x := x)
        (by omega) (by omega)
        (fun hb => by
          simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction)
        (fun hb => by
          simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction),
      List.reverse_replicate, List.map_replicate, List.map_map, Function.comp_def, neg_zero,
      List.cons.injEq, List.append_cancel_left_eq, Prod.mk.injEq, and_true]
    and_intros <;> (simp (disch := omega) only [X, segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    and_intros
    all_goals first
      | omega
      | exact fun y hy => two_le_of_mem_tailTwos (by omega) hy
      | simp
  · have hstd : ∀ j, 1 ≤ j → j ≤ n → stdVec σ j ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun j h1 h2 =>
      Submodule.subset_span ⟨j, h1, h2, rfl⟩
    have hlo : ∀ i, 1 ≤ i → i ≤ a + 1 → stepVec i ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun i h1 h2 =>
      hlow i h1 h2 ▸ hstd i h1 (by omega)
    have hrun : ∀ i, a + 5 ≤ i → i ≤ n → i ≠ a + b + 5 → stepVec i ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun i h1 h2 h3 =>
      hhigh i h1 h2 h3 ▸ hstd i (by omega) h2
    have hxm : 0 < c →
        x ∈ Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun hb => by
      rw [← show stdVec σ (a + b + 5) = x from em hb]
      exact hstd _ (by omega) (by omega)
    simp only [xs, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
      List.mem_reverse, neg_mem_iff, forall_mem_stepRun, forall_mem_tailList]
    refine ⟨fun i h1 h2 => hlo i (by omega) (by omega), hlo 1 le_rfl (by omega), ?_,
      fun i h1 h2 => hrun i h1 (by omega) (by omega),
      e4 ▸ hstd _ (by omega) (by omega), e3 ▸ hstd _ (by omega) (by omega),
      hxm,
      fun i h1 h2 => hrun i (by omega) (by omega) (by omega)⟩
    rw [hX]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (hstd _ (by omega) (by omega))
      (hstd _ (by omega) (by omega)))
      (unit_sub_unit_mem (by omega) fun i h1 h2 => hrun i h1 (by omega) (by omega))
  · intro j h1 h2
    have hg : ∀ z ∈ xs, z ∈ Submodule.span ℤ {z | z ∈ xs} :=
      fun z hz => Submodule.subset_span hz
    simp only [xs, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
      List.mem_reverse, neg_mem_iff, forall_mem_stepRun, forall_mem_tailList] at hg
    obtain ⟨hlo, hone, hXm, hrun, h4, h3, hx, htl⟩ := hg
    rcases (show (1 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 ∨ j = a + 3 ∨ j = a + 4 ∨
      (a + 5 ≤ j ∧ j < a + b + 5) ∨ j = a + b + 5 ∨ a + b + 5 < j by omega) with
      hj | rfl | rfl | rfl | hj | rfl | hj
    · rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | h2j
      · exact hlow 1 le_rfl (by omega) ▸ hone
      · exact hlow j hj.1 hj.2 ▸ hlo j h2j (by omega)
    · rw [show stdVec σ (a + 2) = X + stdVec σ (a + 4) + (unit (a + 4) - unit (a + b + 4)) by
        rw [hX]; abel, e4]
      exact Submodule.add_mem _ (Submodule.add_mem _ hXm h4)
        (unit_sub_unit_mem (by omega) fun i h1 h2 => hrun i h1 (by omega))
    · exact e3 ▸ h3
    · exact e4 ▸ h4
    · exact hhigh j hj.1 h2 (by omega) ▸ hrun j hj.1 (by omega)
    · exact (em (by omega)) ▸ hx (by omega)
    · exact hhigh j (by omega) h2 (by omega) ▸ htl j hj (by omega)
  · refine Or.inr ?_
    convert isBergeParameter_tight_third_thd a b c using 2
    · simp [Function.comp_def, List.replicate_succ', List.append_assoc]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ',
        List.append_assoc]
      ring

set_option maxHeartbeats 1600000 in
/-- **Proposition 8.8(4): a Berge basis**, with `t = a + 2` and `m = t + b + 3`. -/
theorem hasBergeBasis_of_tight_third_fourth (h : IsChangemaker σ) {a b c : ℕ} (hn : n = a + b +
  4 + c)
    (hlow : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i)
    (et : stdVec σ (a + 2) = unit 0 + seg 0 (a + 2) - unit (a + 2))
    (e3 : stdVec σ (a + 3) = (seg (a + 1) (a + 3) - unit (a + 3)))
    (e4 : stdVec σ (a + 4) = unit (a + 3) + seg 0 (a + 2) - unit (a + 4))
    (hhigh : ∀ i, a + 5 ≤ i → i ≤ n → i ≠ a + b + 5 → stdVec σ i = stepVec i)
    (em : 0 < c → stdVec σ (a + b + 5) = seg (a + 3) (a + b + 5) - unit (a + b + 5)) :
    HasBergeBasis σ := by
  let X : Fin (n + 1) → ℤ := unit 0 - unit (a + 2) - unit (a + 3) + unit (a + b + 4)
  let x : Fin (n + 1) → ℤ := seg (a + 3) (a + b + 5) - unit (a + b + 5)
  let xs : List (Fin (n + 1) → ℤ) :=
    (unit (a + 3) + seg 0 (a + 2) - unit (a + 4)) :: (stepRun (a + 5) b ++
      X :: (stepVec 1 :: (stepRun 2 a ++ (seg (a + 1) (a + 3) - unit (a + 3)) ::
        tailList x (a + b + 5) c)).map (-·))
  have hX : X = stdVec σ (a + 2) - stdVec σ (a + 4) - (unit (a + 4) - unit (a + b + 4)) := by
    rw [et, e4]
    simp only [X]
    abel
  refine HasBergeBasis.of_decoration h (xs := xs)
    (d := ((a : ℤ) + 4, (1 : ℤ)) :: (List.replicate b (2, 0) ++ (4, 1) :: (2, -1) ::
      (List.replicate a (2, 0) ++ (3, 0) :: (tailTwos ((b : ℤ) + 3) c).map fun y => (y, (0 : ℤ)))))
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [xs]
    refine (isChainList_stepRun_append (by omega) (by omega)
      ((((isChainList_stepRun_append (by omega) (by omega)
        ((isChainList_tailList (by omega) ?_).cons ?_ ?_) ?_ ?_ ?_).cons ?_ ?_).map_neg).cons ?_ ?_)
      ?_ ?_ ?_).cons ?_ ?_
    on_goal 1 =>
      intros
      simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction
    all_goals
      simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq', List.map_cons,
        List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
        forall_mem_head?_stepRun_append, forall_mem_tail_stepRun_append, forall_mem_stepRun,
        forall_mem_tailList, forall_mem_head?_tailList, forall_mem_tail_tailList]
    all_goals and_intros
    all_goals intros
    all_goals and_intros
    all_goals intros
    all_goals and_intros
    all_goals intros
    all_goals (simp (disch := omega) only [X, x, segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [xs, decoration_cons, decoration_append, decoration_reverse, decoration_map_neg,
      List.map_cons, List.map_append,
      decoration_stepRun (n := n) (a := 2) (c := a) (by omega) (by omega),
      decoration_stepRun (n := n) (a := a + 5) (c := b) (by omega) (by omega),
      decoration_tailList (n := n) (m := a + b + 5) (c := c) (z := (b : ℤ) + 3) (x := x)
        (by omega) (by omega)
        (fun hb => by
          simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction)
        (fun hb => by
          simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction),
      List.reverse_replicate, List.map_replicate, List.map_map, Function.comp_def, neg_zero,
      List.cons.injEq, List.append_cancel_left_eq, Prod.mk.injEq, and_true]
    and_intros <;> (simp (disch := omega) only [X, segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    and_intros
    all_goals first
      | omega
      | exact fun y hy => two_le_of_mem_tailTwos (by omega) hy
      | simp
  · have hstd : ∀ j, 1 ≤ j → j ≤ n → stdVec σ j ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun j h1 h2 =>
      Submodule.subset_span ⟨j, h1, h2, rfl⟩
    have hlo : ∀ i, 1 ≤ i → i ≤ a + 1 → stepVec i ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun i h1 h2 =>
      hlow i h1 h2 ▸ hstd i h1 (by omega)
    have hrun : ∀ i, a + 5 ≤ i → i ≤ n → i ≠ a + b + 5 → stepVec i ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun i h1 h2 h3 =>
      hhigh i h1 h2 h3 ▸ hstd i (by omega) h2
    have hxm : 0 < c →
        x ∈ Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun hb => by
      rw [← show stdVec σ (a + b + 5) = x from em hb]
      exact hstd _ (by omega) (by omega)
    simp only [xs, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
      List.mem_reverse, neg_mem_iff, forall_mem_stepRun, forall_mem_tailList]
    refine ⟨e4 ▸ hstd _ (by omega) (by omega), fun i h1 h2 => hrun i h1 (by omega) (by omega), ?_,
      hlo 1 le_rfl (by omega), fun i h1 h2 => hlo i (by omega) (by omega),
        e3 ▸ hstd _ (by omega) (by omega),
      hxm,
      fun i h1 h2 => hrun i (by omega) (by omega) (by omega)⟩
    rw [hX]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (hstd _ (by omega) (by omega))
      (hstd _ (by omega) (by omega)))
      (unit_sub_unit_mem (by omega) fun i h1 h2 => hrun i h1 (by omega) (by omega))
  · intro j h1 h2
    have hg : ∀ z ∈ xs, z ∈ Submodule.span ℤ {z | z ∈ xs} :=
      fun z hz => Submodule.subset_span hz
    simp only [xs, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
      List.mem_reverse, neg_mem_iff, forall_mem_stepRun, forall_mem_tailList] at hg
    obtain ⟨h4, hrun, hXm, hone, hlo, h3, hx, htl⟩ := hg
    rcases (show (1 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 ∨ j = a + 3 ∨ j = a + 4 ∨
      (a + 5 ≤ j ∧ j < a + b + 5) ∨ j = a + b + 5 ∨ a + b + 5 < j by omega) with
      hj | rfl | rfl | rfl | hj | rfl | hj
    · rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | h2j
      · exact hlow 1 le_rfl (by omega) ▸ hone
      · exact hlow j hj.1 hj.2 ▸ hlo j h2j (by omega)
    · rw [show stdVec σ (a + 2) = X + stdVec σ (a + 4) + (unit (a + 4) - unit (a + b + 4)) by
        rw [hX]; abel, e4]
      exact Submodule.add_mem _ (Submodule.add_mem _ hXm h4)
        (unit_sub_unit_mem (by omega) fun i h1 h2 => hrun i h1 (by omega))
    · exact e3 ▸ h3
    · exact e4 ▸ h4
    · exact hhigh j hj.1 h2 (by omega) ▸ hrun j hj.1 (by omega)
    · exact (em (by omega)) ▸ hx (by omega)
    · exact hhigh j (by omega) h2 (by omega) ▸ htl j hj (by omega)
  · refine Or.inr ?_
    convert isBergeParameter_tight_third_fourth a b c using 2
    · simp [Function.comp_def, List.replicate_succ]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ]
      ring

end Greene
