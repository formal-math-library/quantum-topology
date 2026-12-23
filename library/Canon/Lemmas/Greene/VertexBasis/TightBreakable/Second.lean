/-
Vertex bases for the families of Proposition 8.7.
-/
import Canon.Lemmas.Greene.BergeList.TightFamilies
import Canon.Lemmas.Greene.VertexBasis.TightBreakable.Basic

/-!
# The families of Proposition 8.7

Their vertex bases and their parameters, of types III and V.  A family is given by the standard
vectors; the last vector of norm at least three may be absent, and then the tail is empty.
-/

namespace Greene

open Finset Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

set_option maxHeartbeats 1600000 in
/-- **Proposition 8.7(1): a Berge basis**, with `m = a + 5`. -/
theorem hasBergeBasis_of_tight_second_fst (h : IsChangemaker σ) {a b : ℕ} (hn : n = a + 4 + b)
    (e1 : stdVec σ 1 = unit 0 + seg 0 1 - unit 1) (e2 : stdVec σ 2 = stepVec 2)
    (e3 : stdVec σ 3 = unit 0 + seg 2 3 - unit 3) (e4 : stdVec σ 4 = unit 0 + seg 3 4 - unit 4)
    (hhigh : ∀ i, 5 ≤ i → i ≤ n → i ≠ a + 5 → stdVec σ i = stepVec i)
    (em : 0 < b → stdVec σ (a + 5) = seg 2 (a + 5) - unit (a + 5)) :
    HasBergeBasis σ := by
  let X : Fin (n + 1) → ℤ := unit (a + 4) - unit 1 - unit 2
  let x : Fin (n + 1) → ℤ := seg 2 (a + 5) - unit (a + 5)
  let xs : List (Fin (n + 1) → ℤ) :=
    (unit 0 + seg 3 4 - unit 4) :: (stepRun 5 a ++
      X :: (unit 0 + seg 2 3 - unit 3) :: stepVec 2 :: tailList x (a + 5) b)
  have hX : X = stdVec σ 1 - stdVec σ 3 - stdVec σ 4 - (unit 4 - unit (a + 4)) := by
    rw [e1, e3, e4, seg_self_succ, seg_self_succ, seg_self_succ]
    simp only [X]
    abel
  refine HasBergeBasis.of_decoration h (xs := xs)
    (d := ((3 : ℤ), 1) :: (List.replicate a (2, 0) ++
      (3, 0) :: (3, 1) :: (2, 0) :: (tailTwos ((a : ℤ) + 4) b).map fun y => (y, (0 : ℤ))))
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [xs]
    refine (isChainList_stepRun_append (by omega) (by omega)
      ((((isChainList_tailList (by omega) ?_).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_) ?_ ?_ ?_).cons
        ?_ ?_
    on_goal 1 =>
      intros
      simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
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
    all_goals (simp (disch := omega) only [X, x, segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [xs, decoration_cons, decoration_append, decoration_reverse,
      decoration_stepRun (n := n) (a := 5) (c := a) (by omega) (by omega),
      decoration_tailList (n := n) (m := a + 5) (c := b) (z := (a : ℤ) + 4) (x := x)
        (by omega) (by omega)
        (fun hb => by
          simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction)
        (fun hb => by
          simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction),
      List.reverse_replicate, List.cons.injEq, List.append_cancel_left_eq, Prod.mk.injEq, and_true]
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
    have hrun : ∀ i, 5 ≤ i → i ≤ n → i ≠ a + 5 → stepVec i ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun i h1 h2 h3 =>
      hhigh i h1 h2 h3 ▸ hstd i (by omega) h2
    have hxm : 0 < b →
        x ∈ Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun hb => by
      rw [← show stdVec σ (a + 5) = x from em hb]
      exact hstd _ (by omega) (by omega)
    simp only [xs, List.forall_mem_cons, List.forall_mem_append, List.mem_reverse,
      forall_mem_stepRun, forall_mem_tailList]
    refine ⟨e4 ▸ hstd 4 (by omega) (by omega),
      fun i h1 h2 => hrun i h1 (by omega) (by omega), ?_, e3 ▸ hstd 3 (by omega) (by omega),
      e2 ▸ hstd 2 (by omega) (by omega),
      hxm,
      fun i h1 h2 => hrun i (by omega) (by omega) (by omega)⟩
    rw [hX]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (hstd 1 le_rfl (by omega))
      (hstd 3 (by omega) (by omega))) (hstd 4 (by omega) (by omega)))
      (unit_sub_unit_mem (by omega) fun i h1 h2 => hrun i h1 (by omega) (by omega))

  · intro j h1 h2
    have hg : ∀ z ∈ xs, z ∈ Submodule.span ℤ {z | z ∈ xs} :=
      fun z hz => Submodule.subset_span hz
    simp only [xs, List.forall_mem_cons, List.forall_mem_append, List.mem_reverse,
      forall_mem_stepRun, forall_mem_tailList] at hg
    obtain ⟨h4, hrun, hXm, h3, h2m, hx, htl⟩ := hg
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ (5 ≤ j ∧ j < a + 5) ∨ j = a + 5 ∨ a + 5 < j by
      omega) with rfl | rfl | rfl | rfl | hj | rfl | hj
    · rw [show stdVec σ 1 = X + stdVec σ 3 + stdVec σ 4 + (unit 4 - unit (a + 4)) by rw [hX]; abel,
        e3, e4]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hXm h3) h4)
        (unit_sub_unit_mem (by omega) fun i h1 h2 => hrun i h1 (by omega))
    · exact e2 ▸ h2m
    · exact e3 ▸ h3
    · exact e4 ▸ h4
    · exact hhigh j hj.1 h2 (by omega) ▸ hrun j hj.1 (by omega)
    · exact (em (by omega)) ▸ hx (by omega)
    · exact hhigh j (by omega) h2 (by omega) ▸ htl j hj (by omega)
  · refine Or.inl ?_
    convert isBergeParameter_tight_second_fst a b using 2
    · simp [Function.comp_def]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero]

set_option maxHeartbeats 1600000 in
/-- **Proposition 8.7(2): a Berge basis**, with `s = a + 2` and `m = s + b + 2`. -/
theorem hasBergeBasis_of_tight_second_snd (h : IsChangemaker σ) {a b c : ℕ} (hn : n = a + b + 3 + c)
    (e1 : stdVec σ 1 = unit 0 + seg 0 1 - unit 1)
    (hlow : ∀ i, 2 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i)
    (es : stdVec σ (a + 2) = seg 1 (a + 2) - unit (a + 2))
    (et : stdVec σ (a + 3) = unit 0 + seg (a + 2) (a + 3) - unit (a + 3))
    (hhigh : ∀ i, a + 4 ≤ i → i ≤ n → i ≠ a + b + 4 → stdVec σ i = stepVec i)
    (em : 0 < c → stdVec σ (a + b + 4) = seg (a + 2) (a + b + 4) - unit (a + b + 4)) :
    HasBergeBasis σ := by
  let X : Fin (n + 1) → ℤ := unit 0 - unit 1 - unit (a + 2) + unit (a + b + 3)
  let x : Fin (n + 1) → ℤ := seg (a + 2) (a + b + 4) - unit (a + b + 4)
  let xs : List (Fin (n + 1) → ℤ) :=
    (stepRun 2 a).reverse ++ X :: ((stepRun (a + 4) b).reverse ++
      (unit 0 + seg (a + 2) (a + 3) - unit (a + 3)) :: (seg 1 (a + 2) - unit (a + 2)) ::
        tailList x (a + b + 4) c)
  have hX : X = stdVec σ 1 - stdVec σ (a + 3) - (unit (a + 3) - unit (a + b + 3)) := by
    rw [e1, et, seg_self_succ, seg_self_succ]
    simp only [X]
    abel
  refine HasBergeBasis.of_decoration h (xs := xs)
    (d := List.replicate a ((2 : ℤ), (0 : ℤ)) ++ (4, 1) :: (List.replicate b (2, 0) ++
      (3, 1) :: ((a : ℤ) + 2, 0) :: (tailTwos ((b : ℤ) + 3) c).map fun y => (y, (0 : ℤ))))
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [xs]
    refine isChainList_reverse_stepRun_append (by omega) (by omega)
      ((isChainList_reverse_stepRun_append (by omega) (by omega)
        (((isChainList_tailList (by omega) ?_).cons ?_ ?_).cons ?_ ?_) ?_ ?_ ?_).cons ?_ ?_)
      ?_ ?_ ?_
    on_goal 1 =>
      intros
      simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction
    all_goals
      simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq',
        List.forall_mem_cons, List.forall_mem_append, List.mem_reverse,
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
  · simp only [xs, decoration_cons, decoration_append, decoration_reverse,
      decoration_stepRun (n := n) (a := 2) (c := a) (by omega) (by omega),
      decoration_stepRun (n := n) (a := a + 4) (c := b) (by omega) (by omega),
      decoration_tailList (n := n) (m := a + b + 4) (c := c) (z := (b : ℤ) + 3) (x := x)
        (by omega) (by omega)
        (fun hb => by
          simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction)
        (fun hb => by
          simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction),
      List.reverse_replicate, List.cons.injEq, List.append_cancel_left_eq, Prod.mk.injEq, and_true]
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
    have hrun : ∀ i, a + 4 ≤ i → i ≤ n → i ≠ a + b + 4 → stepVec i ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun i h1 h2 h3 =>
      hhigh i h1 h2 h3 ▸ hstd i (by omega) h2
    have hxm : 0 < c →
        x ∈ Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun hb => by
      rw [← show stdVec σ (a + b + 4) = x from em hb]
      exact hstd _ (by omega) (by omega)
    simp only [xs, List.forall_mem_cons, List.forall_mem_append, List.mem_reverse,
      forall_mem_stepRun, forall_mem_tailList]
    refine ⟨fun i h1 h2 => hlow i h1 (by omega) ▸ hstd i (by omega) (by omega), ?_,
      fun i h1 h2 => hrun i h1 (by omega) (by omega), et ▸ hstd _ (by omega) (by omega),
      es ▸ hstd _ (by omega) (by omega),
      hxm,
      fun i h1 h2 => hrun i (by omega) (by omega) (by omega)⟩
    rw [hX]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (hstd 1 le_rfl (by omega))
      (hstd _ (by omega) (by omega)))
      (unit_sub_unit_mem (by omega) fun i h1 h2 => hrun i h1 (by omega) (by omega))

  · intro j h1 h2
    have hg : ∀ z ∈ xs, z ∈ Submodule.span ℤ {z | z ∈ xs} :=
      fun z hz => Submodule.subset_span hz
    simp only [xs, List.forall_mem_cons, List.forall_mem_append, List.mem_reverse,
      forall_mem_stepRun, forall_mem_tailList] at hg
    obtain ⟨hlo, hXm, hrun, ht, hs, hx, htl⟩ := hg
    rcases (show j = 1 ∨ (2 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 ∨ j = a + 3 ∨
      (a + 4 ≤ j ∧ j < a + b + 4) ∨ j = a + b + 4 ∨ a + b + 4 < j by omega) with
      rfl | hj | rfl | rfl | hj | rfl | hj
    · rw [show stdVec σ 1 = X + stdVec σ (a + 3) + (unit (a + 3) - unit (a + b + 3)) by
        rw [hX]; abel, et]
      exact Submodule.add_mem _ (Submodule.add_mem _ hXm ht)
        (unit_sub_unit_mem (by omega) fun i h1 h2 => hrun i h1 (by omega))
    · exact hlow j hj.1 hj.2 ▸ hlo j hj.1 (by omega)
    · exact es ▸ hs
    · exact et ▸ ht
    · exact hhigh j hj.1 h2 (by omega) ▸ hrun j hj.1 (by omega)
    · exact (em (by omega)) ▸ hx (by omega)
    · exact hhigh j (by omega) h2 (by omega) ▸ htl j hj (by omega)
  · refine Or.inl ?_
    convert isBergeParameter_tight_second_snd a b c using 2
    · simp [Function.comp_def]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero]

set_option maxHeartbeats 1600000 in
/-- **Proposition 8.7(3): a Berge basis**, with `s = a + 2` and `m = s + b + 2`. -/
theorem hasBergeBasis_of_tight_second_thd (h : IsChangemaker σ) {a b c : ℕ} (hn : n = a + b + 3 + c)
    (e1 : stdVec σ 1 = unit 0 + seg 0 1 - unit 1)
    (hlow : ∀ i, 2 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i)
    (es : stdVec σ (a + 2) = seg 1 (a + 2) - unit (a + 2))
    (et : stdVec σ (a + 3) = unit 0 + seg (a + 2) (a + 3) - unit (a + 3))
    (hhigh : ∀ i, a + 4 ≤ i → i ≤ n → i ≠ a + b + 4 → stdVec σ i = stepVec i)
    (em : 0 < c → stdVec σ (a + b + 4) = seg (a + 1) (a + b + 4) - unit (a + b + 4)) :
    HasBergeBasis σ := by
  let X : Fin (n + 1) → ℤ := unit 0 - unit 1 - unit (a + 2) + unit (a + b + 3)
  let x : Fin (n + 1) → ℤ := seg (a + 1) (a + b + 4) - unit (a + b + 4)
  let xs : List (Fin (n + 1) → ℤ) :=
    (seg 1 (a + 2) - unit (a + 2)) :: (unit 0 + seg (a + 2) (a + 3) - unit (a + 3)) ::
      (stepRun (a + 4) b ++ X :: (stepRun 2 a ++ tailList x (a + b + 4) c))
  have hX : X = stdVec σ 1 - stdVec σ (a + 3) - (unit (a + 3) - unit (a + b + 3)) := by
    rw [e1, et, seg_self_succ, seg_self_succ]
    simp only [X]
    abel
  refine HasBergeBasis.of_decoration h (xs := xs)
    (d := ((a : ℤ) + 2, 0) :: (3, 1) :: (List.replicate b (2, 0) ++ (4, 1) ::
      (List.replicate a (2, 0) ++ (tailTwos ((b : ℤ) + 4) c).map fun y => (y, (0 : ℤ)))))
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [xs]
    refine ((isChainList_stepRun_append (by omega) (by omega)
      ((isChainList_stepRun_append (by omega) (by omega)
        (isChainList_tailList (by omega) ?_) ?_ ?_ ?_).cons ?_ ?_) ?_ ?_ ?_).cons ?_ ?_).cons ?_ ?_
    on_goal 1 =>
      intros
      simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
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
    all_goals (simp (disch := omega) only [X, x, segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [xs, decoration_cons, decoration_append, decoration_reverse,
      decoration_stepRun (n := n) (a := 2) (c := a) (by omega) (by omega),
      decoration_stepRun (n := n) (a := a + 4) (c := b) (by omega) (by omega),
      decoration_tailList (n := n) (m := a + b + 4) (c := c) (z := (b : ℤ) + 4) (x := x)
        (by omega) (by omega)
        (fun hb => by
          simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction)
        (fun hb => by
          simp (disch := omega) only [x, segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction),
      List.reverse_replicate, List.cons.injEq, List.append_cancel_left_eq, Prod.mk.injEq, and_true]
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
    have hrun : ∀ i, a + 4 ≤ i → i ≤ n → i ≠ a + b + 4 → stepVec i ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun i h1 h2 h3 =>
      hhigh i h1 h2 h3 ▸ hstd i (by omega) h2
    have hxm : 0 < c →
        x ∈ Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun hb => by
      rw [← show stdVec σ (a + b + 4) = x from em hb]
      exact hstd _ (by omega) (by omega)
    simp only [xs, List.forall_mem_cons, List.forall_mem_append, List.mem_reverse,
      forall_mem_stepRun, forall_mem_tailList]
    refine ⟨es ▸ hstd _ (by omega) (by omega),
      et ▸ hstd _ (by omega) (by omega), fun i h1 h2 => hrun i h1 (by omega) (by omega), ?_,
      fun i h1 h2 => hlow i h1 (by omega) ▸ hstd i (by omega) (by omega),
      hxm,
      fun i h1 h2 => hrun i (by omega) (by omega) (by omega)⟩
    rw [hX]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (hstd 1 le_rfl (by omega))
      (hstd _ (by omega) (by omega)))
      (unit_sub_unit_mem (by omega) fun i h1 h2 => hrun i h1 (by omega) (by omega))

  · intro j h1 h2
    have hg : ∀ z ∈ xs, z ∈ Submodule.span ℤ {z | z ∈ xs} :=
      fun z hz => Submodule.subset_span hz
    simp only [xs, List.forall_mem_cons, List.forall_mem_append, List.mem_reverse,
      forall_mem_stepRun, forall_mem_tailList] at hg
    obtain ⟨hs, ht, hrun, hXm, hlo, hx, htl⟩ := hg
    rcases (show j = 1 ∨ (2 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 ∨ j = a + 3 ∨
      (a + 4 ≤ j ∧ j < a + b + 4) ∨ j = a + b + 4 ∨ a + b + 4 < j by omega) with
      rfl | hj | rfl | rfl | hj | rfl | hj
    · rw [show stdVec σ 1 = X + stdVec σ (a + 3) + (unit (a + 3) - unit (a + b + 3)) by
        rw [hX]; abel, et]
      exact Submodule.add_mem _ (Submodule.add_mem _ hXm ht)
        (unit_sub_unit_mem (by omega) fun i h1 h2 => hrun i h1 (by omega))
    · exact hlow j hj.1 hj.2 ▸ hlo j hj.1 (by omega)
    · exact es ▸ hs
    · exact et ▸ ht
    · exact hhigh j hj.1 h2 (by omega) ▸ hrun j hj.1 (by omega)
    · exact (em (by omega)) ▸ hx (by omega)
    · exact hhigh j (by omega) h2 (by omega) ▸ htl j hj (by omega)
  · refine Or.inl ?_
    convert isBergeParameter_tight_second_thd a b c using 2
    · simp [Function.comp_def]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero]

end Greene
