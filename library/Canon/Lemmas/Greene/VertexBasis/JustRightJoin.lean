/-
Vertex bases for the small just right families without a triangle.
-/
import Canon.Lemmas.Greene.BergeList.SmallFamilies
import Canon.Lemmas.Greene.JustRight
import Canon.Lemmas.Greene.VertexBasis.Standard

/-!
# The families of Propositions 6.3 and 6.4(1, 2)

Their vertex bases and their parameters, of types I, III, V, IX and X.
-/

namespace Greene

open Finset Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ}

/-- **Proposition 6.3(1): a Berge basis.** -/
theorem IsJustRightUpTo.hasBergeBasis_of_isJoinShape₁ (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsJoinShape₁ low n) : HasBergeBasis σ := by
  obtain ⟨rfl, l1, l2, l3, l4⟩ := hS
  have e : ∀ j, 1 ≤ j → j ≤ 4 → stdVec σ j = seg (low j) j - unit j :=
    fun j h1 h2 => hR.stdVec_eq h1 h2
  refine HasBergeBasis.of_decoration h
    (xs := [-(seg 0 1 - unit 1), -(seg 1 3 - unit 3), seg 0 4 - unit 4, -(seg 0 2 - unit 2)])
    (d := [(2, -1), (3, 0), (5, 1), (3, -1)]) ?_ ?_ (by simp) ?_ ?_ ?_
  · refine (((isChainList_singleton _).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_
    all_goals
      simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq',
        List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    all_goals and_intros
    all_goals (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [decoration_cons, decoration_nil, List.cons.injEq, Prod.mk.injEq, and_true]
    and_intros <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨Submodule.neg_mem _ ?_, Submodule.neg_mem _ ?_, ?_, Submodule.neg_mem _ ?_⟩
    all_goals apply Submodule.subset_span
    · exact ⟨1, le_rfl, by norm_num, by rw [e 1 le_rfl (by norm_num), l1]⟩
    · exact ⟨3, by norm_num, by norm_num, by rw [e 3 (by norm_num) (by norm_num), l3]⟩
    · exact ⟨4, by norm_num, le_rfl, by rw [e 4 (by norm_num) le_rfl, l4]⟩
    · exact ⟨2, by norm_num, by norm_num, by rw [e 2 (by norm_num) (by norm_num), l2]⟩
  · intro j h1 h2
    rw [e j h1 h2]
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl
    all_goals simp only [l1, l2, l3, l4]
    all_goals first
      | (refine Submodule.subset_span ?_; simp; done)
      | (refine neg_mem_iff.1 (Submodule.subset_span ?_); simp; done)
  · exact Or.inl (by
      simpa [weightSum_cons, sub_eq_add_neg, add_assoc] using isBergeParameter_justRight_path_fst)

/-- **Proposition 6.3(2): a Berge basis.** -/
theorem IsJustRightUpTo.hasBergeBasis_of_isJoinShape₂ (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsJoinShape₂ low n) : HasBergeBasis σ := by
  obtain ⟨rfl, l1, l2, l3, l4⟩ := hS
  have e : ∀ j, 1 ≤ j → j ≤ 4 → stdVec σ j = seg (low j) j - unit j :=
    fun j h1 h2 => hR.stdVec_eq h1 h2
  refine HasBergeBasis.of_decoration h
    (xs := [-(seg 0 1 - unit 1), -(seg 1 4 - unit 4), seg 0 3 - unit 3, -(seg 0 2 - unit 2)])
    (d := [(2, -1), (4, 0), (4, 1), (3, -1)]) ?_ ?_ (by simp) ?_ ?_ ?_
  · refine (((isChainList_singleton _).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_
    all_goals
      simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq',
        List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    all_goals and_intros
    all_goals (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [decoration_cons, decoration_nil, List.cons.injEq, Prod.mk.injEq, and_true]
    and_intros <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨Submodule.neg_mem _ ?_, Submodule.neg_mem _ ?_, ?_, Submodule.neg_mem _ ?_⟩
    all_goals apply Submodule.subset_span
    · exact ⟨1, le_rfl, by norm_num, by rw [e 1 le_rfl (by norm_num), l1]⟩
    · exact ⟨4, by norm_num, le_rfl, by rw [e 4 (by norm_num) le_rfl, l4]⟩
    · exact ⟨3, by norm_num, by norm_num, by rw [e 3 (by norm_num) (by norm_num), l3]⟩
    · exact ⟨2, by norm_num, by norm_num, by rw [e 2 (by norm_num) (by norm_num), l2]⟩
  · intro j h1 h2
    rw [e j h1 h2]
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl
    all_goals simp only [l1, l2, l3, l4]
    all_goals first
      | (refine Submodule.subset_span ?_; simp; done)
      | (refine neg_mem_iff.1 (Submodule.subset_span ?_); simp; done)
  · exact Or.inl (by
      simpa [weightSum_cons, sub_eq_add_neg, add_assoc] using isBergeParameter_justRight_path_snd)

/-- **Proposition 6.3(3): a Berge basis.** -/
theorem IsJustRightUpTo.hasBergeBasis_of_isJoinShape₃ (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsJoinShape₃ low n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hn, hbelow, l0, l1, l2, l3⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  simp only [Nat.add_assoc, Nat.reduceAdd] at hn l1 l2 l3
  subst hn
  have e : ∀ j, 1 ≤ j → j ≤ a + 5 → stdVec σ j = seg (low j) j - unit j :=
    fun j h1 h2 => hR.stdVec_eq h1 h2
  have l3' : low (a + 5) = a + 1 := by omega
  have hstep : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i := fun i h1 h2 =>
    hR.stdVec_eq_stepVec h1 (by omega) (hbelow i h1 (by omega))
  refine HasBergeBasis.of_decoration h
    (xs := stepRun 1 (a + 1) ++ [seg (a + 1) (a + 5) - unit (a + 5),
      -(seg (a + 2) (a + 4) - unit (a + 4)), -(seg 0 (a + 2) - unit (a + 2)),
      -(seg (a + 2) (a + 3) - unit (a + 3))])
    (d := (2, 1) :: (List.replicate a (2, 0) ++
      [(5, 0), (3, 0), ((a : ℤ) + 3, -1), (2, 0)])) ?_ ?_ ?_ ?_ ?_ ?_
  · refine isChainList_stepRun_append le_rfl (by omega)
      ((((isChainList_singleton _).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_) ?_ ?_ ?_
    all_goals
      simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq',
        List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    all_goals and_intros
    all_goals intros
    all_goals (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [stepRun_succ, List.cons_append, decoration_append, decoration_cons, decoration_nil,
      decoration_stepRun (n := a + 5) (a := 2) (c := a) le_rfl (by omega), List.cons.injEq,
      List.append_cancel_left_eq, Prod.mk.injEq, and_true]
    and_intros <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.forall_mem_cons, List.forall_mem_append]
    and_intros
    all_goals first | omega | simp
  · simp only [List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨fun i h1 h2 => ?_, ?_, Submodule.neg_mem _ ?_, Submodule.neg_mem _ ?_,
      Submodule.neg_mem _ ?_⟩
    all_goals apply Submodule.subset_span
    · exact ⟨i, h1, by omega, (hstep i h1 (by omega)).symm⟩
    · exact ⟨a + 5, by omega, le_rfl, by rw [e _ (by omega) le_rfl, l3']⟩
    · exact ⟨a + 4, by omega, by omega, by rw [e _ (by omega) (by omega), l2]⟩
    · exact ⟨a + 2, by omega, by omega, by rw [e _ (by omega) (by omega), l0]⟩
    · exact ⟨a + 3, by omega, by omega, by rw [e _ (by omega) (by omega), l1]⟩
  · intro j h1 h2
    by_cases hj : j ≤ a + 1
    · rw [hstep j h1 hj]
      exact Submodule.subset_span (List.mem_append_left _ (mem_stepRun.2 ⟨j, ⟨h1, by omega⟩, rfl⟩))
    rw [e j h1 h2]
    rcases (show j = a + 2 ∨ j = a + 3 ∨ j = a + 4 ∨ j = a + 5 by omega) with
      rfl | rfl | rfl | rfl
    all_goals simp only [l0, l1, l2, l3']
    all_goals first
      | (refine Submodule.subset_span ?_; simp; done)
      | (refine neg_mem_iff.1 (Submodule.subset_span ?_); simp; done)
  · refine Or.inr ?_
    convert isBergeParameter_justRight_path_thd a using 2
    · simp [List.replicate_succ]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ]
      ring

/-- **Proposition 6.3(4): a Berge basis.** -/
theorem IsJustRightUpTo.hasBergeBasis_of_isJoinShape₄ (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsJoinShape₄ low n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hn, hbelow, l0, l1, l2, l3⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  simp only [Nat.add_assoc, Nat.reduceAdd] at hn l1 l2 l3
  subst hn
  have e : ∀ j, 1 ≤ j → j ≤ a + 5 → stdVec σ j = seg (low j) j - unit j :=
    fun j h1 h2 => hR.stdVec_eq h1 h2
  have l2' : low (a + 4) = a + 1 := by omega
  have hstep : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i := fun i h1 h2 =>
    hR.stdVec_eq_stepVec h1 (by omega) (hbelow i h1 (by omega))
  refine HasBergeBasis.of_decoration h
    (xs := stepRun 1 (a + 1) ++ [seg (a + 1) (a + 4) - unit (a + 4),
      -(seg (a + 2) (a + 5) - unit (a + 5)), -(seg 0 (a + 2) - unit (a + 2)),
      -(seg (a + 2) (a + 3) - unit (a + 3))])
    (d := (2, 1) :: (List.replicate a (2, 0) ++
      [(4, 0), (4, 0), ((a : ℤ) + 3, -1), (2, 0)])) ?_ ?_ ?_ ?_ ?_ ?_
  · refine isChainList_stepRun_append le_rfl (by omega)
      ((((isChainList_singleton _).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_) ?_ ?_ ?_
    all_goals
      simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq',
        List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    all_goals and_intros
    all_goals intros
    all_goals (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [stepRun_succ, List.cons_append, decoration_append, decoration_cons, decoration_nil,
      decoration_stepRun (n := a + 5) (a := 2) (c := a) le_rfl (by omega), List.cons.injEq,
      List.append_cancel_left_eq, Prod.mk.injEq, and_true]
    and_intros <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.forall_mem_cons, List.forall_mem_append]
    and_intros
    all_goals first | omega | simp
  · simp only [List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨fun i h1 h2 => ?_, ?_, Submodule.neg_mem _ ?_, Submodule.neg_mem _ ?_,
      Submodule.neg_mem _ ?_⟩
    all_goals apply Submodule.subset_span
    · exact ⟨i, h1, by omega, (hstep i h1 (by omega)).symm⟩
    · exact ⟨a + 4, by omega, by omega, by rw [e _ (by omega) (by omega), l2']⟩
    · exact ⟨a + 5, by omega, le_rfl, by rw [e _ (by omega) le_rfl, l3]⟩
    · exact ⟨a + 2, by omega, by omega, by rw [e _ (by omega) (by omega), l0]⟩
    · exact ⟨a + 3, by omega, by omega, by rw [e _ (by omega) (by omega), l1]⟩
  · intro j h1 h2
    by_cases hj : j ≤ a + 1
    · rw [hstep j h1 hj]
      exact Submodule.subset_span (List.mem_append_left _ (mem_stepRun.2 ⟨j, ⟨h1, by omega⟩, rfl⟩))
    rw [e j h1 h2]
    rcases (show j = a + 2 ∨ j = a + 3 ∨ j = a + 4 ∨ j = a + 5 by omega) with
      rfl | rfl | rfl | rfl
    all_goals simp only [l0, l1, l2', l3]
    all_goals first
      | (refine Submodule.subset_span ?_; simp; done)
      | (refine neg_mem_iff.1 (Submodule.subset_span ?_); simp; done)
  · refine Or.inr ?_
    convert isBergeParameter_justRight_path_fourth a using 2
    · simp [List.replicate_succ]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ]
      ring

/-- **Proposition 6.3(5): a Berge basis.** -/
theorem IsJustRightUpTo.hasBergeBasis_of_isJoinShape₅ (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsJoinShape₅ low n) : HasBergeBasis σ := by
  obtain ⟨m, hm, hmn, hbelow, l3, lm, hmid, hnext, hlast⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 4 := ⟨m - 4, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = a + 4 + b := ⟨n - (a + 4), by omega⟩
  have hstep : ∀ i, 1 ≤ i → i ≤ a + 4 + b → i ≠ 3 → i ≠ a + 4 → i ≠ a + 5 →
      stdVec σ i = stepVec i := fun i h1 h2 h3 h4 h5 => hR.stdVec_eq_stepVec h1 h2 (by
    rcases (show i < 3 ∨ (3 < i ∧ i < a + 4) ∨ a + 5 < i by omega) with e | e | e
    · exact hbelow i h1 e
    · exact hmid i e.1 e.2
    · exact hlast i (by omega) h2)
  have e3 : stdVec σ 3 = seg 0 3 - unit 3 := by rw [hR.stdVec_eq (by omega) (by omega), l3]
  have em : stdVec σ (a + 4) = seg 1 (a + 4) - unit (a + 4) := by
    rw [hR.stdVec_eq (by omega) (by omega), lm]
  have et : 0 < b → stdVec σ (a + 5) = seg (a + 3) (a + 5) - unit (a + 5) := fun hb => by
    have := hnext (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at this
    rw [hR.stdVec_eq (by omega) (by omega), show low (a + 5) = a + 3 by omega]
  refine HasBergeBasis.of_decoration h
    (xs := [-stepVec 2, -stepVec 1, -(seg 1 (a + 4) - unit (a + 4)), seg 0 3 - unit 3] ++
      (stepRun 4 a ++ tailList (seg (a + 3) (a + 5) - unit (a + 5)) (a + 5) b))
    (d := [(2, 0), (2, -1), ((a : ℤ) + 4, 0), (4, 1)] ++
      (List.replicate a (2, 0) ++ (tailTwos 3 b).map fun y => (y, (0 : ℤ)))) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.cons_append, List.nil_append]
    refine ((((isChainList_stepRun_append (by omega) (by omega)
      (isChainList_tailList (by omega) ?_) ?_ ?_ ?_).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_
    on_goal 1 => intros; (simp (disch := omega) only [segment_rules, if_true, if_false,
      ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
    all_goals
      simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq',
        List.forall_mem_cons, List.forall_mem_append, forall_mem_head?_stepRun_append,
        forall_mem_tail_stepRun_append, forall_mem_stepRun, forall_mem_tailList,
        forall_mem_head?_tailList, forall_mem_tail_tailList, implies_true, and_true]
    all_goals and_intros
    all_goals intros
    all_goals and_intros
    all_goals intros
    all_goals (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.cons_append, List.nil_append, decoration_append, decoration_cons,
      decoration_stepRun (n := a + 4 + b) (a := 4) (c := a) (by omega) (by omega),
      decoration_tailList (n := a + 4 + b) (m := a + 5) (c := b) (z := 3)
        (x := seg (a + 3) (a + 5) - unit (a + 5)) (by omega) (by omega)
        (fun hb => by (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
              (try split_ifs) <;> first | omega | contradiction)) (fun hb => by (simp (disch :=
                omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
              (try split_ifs) <;> first | omega | contradiction)),
      List.cons.injEq, Prod.mk.injEq, and_true]
    and_intros <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    and_intros
    all_goals first
      | omega
      | exact fun x hx => two_le_of_mem_tailTwos (by norm_num) hx
      | simp
  · simp only [List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      forall_mem_tailList, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨Submodule.neg_mem _ ?_, Submodule.neg_mem _ ?_, Submodule.neg_mem _ ?_, ?_⟩,
      fun i h1 h2 => ?_, fun hb => ?_, fun i h1 h2 => ?_⟩
    all_goals apply Submodule.subset_span
    · exact ⟨2, by omega, by omega,
        (hstep 2 (by omega) (by omega) (by omega) (by omega) (by omega)).symm⟩
    · exact ⟨1, by omega, by omega,
        (hstep 1 (by omega) (by omega) (by omega) (by omega) (by omega)).symm⟩
    · exact ⟨a + 4, by omega, by omega, em.symm⟩
    · exact ⟨3, by omega, by omega, e3.symm⟩
    · exact ⟨i, by omega, by omega,
        (hstep i (by omega) (by omega) (by omega) (by omega) (by omega)).symm⟩
    · exact ⟨a + 5, by omega, by omega, (et hb).symm⟩
    · exact ⟨i, by omega, by omega,
        (hstep i (by omega) (by omega) (by omega) (by omega) (by omega)).symm⟩
  · intro j h1 h2
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ (4 ≤ j ∧ j < a + 4) ∨ j = a + 4 ∨ j = a + 5 ∨
      a + 5 < j by omega) with rfl | rfl | rfl | hj | rfl | rfl | hj
    · rw [hstep 1 h1 h2 (by omega) (by omega) (by omega)]
      exact neg_mem_iff.1 (Submodule.subset_span (by simp))
    · rw [hstep 2 h1 h2 (by omega) (by omega) (by omega)]
      exact neg_mem_iff.1 (Submodule.subset_span (by simp))
    · rw [e3]
      exact Submodule.subset_span (by simp)
    · rw [hstep j h1 h2 (by omega) (by omega) (by omega)]
      refine Submodule.subset_span ?_
      exact List.mem_append_right _ (List.mem_append_left _ (mem_stepRun.2 ⟨j, by omega, rfl⟩))
    · rw [em]
      exact neg_mem_iff.1 (Submodule.subset_span (by simp))
    · rw [et (by omega)]
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      exact Submodule.subset_span (by simp [tailList])
    · rw [hstep j h1 h2 (by omega) (by omega) (by omega)]
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      refine Submodule.subset_span ?_
      exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (mem_stepRun.2 ⟨j, by omega, rfl⟩)))
  · refine Or.inl ?_
    convert isBergeParameter_justRight_path_fifth a b using 2
    · simp [Function.comp_def]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero]

/-- **Proposition 6.4(1): a Berge basis.** -/
theorem IsJustRightUpTo.hasBergeBasis_of_forall_small (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : ∀ j, 1 ≤ j → j ≤ n → low j + 1 = j) :
    HasBergeBasis σ := by
  have hstep : ∀ i, 1 ≤ i → i ≤ n → stdVec σ i = stepVec i := fun i h1 h2 =>
    hR.stdVec_eq_stepVec h1 h2 (hS i h1 h2)
  cases n with
  | zero =>
    refine HasBergeBasis.of_decoration h (xs := []) (d := []) trivial rfl (by simp) (by simp)
      (fun j h1 h2 => by omega) (Or.inr ?_)
    exact IsBergeVII.isBergeParameter (by simp [IsBergeVII])
  | succ a =>
    refine HasBergeBasis.of_decoration h (xs := stepRun 1 (a + 1))
      (d := (2, 1) :: List.replicate a (2, 0)) (isChainList_stepRun _ _ le_rfl (by omega)) ?_
      (by simp) ?_ ?_ (Or.inl ?_)
    · simp only [stepRun_succ, decoration_cons,
        decoration_stepRun (n := a + 1) (a := 2) (c := a) le_rfl (by omega), List.cons.injEq,
        Prod.mk.injEq, and_true]
      and_intros <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction)
    · exact forall_mem_stepRun.2 fun i h1 h2 =>
        Submodule.subset_span ⟨i, h1, by omega, (hstep i h1 (by omega)).symm⟩
    · intro j h1 h2
      rw [hstep j h1 h2]
      exact Submodule.subset_span (mem_stepRun.2 ⟨j, ⟨h1, by omega⟩, rfl⟩)
    · simpa [weightSum_cons, weightSum_eq_zero, List.replicate_succ] using
        isBergeParameter_justRight_path_twos a

/-- **Proposition 6.4(2): a Berge basis.** -/
theorem IsJustRightUpTo.hasBergeBasis_of_isTailShape (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsTailShape low n) : HasBergeBasis σ := by
  obtain ⟨hn, hbelow, l3, l4, hrest⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 4 := ⟨n - 4, by omega⟩
  have hstep : ∀ i, 1 ≤ i → i ≤ a + 4 → i ≠ 3 → i ≠ 4 → stdVec σ i = stepVec i :=
    fun i h1 h2 h3 h4 => hR.stdVec_eq_stepVec h1 h2 (by
      rcases (show i < 3 ∨ 4 < i by omega) with e | e
      · exact hbelow i h1 e
      · exact hrest i e h2)
  have e3 : stdVec σ 3 = seg 1 3 - unit 3 := by rw [hR.stdVec_eq (by omega) (by omega), l3]
  have e4 : stdVec σ 4 = seg 0 4 - unit 4 := by rw [hR.stdVec_eq (by omega) (by omega), l4]
  refine HasBergeBasis.of_decoration h
    (xs := [-stepVec 2, -stepVec 1, -(seg 1 3 - unit 3), seg 0 4 - unit 4] ++
      (stepRun 5 a ++ []))
    (d := [(2, 0), (2, -1), (3, 0), (5, 1)] ++ List.replicate a (2, 0)) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.cons_append, List.nil_append]
    refine ((((isChainList_stepRun_append (by omega) (by omega)
      isChainList_nil ?_ ?_ ?_).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_
    all_goals
      simp only [List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
        Option.mem_some_iff,
        forall_eq', List.forall_mem_cons, List.forall_mem_append, forall_mem_head?_stepRun_append,
        forall_mem_tail_stepRun_append, forall_mem_stepRun, List.not_mem_nil, Option.not_mem_none,
        IsEmpty.forall_iff, implies_true, and_true]
    all_goals and_intros
    all_goals intros
    all_goals (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.cons_append, List.nil_append, List.append_nil, decoration_cons,
      decoration_stepRun (n := a + 4) (a := 5) (c := a) (by omega) (by omega),
      List.cons.injEq, Prod.mk.injEq, and_true]
    and_intros <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp
  · simp only [List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun, List.append_nil,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨Submodule.neg_mem _ ?_, Submodule.neg_mem _ ?_, Submodule.neg_mem _ ?_, ?_⟩,
      fun i h1 h2 => ?_⟩
    all_goals apply Submodule.subset_span
    · exact ⟨2, by omega, by omega, (hstep 2 (by omega) (by omega) (by omega) (by omega)).symm⟩
    · exact ⟨1, by omega, by omega, (hstep 1 (by omega) (by omega) (by omega) (by omega)).symm⟩
    · exact ⟨3, by omega, by omega, e3.symm⟩
    · exact ⟨4, by omega, by omega, e4.symm⟩
    · exact ⟨i, by omega, by omega,
        (hstep i (by omega) (by omega) (by omega) (by omega)).symm⟩
  · intro j h1 h2
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ 5 ≤ j by omega) with
      rfl | rfl | rfl | rfl | hj
    · rw [hstep 1 h1 h2 (by omega) (by omega)]
      exact neg_mem_iff.1 (Submodule.subset_span (by simp))
    · rw [hstep 2 h1 h2 (by omega) (by omega)]
      exact neg_mem_iff.1 (Submodule.subset_span (by simp))
    · rw [e3]; exact neg_mem_iff.1 (Submodule.subset_span (by simp))
    · rw [e4]; exact Submodule.subset_span (by simp)
    · rw [hstep j h1 h2 (by omega) (by omega)]
      refine Submodule.subset_span ?_
      exact List.mem_append_right _ (List.mem_append_left _ (mem_stepRun.2 ⟨j, by omega, rfl⟩))
  · refine Or.inl ?_
    convert isBergeParameter_justRight_path_short a using 2
    · simp
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero]

end Greene
