/-
Vertex bases for the small just right families with a triangle.
-/
import Canon.Lemmas.Greene.BergeList.SmallFamilies
import Canon.Lemmas.Greene.JustRight
import Canon.Lemmas.Greene.VertexBasis.Standard

/-!
# The families of Proposition 6.2(1, 2)

Their vertex bases and their parameters, of types X and IX.
-/

namespace Greene

open Finset Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ}

/-- **Proposition 6.2(1): a Berge basis.** -/
theorem IsJustRightUpTo.hasBergeBasis_of_isTriangleShape₁ (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsTriangleShape₁ low n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hn, hbelow, l0, l1, l2, l3⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  simp only [Nat.add_assoc, Nat.reduceAdd] at hn l1 l2 l3
  subst hn
  have hstep : ∀ i, 1 ≤ i → i < a + 2 → stdVec σ i = stepVec i := fun i h1 h2 =>
    hR.stdVec_eq_stepVec h1 (by omega) (hbelow i h1 h2)
  have e0 : stdVec σ (a + 2) = seg 0 (a + 2) - unit (a + 2) := by
    rw [hR.stdVec_eq (by omega) (by omega), l0]
  have e1 : stdVec σ (a + 3) = seg (a + 1) (a + 3) - unit (a + 3) := by
    rw [hR.stdVec_eq (by omega) (by omega), show low (a + 3) = a + 1 by omega]
  have e2 : stdVec σ (a + 4) = seg (a + 2) (a + 4) - unit (a + 4) := by
    rw [hR.stdVec_eq (by omega) (by omega), l2]
  have e3 : stdVec σ (a + 5) = seg (a + 1) (a + 5) - unit (a + 5) := by
    rw [hR.stdVec_eq (by omega) (by omega), show low (a + 5) = a + 1 by omega]
  let last : Fin (a + 5 + 1) → ℤ := unit (a + 3) - unit (a + 2) - unit 0
  let xs : List (Fin (a + 5 + 1) → ℤ) :=
    [-(seg 0 (a + 2) - unit (a + 2)), -(seg (a + 2) (a + 4) - unit (a + 4)),
      seg (a + 1) (a + 5) - unit (a + 5)] ++ ((stepRun 1 (a + 1)).reverse ++ [last])
  have hdeco : decoration xs = ((a : ℤ) + 3, -1) :: (3, 0) :: (5, 0) ::
      (List.replicate a (2, 0) ++ [(2, 1), (3, -1)]) := by
    simp only [xs, last, stepRun_succ, List.reverse_cons, decoration_append, decoration_cons,
      decoration_nil, decoration_reverse,
      decoration_stepRun (n := a + 5) (a := 2) (c := a) le_rfl (by omega),
      List.reverse_replicate, List.cons_append, List.nil_append, List.append_assoc,
      List.cons.injEq, List.append_cancel_left_eq, Prod.mk.injEq, and_true]
    and_intros <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  refine HasBergeBasis.of_decoration h (xs := xs) ?_ hdeco ?_ ?_ ?_ ?_
  · simp only [xs, last, List.cons_append, List.nil_append]
    refine ((((isChainList_reverse_stepRun_append le_rfl (by omega) (isChainList_singleton _)
      ?_ ?_ ?_).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_)
    all_goals
      simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq',
        List.forall_mem_cons,
        forall_mem_head?_reverse_stepRun_append, forall_mem_tail_reverse_stepRun_append,
        List.mem_reverse, List.forall_mem_append, forall_mem_stepRun, List.not_mem_nil,
          IsEmpty.forall_iff,
        implies_true, and_true]
    all_goals and_intros
    all_goals intros
    all_goals (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.forall_mem_cons, List.forall_mem_append]
    and_intros
    all_goals first | omega | simp
  · have hstd : ∀ j, 1 ≤ j → j ≤ a + 5 → stdVec σ j ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ a + 5 ∧ y = stdVec σ j} := fun j h1 h2 =>
      Submodule.subset_span ⟨j, h1, h2, rfl⟩
    have hlast : last = -(stdVec σ (a + 3) + (unit 0 - unit (a + 1))) := by
      rw [e1, seg_succ (by omega), seg_self_succ]
      simp only [last]
      abel
    simp only [xs, List.forall_mem_cons, List.forall_mem_append, List.mem_reverse,
      forall_mem_stepRun, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
        List.cons_append,
      List.nil_append]
    refine ⟨?_, ?_, ?_, fun i h1 h2 => ?_, ?_⟩
    · exact e0 ▸ Submodule.neg_mem _ (hstd _ (by omega) (by omega))
    · exact e2 ▸ Submodule.neg_mem _ (hstd _ (by omega) (by omega))
    · exact e3 ▸ hstd _ (by omega) (by omega)
    · exact (hstep i h1 (by omega)) ▸ hstd i h1 (by omega)
    · rw [hlast]
      exact Submodule.neg_mem _ (Submodule.add_mem _ (hstd _ (by omega) (by omega))
        (unit_sub_unit_mem (Nat.zero_le _) fun i h1 h2 =>
          (hstep i h1 (by omega)) ▸ hstd i h1 (by omega)))
  · intro j h1 h2
    have hmem : ∀ x ∈ xs, x ∈ Submodule.span ℤ {x | x ∈ xs} := fun x hx => Submodule.subset_span hx
    have hrun : ∀ i, 0 < i → i ≤ a + 1 → stepVec i ∈ Submodule.span ℤ {x | x ∈ xs} :=
      fun i h1 h2 => hmem _ (by
        simp only [xs, List.mem_append, List.mem_reverse]
        exact Or.inr (Or.inl (mem_stepRun.2 ⟨i, ⟨h1, by omega⟩, rfl⟩)))
    rcases (show j ≤ a + 1 ∨ j = a + 2 ∨ j = a + 3 ∨ j = a + 4 ∨ j = a + 5 by omega) with
      e | rfl | rfl | rfl | rfl
    · rw [hstep j h1 (by omega)]; exact hrun j h1 e
    · rw [e0]; simpa using Submodule.neg_mem _ (hmem _ (List.mem_cons_self ..))
    · have hl := hmem last (by simp [xs])
      rw [show stdVec σ (a + 3) = -last - (unit 0 - unit (a + 1)) by
        rw [e1, seg_succ (by omega), seg_self_succ]; simp only [last]; abel]
      exact Submodule.sub_mem _ (Submodule.neg_mem _ hl)
        (unit_sub_unit_mem (Nat.zero_le _) fun i h1 h2 => hrun i h1 h2)
    · rw [e2]; simpa using Submodule.neg_mem _ (hmem (-(seg (a + 2) (a + 4) - unit (a + 4))) (by
      simp [xs]))
    · rw [e3]; exact hmem _ (by simp [xs])
  · refine Or.inl ?_
    convert isBergeParameter_justRight_triangle_fst a using 2
    · simp [List.replicate_succ', List.append_assoc]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ',
        List.append_assoc]
      ring

/-- **Proposition 6.2(2): a Berge basis.** -/
theorem IsJustRightUpTo.hasBergeBasis_of_isTriangleShape₂ (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsTriangleShape₂ low n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hn, hbelow, l0, l1, l2, l3⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  simp only [Nat.add_assoc, Nat.reduceAdd] at hn l1 l2 l3
  subst hn
  have hstep : ∀ i, 1 ≤ i → i < a + 2 → stdVec σ i = stepVec i := fun i h1 h2 =>
    hR.stdVec_eq_stepVec h1 (by omega) (hbelow i h1 h2)
  have e0 : stdVec σ (a + 2) = seg 0 (a + 2) - unit (a + 2) := by
    rw [hR.stdVec_eq (by omega) (by omega), l0]
  have e1 : stdVec σ (a + 3) = seg (a + 1) (a + 3) - unit (a + 3) := by
    rw [hR.stdVec_eq (by omega) (by omega), show low (a + 3) = a + 1 by omega]
  have e2 : stdVec σ (a + 4) = seg (a + 1) (a + 4) - unit (a + 4) := by
    rw [hR.stdVec_eq (by omega) (by omega), show low (a + 4) = a + 1 by omega]
  have e3 : stdVec σ (a + 5) = seg (a + 2) (a + 5) - unit (a + 5) := by
    rw [hR.stdVec_eq (by omega) (by omega), l3]
  let last : Fin (a + 5 + 1) → ℤ := unit (a + 3) - unit (a + 2) - unit 0
  let xs : List (Fin (a + 5 + 1) → ℤ) :=
    [-(seg 0 (a + 2) - unit (a + 2)), -(seg (a + 2) (a + 5) - unit (a + 5)),
      seg (a + 1) (a + 4) - unit (a + 4)] ++ ((stepRun 1 (a + 1)).reverse ++ [last])
  have hdeco : decoration xs = ((a : ℤ) + 3, -1) :: (4, 0) :: (4, 0) ::
      (List.replicate a (2, 0) ++ [(2, 1), (3, -1)]) := by
    simp only [xs, last, stepRun_succ, List.reverse_cons, decoration_append, decoration_cons,
      decoration_nil, decoration_reverse,
      decoration_stepRun (n := a + 5) (a := 2) (c := a) le_rfl (by omega),
      List.reverse_replicate, List.cons_append, List.nil_append, List.append_assoc,
      List.cons.injEq, List.append_cancel_left_eq, Prod.mk.injEq, and_true]
    and_intros <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  refine HasBergeBasis.of_decoration h (xs := xs) ?_ hdeco ?_ ?_ ?_ ?_
  · simp only [xs, last, List.cons_append, List.nil_append]
    refine ((((isChainList_reverse_stepRun_append le_rfl (by omega) (isChainList_singleton _)
      ?_ ?_ ?_).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_)
    all_goals
      simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq',
        List.forall_mem_cons,
        forall_mem_head?_reverse_stepRun_append, forall_mem_tail_reverse_stepRun_append,
        List.mem_reverse, List.forall_mem_append, forall_mem_stepRun, List.not_mem_nil,
          IsEmpty.forall_iff,
        implies_true, and_true]
    all_goals and_intros
    all_goals intros
    all_goals (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.forall_mem_cons, List.forall_mem_append]
    and_intros
    all_goals first | omega | simp
  · have hstd : ∀ j, 1 ≤ j → j ≤ a + 5 → stdVec σ j ∈
        Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ a + 5 ∧ y = stdVec σ j} := fun j h1 h2 =>
      Submodule.subset_span ⟨j, h1, h2, rfl⟩
    have hlast : last = -(stdVec σ (a + 3) + (unit 0 - unit (a + 1))) := by
      rw [e1, seg_succ (by omega), seg_self_succ]
      simp only [last]
      abel
    simp only [xs, List.forall_mem_cons, List.forall_mem_append, List.mem_reverse,
      forall_mem_stepRun, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
        List.cons_append,
      List.nil_append]
    refine ⟨?_, ?_, ?_, fun i h1 h2 => ?_, ?_⟩
    · exact e0 ▸ Submodule.neg_mem _ (hstd _ (by omega) (by omega))
    · exact e3 ▸ Submodule.neg_mem _ (hstd _ (by omega) (by omega))
    · exact e2 ▸ hstd _ (by omega) (by omega)
    · exact (hstep i h1 (by omega)) ▸ hstd i h1 (by omega)
    · rw [hlast]
      exact Submodule.neg_mem _ (Submodule.add_mem _ (hstd _ (by omega) (by omega))
        (unit_sub_unit_mem (Nat.zero_le _) fun i h1 h2 =>
          (hstep i h1 (by omega)) ▸ hstd i h1 (by omega)))
  · intro j h1 h2
    have hmem : ∀ x ∈ xs, x ∈ Submodule.span ℤ {x | x ∈ xs} := fun x hx => Submodule.subset_span hx
    have hrun : ∀ i, 0 < i → i ≤ a + 1 → stepVec i ∈ Submodule.span ℤ {x | x ∈ xs} :=
      fun i h1 h2 => hmem _ (by
        simp only [xs, List.mem_append, List.mem_reverse]
        exact Or.inr (Or.inl (mem_stepRun.2 ⟨i, ⟨h1, by omega⟩, rfl⟩)))
    rcases (show j ≤ a + 1 ∨ j = a + 2 ∨ j = a + 3 ∨ j = a + 4 ∨ j = a + 5 by omega) with
      e | rfl | rfl | rfl | rfl
    · rw [hstep j h1 (by omega)]; exact hrun j h1 e
    · rw [e0]; simpa using Submodule.neg_mem _ (hmem _ (List.mem_cons_self ..))
    · have hl := hmem last (by simp [xs])
      rw [show stdVec σ (a + 3) = -last - (unit 0 - unit (a + 1)) by
        rw [e1, seg_succ (by omega), seg_self_succ]; simp only [last]; abel]
      exact Submodule.sub_mem _ (Submodule.neg_mem _ hl)
        (unit_sub_unit_mem (Nat.zero_le _) fun i h1 h2 => hrun i h1 h2)
    · rw [e2]; exact hmem _ (by simp [xs])
    · rw [e3]; simpa using Submodule.neg_mem _ (hmem (-(seg (a + 2) (a + 5) - unit (a + 5))) (by
      simp [xs]))
  · refine Or.inl ?_
    convert isBergeParameter_justRight_triangle_snd a using 2
    · simp [List.replicate_succ', List.append_assoc]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ',
        List.append_assoc]
      ring


end Greene
