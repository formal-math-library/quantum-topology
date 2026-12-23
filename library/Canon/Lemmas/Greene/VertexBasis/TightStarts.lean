/-
Starts of the expansions above a tight index.
-/
import Canon.Lemmas.Greene.VertexBasis.Augmented
import Canon.Lemmas.Greene.VertexBasis.Standard

/-!
# Starts of the expansions above a tight index

The three augmented pairs with which the expansions of Proposition 8.4 start: a tight index at
least two, a tight index `1` with a vector supported from `0` above it, and one without.

## Main statements

* `Greene.Tight.isAugmented_tightRun`, `isAugmented_tightFive`, `isAugmented_tightGap`.
-/

namespace Greene.Tight

open Finset Matrix

variable {n : ℕ}

/-- The start above a tight index `a + 2`. -/
theorem isAugmented_tightRun {a : ℕ} (han : a + 2 ≤ n) :
    IsAugmented (n := n) (a + 2) (a + 1) (-1) 1 [] (stepRun 2 a).reverse
      [-(unit 0 + seg 0 (a + 2) - unit (a + 2))] [stepVec 1] [(a : ℤ) + 4] [2, 2] := by
  refine ⟨by omega, by omega, by omega, by norm_num, one_mul 1, isChainList_singleton _, ?_, ?_,
    ?_, ?_,
    by simp, ?_, ?_, ?_⟩
  · refine (isChainList_reverse_stepRun_append (by omega) (by omega) (isChainList_singleton _)
      ?_ ?_ ?_).cons ?_ ?_
    all_goals
      simp only [List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
        Option.mem_some_iff, Option.not_mem_none, forall_eq', List.forall_mem_cons,
        forall_mem_head?_reverse_stepRun_append, forall_mem_tail_reverse_stepRun_append,
        forall_mem_head?_neg_reverse_stepRun_append, forall_mem_tail_neg_reverse_stepRun_append,
        List.nil_append, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    all_goals and_intros
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
        ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.nil_append, List.append_nil, List.forall_mem_append, List.forall_mem_cons,
      List.mem_reverse, forall_mem_stepRun, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
    and_intros
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
        ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.nil_append, List.forall_mem_append, List.forall_mem_cons, List.mem_reverse,
      forall_mem_stepRun, 
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    and_intros
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
        ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · refine ⟨_, [], rfl, ?_, by simp⟩
    simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
      ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.nil_append, List.forall_mem_cons, List.mem_reverse, forall_mem_stepRun,
      List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    and_intros
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
        ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.nil_append, List.mem_reverse, forall_mem_stepRun, List.not_mem_nil,
      IsEmpty.forall_iff,
      implies_true, and_true]
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
        ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · rw [norms_nil, List.nil_append, norms_reverse, norms_stepRun (by omega) (by omega),
      List.reverse_replicate, show ((a + 2 + 1 - (a + 1) : ℕ) : ℤ) = 2 by omega]
    have := isComplementary_singleton_replicate (a + 2)
    rw [show ((a + 2 : ℕ) : ℤ) + 2 = (a : ℤ) + 4 by omega, List.replicate_add] at this
    simpa [List.replicate_succ] using this

/-- The start above a tight index `1` with no vector supported from `0` above it. -/
theorem isAugmented_tightFive (hn : 2 ≤ n) :
    IsAugmented (n := n) 2 1 1 1 [] []
      [stepVec 2] [unit 0 + seg 0 1 - unit 1] [2] [] := by
  refine ⟨by omega, by omega, by omega, one_mul 1, one_mul 1, isChainList_singleton _, ?_, ?_,
    ?_, ?_,
    by simp, ?_, ?_, ?_⟩
  · refine (isChainList_singleton _).cons ?_ ?_
    all_goals
      simp only [List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
        Option.mem_some_iff, Option.not_mem_none, forall_eq', List.forall_mem_cons,
        forall_mem_head?_reverse_stepRun_append, forall_mem_tail_reverse_stepRun_append,
        forall_mem_head?_neg_reverse_stepRun_append, forall_mem_tail_neg_reverse_stepRun_append,
        List.nil_append, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    all_goals and_intros
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
        ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.nil_append, List.append_nil, List.forall_mem_append, List.forall_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    and_intros
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
        ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.nil_append, List.forall_mem_append, List.forall_mem_cons, 
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    and_intros
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
        ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · refine ⟨_, [], rfl, ?_, by simp⟩
    simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
      ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    and_intros
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
        ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.nil_append, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
        ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · rw [norms_nil, List.nil_append, show ((2 + 1 - 1 : ℕ) : ℤ) = 2 by omega]
    simpa using IsComplementary.base

/-- The start above a tight index `1` at a vector of index `a + 2` supported from `0`. -/
theorem isAugmented_tightGap {a : ℕ} (han : a + 2 ≤ n) :
    IsAugmented (n := n) (a + 2) (a + 1) 1 (-1) [] ((stepRun 2 a).reverse.map (-·))
      [seg 0 (a + 2) - unit (a + 2)] [-(unit 0 + seg 0 1 - unit 1)] [(a : ℤ) + 3, 2] [3] := by
  refine ⟨by omega, by omega, by omega, one_mul 1, by norm_num, isChainList_singleton _, ?_, ?_,
    ?_, ?_,
    by simp, ?_, ?_, ?_⟩
  · refine (isChainList_neg_reverse_stepRun_append (by omega) (by omega) (isChainList_singleton _)
      ?_ ?_ ?_).cons ?_ ?_
    all_goals
      simp only [List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
        Option.mem_some_iff, Option.not_mem_none, forall_eq', List.forall_mem_cons,
        forall_mem_head?_reverse_stepRun_append, forall_mem_tail_reverse_stepRun_append,
        forall_mem_head?_neg_reverse_stepRun_append, forall_mem_tail_neg_reverse_stepRun_append,
        List.nil_append, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    all_goals and_intros
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
        ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.nil_append, List.append_nil, List.forall_mem_append, List.forall_mem_cons,
      forall_mem_neg_reverse_stepRun, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    and_intros
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
        ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.nil_append, List.forall_mem_append, List.forall_mem_cons,
      forall_mem_neg_reverse_stepRun, 
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    and_intros
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
        ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · refine ⟨_, [], rfl, ?_, by simp⟩
    simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
      ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.nil_append, List.forall_mem_cons, forall_mem_neg_reverse_stepRun,
      List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    and_intros
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
        ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.nil_append, forall_mem_neg_reverse_stepRun, List.not_mem_nil,
      IsEmpty.forall_iff,
      implies_true, and_true]
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, neg_smul, if_true, if_false,
        ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · rw [norms_nil, List.nil_append, norms_map_neg, norms_reverse,
      norms_stepRun (by omega) (by omega),
      List.reverse_replicate, show ((a + 2 + 1 - (a + 1) : ℕ) : ℤ) = 2 by omega]
    have := isComplementary_singleton_replicate (a + 1)
    rw [show ((a + 1 : ℕ) : ℤ) + 2 = (a : ℤ) + 3 by omega, List.replicate_succ'] at this
    simpa using this.left_concat (init := 2 :: List.replicate a 2) (y := 2) (by simp)

end Greene.Tight
