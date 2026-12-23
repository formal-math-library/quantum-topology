/-
Vertex bases for Lemma 7.2(1).
-/
import Canon.Lemmas.Greene.BergeList.SmallFamilies
import Canon.Lemmas.Greene.VertexBasis.GappyVectors

/-!
# The gappy family of Lemma 7.2(1)

Its vertex basis and its parameters, of type IV.
-/

namespace Greene.Gappy

open Finset Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ} {g k j : ℕ}

/-- The vertex basis of Lemma 7.2(1). -/
def nothingBasis₁ (n a b c : ℕ) : List (Fin (n + 1) → ℤ) :=
  [seg 0 (a + 2) - unit (a + 2), stepVec (a + 3),
      -(unit 0 + unit (a + 2) + seg (a + 4) (a + b + 5) - unit (a + b + 5))] ++
    (stepRun 1 (a + 1) ++ (seg (a + 1) (a + 4) - unit (a + 4)) :: (stepRun (a + 5) b ++
      shortTail (a + b + 5) c))

-- the pairings of all pairs of pieces, each by linear arithmetic
set_option maxHeartbeats 1000000 in
/-- It is a chain. -/
theorem isChainList_nothingBasis₁ (a b c : ℕ) :
    IsChainList (nothingBasis₁ (a + b + 5 + c) a b c) := by
  simp only [List.cons_append, List.nil_append, nothingBasis₁]
  refine (((isChainList_stepRun_append le_rfl (by omega) ((isChainList_stepRun_append (by omega)
    (by omega) (isChainList_shortTail le_rfl) ?_ ?_ ?_).cons ?_ ?_) ?_ ?_ ?_).cons
      ?_ ?_).cons ?_ ?_).cons ?_ ?_
  all_goals
    simp only [shortTail, List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq',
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
theorem decoration_nothingBasis₁ (a b c : ℕ) :
    decoration (nothingBasis₁ (a + b + 5 + c) a b c) =
      [((a : ℤ) + 3, 1), (2, 0), ((b : ℤ) + 4, -1), (2, 1)] ++ (List.replicate a (2, 0) ++
        (4, 0) :: (List.replicate b (2, 0) ++ (tailTwos 3 c).map fun y => (y, (0 : ℤ)))) := by
  simp only [List.cons_append, List.nil_append, nothingBasis₁, stepRun_succ, decoration_append,
    decoration_cons,
    decoration_stepRun (n := a + b + 5 + c) (a := 2) (c := a) le_rfl (by omega),
    decoration_stepRun (n := a + b + 5 + c) (a := a + 5) (c := b) (by omega) (by omega),
    decoration_shortTail (n := a + b + 5 + c) (g := a + b + 5) (c := c) (by omega) le_rfl,
    List.cons.injEq, List.append_cancel_left_eq, Prod.mk.injEq, and_true]
  and_intros <;> simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
    (try split_ifs) <;> first | omega | contradiction

/-- **Lemma 7.2(1): a Berge basis.** -/
theorem HasOneGap.hasBergeBasis_of_isNothingShape₁ (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i)
    (hS : IsNothingShape₁ low g k j) (hT : HasShortTail low g n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hk, hj, hg, hbelow, l0, l1, l2, hmid⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, g = a + b + 5 := ⟨g - (a + 5), by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = a + b + 5 + c := ⟨n - (a + b + 5), by have := hG.1; omega⟩
  obtain rfl : k = a + 1 := by omega
  obtain rfl : j = a + 3 := by omega
  simp only [Nat.add_assoc, Nat.reduceAdd] at l1 l2
  have hrun : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i := fun i h1 h2 =>
    hG.stdVec_eq_stepVec hnt h1 (by omega) (by omega) (hbelow i h1 (by omega))
  have hmid' : ∀ i, a + 5 ≤ i → i < a + b + 5 → stdVec σ i = stepVec i := fun i h1 h2 =>
    hG.stdVec_eq_stepVec hnt (by omega) (by omega) (by omega) (hmid i (by omega) h2)
  have e0 : stdVec σ (a + 2) = seg 0 (a + 2) - unit (a + 2) := by
    rw [hG.stdVec_eq hnt (by omega) (by omega) (by omega), l0]
  have e1 : stdVec σ (a + 3) = stepVec (a + 3) :=
    hG.stdVec_eq_stepVec hnt (by omega) (by omega) (by omega) (by omega)
  have e2 : stdVec σ (a + 4) = seg (a + 1) (a + 4) - unit (a + 4) := by
    rw [hG.stdVec_eq hnt (by omega) (by omega) (by omega), show low (a + 4) = a + 1 by omega]
  let X : Fin (a + b + 5 + c + 1) → ℤ :=
    unit 0 + unit (a + 2) + seg (a + 4) (a + b + 5) - unit (a + b + 5)
  have hX : X = stdVec σ (a + b + 5) + (unit 0 - unit (a + 1)) + stepVec (a + 3) := by
    funext i
    simp only [X, hG.stdVec_gap hnt, stepVec, Pi.add_apply, Pi.sub_apply, seg_apply, unit_apply]
    split_ifs <;> omega
  refine HasBergeBasis.of_decoration h (isChainList_nothingBasis₁ a b c)
    (decoration_nothingBasis₁ a b c) ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    and_intros
    all_goals first
      | omega
      | exact fun x hx => two_le_of_mem_tailTwos (by norm_num) hx
      | simp
  · have hstd : ∀ i, 1 ≤ i → i ≤ a + b + 5 + c → stdVec σ i ∈
        Submodule.span ℤ {y | ∃ i, 1 ≤ i ∧ i ≤ a + b + 5 + c ∧ y = stdVec σ i} :=
      fun i h1 h2 => Submodule.subset_span ⟨i, h1, h2, rfl⟩
    simp only [nothingBasis₁, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, fun i h1 h2 => ?_, ?_, fun i h1 h2 => ?_,
      hG.shortTail_mem hnt hT rfl hstd⟩
    · exact e0 ▸ hstd _ (by omega) (by omega)
    · exact e1 ▸ hstd _ (by omega) (by omega)
    · rw [show unit 0 + unit (a + 2) + seg (a + 4) (a + b + 5) - unit (a + b + 5) = X from rfl, hX]
      exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (hstd _ (by omega) (by omega)) (unit_sub_unit_mem (Nat.zero_le _) fun i h1 h2 =>
          hrun i h1 h2 ▸ hstd i h1 (by omega))) (e1 ▸ hstd _ (by omega) (by omega)))
    · exact hrun i h1 (by omega) ▸ hstd i h1 (by omega)
    · exact e2 ▸ hstd _ (by omega) (by omega)
    · exact hmid' i h1 (by omega) ▸ hstd i (by omega) (by omega)
  · intro i h1 h2
    have hmem : ∀ y ∈ nothingBasis₁ (a + b + 5 + c) a b c,
        y ∈ Submodule.span ℤ {y | y ∈ nothingBasis₁ (a + b + 5 + c) a b c} := fun y hy =>
      Submodule.subset_span hy
    simp only [nothingBasis₁, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hmem ⊢
    obtain ⟨⟨m1, m2, m3⟩, m4, m5, m6, m7⟩ := hmem
    rcases (show i ≤ a + 1 ∨ i = a + 2 ∨ i = a + 3 ∨ i = a + 4 ∨ (a + 5 ≤ i ∧ i < a + b + 5) ∨
      i = a + b + 5 ∨ a + b + 5 < i by omega) with e | rfl | rfl | rfl | e | rfl | e
    · rw [hrun i h1 e]; exact m4 i h1 (by omega)
    · rwa [e0]
    · rwa [e1]
    · rwa [e2]
    · rw [hmid' i e.1 e.2]; exact m6 i e.1 (by omega)
    · rw [show stdVec σ (a + b + 5) = X - (unit 0 - unit (a + 1)) - stepVec (a + 3) by
        rw [hX]; abel]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (neg_mem_iff.1 m3)
        (unit_sub_unit_mem (Nat.zero_le _) fun i h1 h2 => m4 i h1 (by omega))) m2
    · exact hG.stdVec_mem_of_shortTail hnt hT rfl m7 e h2
  · refine Or.inl ?_
    convert isBergeParameter_gappy_nothing_fst a b c using 2
    · simp [Function.comp_def, List.replicate_succ]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero]
      try ring

end Greene.Gappy
