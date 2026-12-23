/-
Vertex bases for Lemma 7.2(4).
-/
import Canon.Lemmas.Greene.BergeList.SmallFamilies
import Canon.Lemmas.Greene.VertexBasis.GappyVectors

/-!
# The gappy family of Lemma 7.2(4)

Its vertex basis and its parameters, of type V.
-/

namespace Greene.Gappy

open Finset Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ} {g k j : ℕ}

/-- The vertex basis of Lemma 7.2(4). -/
def nothingBasis₄ (n a b c : ℕ) : List (Fin (n + 1) → ℤ) :=
  -(seg 1 (a + 3) - unit (a + 3)) :: -stepVec 1 ::
    -(unit 1 + seg (a + 3) (a + b + 5) - unit (a + b + 5)) :: (seg 0 2 - unit 2) ::
      (stepRun 3 a ++ (seg (a + 2) (a + 4) - unit (a + 4)) ::
        (stepRun (a + 5) b ++ shortTail (a + b + 5) c))

-- the pairings of all pairs of pieces, each by linear arithmetic
set_option maxHeartbeats 1000000 in
/-- It is a chain. -/
theorem isChainList_nothingBasis₄ (a b c : ℕ) :
    IsChainList (nothingBasis₄ (a + b + 5 + c) a b c) := by
  refine (((((isChainList_stepRun_append (by omega) (by omega) ((isChainList_stepRun_append
    (by omega) (by omega) (isChainList_shortTail le_rfl) ?_ ?_ ?_).cons ?_ ?_) ?_ ?_ ?_).cons
      ?_ ?_).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_)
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
theorem decoration_nothingBasis₄ (a b c : ℕ) :
    decoration (nothingBasis₄ (a + b + 5 + c) a b c) =
      ((a : ℤ) + 3, 0) :: (2, -1) :: ((b : ℤ) + 4, 0) :: (3, 1) :: (List.replicate a (2, 0) ++
        (3, 0) :: (List.replicate b (2, 0) ++ (tailTwos 3 c).map fun y => (y, (0 : ℤ)))) := by
  simp only [nothingBasis₄, decoration_append, decoration_cons,
    decoration_stepRun (n := a + b + 5 + c) (a := 3) (c := a) (by omega) (by omega),
    decoration_stepRun (n := a + b + 5 + c) (a := a + 5) (c := b) (by omega) (by omega),
    decoration_shortTail (n := a + b + 5 + c) (g := a + b + 5) (c := c) (by omega) le_rfl,
    List.cons.injEq, List.append_cancel_left_eq, Prod.mk.injEq, and_true]
  and_intros <;> simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
    (try split_ifs) <;> first | omega | contradiction

/-- **Lemma 7.2(4): a Berge basis.** -/
theorem HasOneGap.hasBergeBasis_of_isNothingShape₄ (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i)
    (hS : IsNothingShape₄ low g k j) (hT : HasShortTail low g n) : HasBergeBasis σ := by
  obtain ⟨hk, hjg, l1, l2, hlow, l3, l4, hmid⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 3 := ⟨j - 3, by have := hG.2.2.1; omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, g = a + b + 5 := ⟨g - (a + 5), by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = a + b + 5 + c := ⟨n - (a + b + 5), by have := hG.1; omega⟩
  subst hk
  simp only [Nat.add_assoc, Nat.reduceAdd] at l3 l4
  have hrun : ∀ i, 3 ≤ i → i ≤ a + 2 → stdVec σ i = stepVec i := fun i h1 h2 =>
    hG.stdVec_eq_stepVec hnt (by omega) (by omega) (by omega) (hlow i h1 (by omega))
  have hmid' : ∀ i, a + 5 ≤ i → i < a + b + 5 → stdVec σ i = stepVec i := fun i h1 h2 =>
    hG.stdVec_eq_stepVec hnt (by omega) (by omega) (by omega) (hmid i (by omega) h2)
  have e1 : stdVec σ 1 = stepVec 1 :=
    hG.stdVec_eq_stepVec hnt le_rfl (by omega) (by omega) (by omega)
  have e2 : stdVec σ 2 = seg 0 2 - unit 2 := by
    rw [hG.stdVec_eq hnt (by omega) (by omega) (by omega), l2]
  have e3 : stdVec σ (a + 3) = seg 1 (a + 3) - unit (a + 3) := by
    rw [hG.stdVec_eq hnt (by omega) (by omega) (by omega), l3]
  have e4 : stdVec σ (a + 4) = seg (a + 2) (a + 4) - unit (a + 4) := by
    rw [hG.stdVec_eq hnt (by omega) (by omega) (by omega), show low (a + 4) = a + 2 by omega]
  have e5 := hG.stdVec_gap hnt
  refine HasBergeBasis.of_decoration h (isChainList_nothingBasis₄ a b c)
    (decoration_nothingBasis₄ a b c) ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    and_intros
    all_goals first
      | omega
      | exact fun x hx => two_le_of_mem_tailTwos (by norm_num) hx
      | simp
  · have hstd : ∀ i, 1 ≤ i → i ≤ a + b + 5 + c → stdVec σ i ∈
        Submodule.span ℤ {y | ∃ i, 1 ≤ i ∧ i ≤ a + b + 5 + c ∧ y = stdVec σ i} :=
      fun i h1 h2 => Submodule.subset_span ⟨i, h1, h2, rfl⟩
    simp only [nothingBasis₄, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      neg_mem_iff]
    exact ⟨e3 ▸ hstd _ (by omega) (by omega), e1 ▸ hstd _ (by omega) (by omega),
      e5 ▸ hstd _ (by omega) (by omega), e2 ▸ hstd _ (by omega) (by omega),
      fun i h1 h2 => hrun i h1 (by omega) ▸ hstd i (by omega) (by omega),
      e4 ▸ hstd _ (by omega) (by omega),
      fun i h1 h2 => hmid' i h1 (by omega) ▸ hstd i (by omega) (by omega),
      hG.shortTail_mem hnt hT rfl hstd⟩
  · intro i h1 h2
    have hmem : ∀ y ∈ nothingBasis₄ (a + b + 5 + c) a b c,
        y ∈ Submodule.span ℤ {y | y ∈ nothingBasis₄ (a + b + 5 + c) a b c} := fun y hy =>
      Submodule.subset_span hy
    simp only [nothingBasis₄, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      neg_mem_iff] at hmem ⊢
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hmem
    rcases (show i = 1 ∨ i = 2 ∨ (3 ≤ i ∧ i ≤ a + 2) ∨ i = a + 3 ∨ i = a + 4 ∨
      (a + 5 ≤ i ∧ i < a + b + 5) ∨ i = a + b + 5 ∨ a + b + 5 < i by omega) with
      rfl | rfl | e | rfl | rfl | e | rfl | e
    · rwa [e1]
    · rwa [e2]
    · rw [hrun i e.1 e.2]; exact m5 i e.1 (by omega)
    · rwa [e3]
    · rwa [e4]
    · rw [hmid' i e.1 e.2]; exact m7 i e.1 (by omega)
    · rwa [e5]
    · exact hG.stdVec_mem_of_shortTail hnt hT rfl m8 e h2
  · refine Or.inl ?_
    convert isBergeParameter_gappy_nothing_fourth a b c using 2
    · simp [Function.comp_def]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero]
      try ring

end Greene.Gappy
