/-
Vertex bases for Lemma 7.3(2).
-/
import Canon.Lemmas.Greene.BergeList.SmallFamilies
import Canon.Lemmas.Greene.VertexBasis.GappyVectors

/-!
# The gappy family of Lemma 7.3(2)

Its vertex basis and its parameters, of type III.
-/

namespace Greene.Gappy

open Finset Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ} {g k j : ℕ}

/-- The vertex basis of Lemma 7.3(2). -/
def baseBasis₂ (n a c : ℕ) : List (Fin (n + 1) → ℤ) :=
  stepVec 1 :: (unit 1 + seg 3 (a + 4) - unit (a + 4)) :: -(seg 0 2 - unit 2) ::
    (seg 0 3 - unit 3) :: (stepRun 4 a ++ shortTail (a + 4) c)

-- the pairings of all pairs of pieces, each by linear arithmetic
set_option maxHeartbeats 1000000 in
/-- It is a chain. -/
theorem isChainList_baseBasis₂ (a c : ℕ) : IsChainList (baseBasis₂ (a + 4 + c) a c) := by
  refine ((((isChainList_stepRun_append (by omega) (by omega) (isChainList_shortTail le_rfl)
    ?_ ?_ ?_).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_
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
theorem decoration_baseBasis₂ (a c : ℕ) :
    decoration (baseBasis₂ (a + 4 + c) a c) =
      (2, 1) :: ((a : ℤ) + 3, 0) :: (3, -1) :: (4, 1) :: (List.replicate a (2, 0) ++
        (tailTwos 3 c).map fun y => (y, (0 : ℤ))) := by
  simp only [baseBasis₂, decoration_append, decoration_cons,
    decoration_stepRun (n := a + 4 + c) (a := 4) (c := a) (by omega) (by omega),
    decoration_shortTail (n := a + 4 + c) (g := a + 4) (c := c) (by omega) le_rfl,
    List.cons.injEq, List.append_cancel_left_eq, Prod.mk.injEq, and_true]
  and_intros <;> simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
    (try split_ifs) <;> first | omega | contradiction

/-- **Lemma 7.3(2): a Berge basis.** -/
theorem HasOneGap.hasBergeBasis_of_isBaseShape₂ (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i)
    (hS : IsBaseShape₂ low g k j) (hT : HasShortTail low g n) : HasBergeBasis σ := by
  obtain ⟨hk, hj, l1, l2, l3, hmid⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, g = a + 4 := ⟨g - 4, by have := hG.2.2.2.1; omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = a + 4 + c := ⟨n - (a + 4), by have := hG.1; omega⟩
  subst hk hj
  have hmid' : ∀ i, 4 ≤ i → i < a + 4 → stdVec σ i = stepVec i := fun i h1 h2 =>
    hG.stdVec_eq_stepVec hnt (by omega) (by omega) (by omega) (hmid i h1 h2)
  have e1 : stdVec σ 1 = stepVec 1 :=
    hG.stdVec_eq_stepVec hnt le_rfl (by omega) (by omega) (by omega)
  have e2 : stdVec σ 2 = seg 0 2 - unit 2 := by
    rw [hG.stdVec_eq hnt (by omega) (by omega) (by omega), l2]
  have e3 : stdVec σ 3 = seg 0 3 - unit 3 := by
    rw [hG.stdVec_eq hnt (by omega) (by omega) (by omega), l3]
  have e4 := hG.stdVec_gap hnt
  refine HasBergeBasis.of_decoration h (isChainList_baseBasis₂ a c)
    (decoration_baseBasis₂ a c) ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    and_intros
    all_goals first
      | omega
      | exact fun x hx => two_le_of_mem_tailTwos (by norm_num) hx
      | simp
  · have hstd : ∀ i, 1 ≤ i → i ≤ a + 4 + c → stdVec σ i ∈
        Submodule.span ℤ {y | ∃ i, 1 ≤ i ∧ i ≤ a + 4 + c ∧ y = stdVec σ i} :=
      fun i h1 h2 => Submodule.subset_span ⟨i, h1, h2, rfl⟩
    simp only [baseBasis₂, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      neg_mem_iff]
    exact ⟨e1 ▸ hstd _ (by omega) (by omega), e4 ▸ hstd _ (by omega) (by omega),
      e2 ▸ hstd _ (by omega) (by omega), e3 ▸ hstd _ (by omega) (by omega),
      fun i h1 h2 => hmid' i h1 (by omega) ▸ hstd i (by omega) (by omega),
      hG.shortTail_mem hnt hT rfl hstd⟩
  · intro i h1 h2
    have hmem : ∀ y ∈ baseBasis₂ (a + 4 + c) a c,
        y ∈ Submodule.span ℤ {y | y ∈ baseBasis₂ (a + 4 + c) a c} := fun y hy =>
      Submodule.subset_span hy
    simp only [baseBasis₂, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      neg_mem_iff] at hmem ⊢
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hmem
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ (4 ≤ i ∧ i < a + 4) ∨ i = a + 4 ∨ a + 4 < i by omega)
      with rfl | rfl | rfl | e | rfl | e
    · rwa [e1]
    · rwa [e2]
    · rwa [e3]
    · rw [hmid' i e.1 e.2]; exact m5 i e.1 (by omega)
    · rwa [e4]
    · exact hG.stdVec_mem_of_shortTail hnt hT rfl m6 e h2
  · refine Or.inl ?_
    convert isBergeParameter_gappy_expanded_snd a c using 2
    · simp [Function.comp_def]
    · simp [weightSum_append, weightSum_cons, weightSum_eq_zero]
      try ring

end Greene.Gappy
