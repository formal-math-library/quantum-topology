/-
Vertex bases for Proposition 8.4.
-/
import Canon.Lemmas.Greene.VertexBasis.Branches
import Canon.Lemmas.Greene.VertexBasis.TightParameters
import Canon.Lemmas.Greene.VertexBasis.TightStarts
import Canon.Lemmas.Greene.VertexBasis.TightVectors

/-!
# The family of Proposition 8.4

Norm two below the tight index and expansions above it: the parameters are of types I and II.

## Main statements

* `Greene.Tight.hasBergeBasis_of_isExpandedShape`.
-/

namespace Greene.Tight

open Finset Matrix Gappy

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ}

/-- A tight index at least two. -/
theorem hasBergeBasis_expanded_run (h : IsChangemaker σ) {a : ℕ} (han : a + 2 ≤ n)
    (htight : stdVec σ (a + 2) = unit 0 + seg 0 (a + 2) - unit (a + 2))
    (hbelow : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i)
    (hvec : ∀ j, a + 2 < j → j ≤ n → stdVec σ j = seg (low j) j - unit j)
    (hsmall : JustRight.SmallBelow low (a + 2))
    (hexp : ∀ j, a + 2 < j → j ≤ n → IsTightExpansion low (a + 2) j) : HasBergeBasis σ := by
  classical
  set low' : ℕ → ℕ := fun i => if i = a + 2 then 0 else low i with hlow'
  have hne : ∀ i, i ≠ a + 2 → low' i = low i := fun i hi => if_neg hi
  have hself : low' (a + 2) = 0 := if_pos rfl
  refine (isAugmented_tightRun han).hasBergeBasis (low := low') h (by
      simp only [JustRight.Big]
      rw [show a + 1 + 1 = a + 2 from rfl, hself]
      omega) (fun i h1 h2 => by omega) (fun j hj hjn => ?_)
    (fun j hj hjn => by rw [hvec j hj hjn, hne j (by omega)]) (by simp) (by simp) ?_ ?_ ?_
    (fun _ _ _ _ _ _ _ _ _ hA hends => parameter_tightRun han hA hends)
  · simp only [JustRight.IsExpansion, JustRight.Big]
    rw [hne j (by omega)]
    rcases hexp j hj hjn with e | ⟨hb, hb', hbet⟩ | ⟨e, -⟩
    · exact Or.inl e
    · simp only [JustRight.Big] at hb hb'
      have hl : a + 2 ≤ low j + 1 := by
        rcases hb' with e | e
        · omega
        · by_contra hl
          have := hsmall (low j + 1) (by omega) (by omega)
          omega
      refine Or.inr ⟨hb, ?_, fun i h1 h2 => by rw [hne i (by omega)]; exact hbet i h1 h2⟩
      rcases eq_or_ne (low j + 1) (a + 2) with e | e
      · rw [e, hself]
        omega
      · rw [hne _ e]
        exact hb'.resolve_left e
    · omega
  · refine (isChainList_singleton _).cons ?_ (by simp)
    simp only [List.nil_append, List.reverse_singleton, List.head?_cons, Option.mem_some_iff,
      forall_eq']
    simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · have hstd : ∀ i, 1 ≤ i → i ≤ n → stdVec σ i ∈
        Submodule.span ℤ {y | ∃ i, 1 ≤ i ∧ i ≤ n ∧ y = stdVec σ i} :=
      fun i h1 h2 => Submodule.subset_span ⟨i, h1, h2, rfl⟩
    simp only [List.nil_append, List.forall_mem_append, List.forall_mem_cons, List.mem_reverse,
      forall_mem_stepRun, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      neg_mem_iff]
    exact ⟨fun i h1 h2 => hbelow i (by omega) (by omega) ▸ hstd i (by omega) (by omega),
      htight ▸ hstd _ (by omega) han, hbelow 1 le_rfl (by omega) ▸ hstd 1 le_rfl (by omega)⟩
  · intro j h1 h2
    rcases (show j = 1 ∨ (2 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 by omega) with rfl | hj | rfl
    · rw [hbelow 1 le_rfl (by omega)]
      exact Submodule.subset_span (by simp)
    · rw [hbelow j h1 hj.2]
      exact Submodule.subset_span (List.mem_append_left _
        (by simpa [mem_stepRun] using ⟨j, ⟨hj.1, by omega⟩, rfl⟩))
    · rw [htight]
      exact neg_mem_iff.1 (Submodule.subset_span (by simp))

/-- A tight index `1`. -/
theorem hasBergeBasis_expanded_one (h : IsChangemaker σ) (hn : 1 ≤ n)
    (htight : stdVec σ 1 = unit 0 + seg 0 1 - unit 1)
    (hvec : ∀ j, 1 < j → j ≤ n → stdVec σ j = seg (low j) j - unit j)
    (hexp : ∀ j, 1 < j → j ≤ n → IsTightExpansion low 1 j) : HasBergeBasis σ := by
  classical
  have hstd : ∀ i, 1 ≤ i → i ≤ n → stdVec σ i ∈
      Submodule.span ℤ {y | ∃ i, 1 ≤ i ∧ i ≤ n ∧ y = stdVec σ i} :=
    fun i h1 h2 => Submodule.subset_span ⟨i, h1, h2, rfl⟩
  have hstep : ∀ j, 1 < j → j ≤ n → low j + 1 = j → stdVec σ j = stepVec j := fun j h1 h2 hs => by
    rw [hvec j h1 h2, stepVec, show low j = j - 1 by omega]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel, seg_self_succ]
  by_cases hgap : ∃ j, 1 < j ∧ j ≤ n ∧ low j = 0
  · obtain ⟨m, hm, hmn, lm⟩ := hgap
    obtain ⟨a, rfl⟩ : ∃ a, m = a + 2 := ⟨m - 2, by omega⟩
    have hrun : ∀ i, 1 < i → i < a + 2 → low i + 1 = i := fun i h1 h2 => by
      rcases hexp _ hm hmn with e | ⟨-, -, e⟩ | ⟨-, -, e, -⟩
      · omega
      · exact e i (by omega) h2
      · omega
    refine (isAugmented_tightGap hmn).hasBergeBasis (low := low) h (by
        simp only [JustRight.Big]
        rw [show a + 1 + 1 = a + 2 from rfl, lm]
        omega) (fun i h1 h2 => by omega) (fun j hj hjn => ?_)
      (fun j hj hjn => hvec j (by omega) hjn) (by simp) (by simp) ?_ ?_ ?_
      (fun _ _ _ _ _ _ _ _ _ hA hends => parameter_tightGap hmn hA hends)
    · rcases hexp j (by omega) hjn with e | ⟨hb, hb', hbet⟩ | ⟨-, hb, hl, hbet⟩
      · exact Or.inl e
      · refine Or.inr ⟨hb, hb'.resolve_left fun e => ?_, hbet⟩
        have := hbet (a + 2) (by omega) hj
        omega
      · have := hbet (a + 2) hm hj
        omega
    · refine (isChainList_singleton _).cons ?_ (by simp)
      simp only [List.reverse_singleton, List.head?_cons, Option.mem_some_iff,
        forall_eq']
      simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction
    · have e0 : stdVec σ (a + 2) = seg 0 (a + 2) - unit (a + 2) := by rw [hvec _ hm hmn, lm]
      simp only [List.nil_append, List.forall_mem_append, List.forall_mem_cons,
        forall_mem_neg_reverse_stepRun, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, neg_mem_iff]
      exact ⟨fun i h1 h2 => hstep i (by omega) (by omega) (hrun i (by omega) (by omega)) ▸
          hstd i (by omega) (by omega),
        e0 ▸ hstd _ (by omega) hmn, htight ▸ hstd 1 le_rfl hn⟩
    · intro j h1 h2
      rcases (show j = 1 ∨ (2 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 by omega) with rfl | hj | rfl
      · rw [htight]
        exact neg_mem_iff.1 (Submodule.subset_span (by simp))
      · rw [hstep j hj.1 (by omega) (hrun j hj.1 (by omega))]
        refine neg_mem_iff.1 (Submodule.subset_span (List.mem_append_left _ ?_))
        simpa [mem_stepRun] using ⟨j, ⟨hj.1, by omega⟩, rfl⟩
      · rw [hvec _ hm hmn, lm]
        exact Submodule.subset_span (by simp)
  push Not at hgap
  rcases hn.eq_or_lt with rfl | hn2
  · refine HasBergeBasis.of_decoration h (xs := [unit 0 + seg 0 1 - unit 1]) (d := [(5, 2)])
      (isChainList_singleton _) ?_ (by simp) ?_ ?_ (Or.inl ?_)
    · simp only [decoration_cons, decoration_nil, List.cons.injEq, Prod.mk.injEq, and_true]
      constructor <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction)
    · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact htight ▸ hstd 1 le_rfl le_rfl
    · intro j h1 h2
      obtain rfl : j = 1 := by omega
      rw [htight]
      exact Submodule.subset_span (by simp)
    · exact IsBergeI.isBergeParameter
        ⟨3, by norm_num, by simp [weightSum_cons], by
          rw [show weightSum [] [((5 : ℤ), (2 : ℤ))] = 2 by simp [weightSum_cons]]
          exact ⟨1, -1, by norm_num⟩, Or.inr (by simp [weightSum_cons, num_cons])⟩
  have l2 : low 2 + 1 = 2 := by
    rcases hexp 2 one_lt_two hn2 with e | ⟨hb, -⟩ | ⟨-, hb, -⟩
    · exact e
    all_goals
      simp only [JustRight.Big] at hb
      exact absurd (by omega) (hgap 2 one_lt_two hn2)
  set low' : ℕ → ℕ := fun i => if i = 2 then 0 else low i with hlow'
  have hne : ∀ i, i ≠ 2 → low' i = low i := fun i hi => if_neg hi
  refine (isAugmented_tightFive hn2).hasBergeBasis (low := low') h
    (by simp [JustRight.Big, hlow']) (fun i h1 h2 => by omega) (fun j hj hjn => ?_)
    (fun j hj hjn => by rw [hvec j (by omega) hjn, hne j (by omega)]) (by simp) (by simp) ?_ ?_ ?_
    (fun _ _ _ _ _ _ _ _ _ hA hends => parameter_tightFive hn2 hA hends)
  · simp only [JustRight.IsExpansion, JustRight.Big]
    rw [hne j (by omega)]
    have hl0 := hgap j (by omega) hjn
    rcases hexp j (by omega) hjn with e | ⟨hb, hb', hbet⟩ | ⟨-, hb, hl, hbet⟩
    · exact Or.inl e
    · simp only [JustRight.Big] at hb hb'
      refine Or.inr ⟨hb, ?_, fun i h1 h2 => by rw [hne i (by omega)]; exact hbet i h1 h2⟩
      rcases eq_or_ne (low j + 1) 2 with e | e
      · rw [e, show low' 2 = 0 from if_pos rfl]
      · rw [hne _ e]
        exact hb'.resolve_left (by omega)
    · simp only [JustRight.Big] at hb
      exact Or.inr ⟨hb, by rw [hl, show low' (1 + 1) = 0 from if_pos rfl],
        fun i h1 h2 => by rw [hne i (by omega)]; exact hbet i (by omega) h2⟩
  · refine (isChainList_singleton _).cons ?_ (by simp)
    simp only [List.reverse_singleton, List.head?_cons, Option.mem_some_iff, forall_eq']
    simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.nil_append, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨hstep 2 one_lt_two hn2 l2 ▸ hstd 2 (by omega) hn2, htight ▸ hstd 1 le_rfl (by omega)⟩
  · intro j h1 h2
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · rw [htight]
      exact Submodule.subset_span (by simp)
    · rw [hstep 2 one_lt_two hn2 l2]
      exact Submodule.subset_span (by simp)

/-- **Proposition 8.4: a Berge basis.** -/
theorem hasBergeBasis_of_isExpandedShape (h : IsChangemaker σ) {T : Idx n} (hT : IsTightAt σ T)
    (hnt : ∀ i : Idx n, i ≠ T → ¬ IsTightAt σ i)
    (hS : IsExpandedShape (supports σ) ((T : Fin (n + 1)) : ℕ) n) : HasBergeBasis σ := by
  have htight := stdVec_tight hT
  have ht1 : 1 ≤ ((T : Fin (n + 1)) : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 T.2)
  have htn : ((T : Fin (n + 1)) : ℕ) ≤ n := Nat.lt_succ_iff.1 (T : Fin (n + 1)).isLt
  obtain ⟨low, hbelow, hexp, hJ⟩ := hS
  have hvec0 := fun j => @JustRightExcept.stdVec_eq _ _ _ _ hJ hnt j
  have hstep0 := fun j => @JustRightExcept.stdVec_eq_stepVec _ _ _ _ hJ hnt j
  generalize ((T : Fin (n + 1)) : ℕ) = t at *
  rcases ht1.eq_or_lt with rfl | ht
  · exact hasBergeBasis_expanded_one h htn htight
      (fun j h1 h2 => hvec0 j (by omega) h2 (by omega)) hexp
  obtain ⟨a, rfl⟩ : ∃ a, t = a + 2 := ⟨t - 2, by omega⟩
  exact hasBergeBasis_expanded_run h htn htight
    (fun i h1 h2 => hstep0 i h1 (by omega) (by omega) (hbelow i h1 (by omega)))
    (fun j h1 h2 => hvec0 j (by omega) h2 (by omega)) hbelow hexp

end Greene.Tight
