/-
Vertex bases for Proposition 7.5(1).
-/
import Canon.Lemmas.Greene.VertexBasis.GappyVectors
import Canon.Lemmas.Greene.VertexBasis.Square

/-!
# The family of Proposition 7.5(1)

Expansions up to the index `k + 1`, vectors of norm two and the gappy vector last: the two
branches of the expansions are set end to end, and the parameters are of type VII.
-/

namespace Greene

open Finset Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ}

/-- The basis with which the expansions of Proposition 7.5(1) start. -/
theorem isAugmented_square {a : ℕ} (han : a + 2 ≤ n) :
    IsAugmented (n := n) (a + 2) (a + 1) 1 1 [] (stepRun 2 a).reverse [seg 0 (a + 2) - unit (a + 2)]
      [stepVec 1] [(a : ℤ) + 3] [2] := by
  refine ⟨by omega, by omega, han, one_mul 1, one_mul 1, isChainList_singleton _, ?_, ?_, ?_, ?_,
    by simp, ?_, ?_, ?_⟩
  · refine (isChainList_reverse_stepRun_append (by omega) (by omega) (isChainList_singleton _)
      ?_ ?_ ?_).cons ?_ ?_
    all_goals
      simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq',
        List.forall_mem_cons, forall_mem_head?_reverse_stepRun_append,
        forall_mem_tail_reverse_stepRun_append, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
    all_goals and_intros
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, if_true, if_false,
      ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.nil_append, List.forall_mem_append, List.forall_mem_cons, List.mem_reverse,
      forall_mem_stepRun, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    and_intros
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.forall_mem_append, List.forall_mem_cons, List.mem_reverse,
      forall_mem_stepRun, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    and_intros
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · refine ⟨_, [], rfl, ?_, by simp⟩
    simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.nil_append, List.forall_mem_cons, List.mem_reverse,
      forall_mem_stepRun, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    and_intros
    all_goals intros
    all_goals simp (disch := omega) only [segment_rules, one_smul, if_true, if_false,
      ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · simp only [List.nil_append, List.mem_reverse, forall_mem_stepRun]
    intros
    simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · rw [norms_nil, List.nil_append, norms_reverse, norms_stepRun (by omega) (by omega),
      List.reverse_replicate, show ((a + 2 + 1 - (a + 1) : ℕ) : ℤ) = 2 by omega]
    have := isComplementary_singleton_replicate (a + 1)
    rwa [show ((a + 1 : ℕ) : ℤ) + 2 = (a : ℤ) + 3 by omega, List.replicate_succ'] at this

namespace Gappy

variable {g k j : ℕ}

/-- **Proposition 7.5(1): a Berge basis.** -/
theorem HasOneGap.hasBergeBasis_of_isNothingShape₂ (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i) (hgn : g = n)
    (hS : IsNothingShape₂ low g k j) : HasBergeBasis σ := by
  subst hgn
  obtain ⟨s, hs, hsk, rfl, hbelow, l0, hexp, hbig, hsmall⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, g = N + 1 := ⟨g - 1, by have := hG.2.2.2.1; omega⟩
  have hkN : k + 2 ≤ N := by have := hG.2.2.2.1; omega
  have hvec : ∀ i, 1 ≤ i → i ≤ N → stdVec σ i = seg (low i) i - unit i := fun i h1 h2 =>
    hG.stdVec_eq hnt h1 (by omega) (by omega)
  have hrun : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i := fun i h1 h2 =>
    hG.stdVec_eq_stepVec hnt h1 (by omega) (by omega) (hbelow i h1 (by omega))
  have e0 : stdVec σ (a + 2) = seg 0 (a + 2) - unit (a + 2) := by
    rw [hvec _ (by omega) (by omega), l0]
  obtain ⟨k', ε, δ, P, Q, E, F, α, β, hA, hsign, hbig', hrun', hends, hold, hback, hnew⟩ :=
    (isAugmented_square (n := N + 1) (a := a) (by omega)).exists_of_isExpansion (low := low) (by
      simp only [JustRight.Big]
      rw [show a + 1 + 1 = a + 2 by omega, l0]
      omega) (fun i h1 h2 => by omega) N (by omega) (by omega) fun i h1 h2 => by
        by_cases hi : i ≤ k + 1
        · exact hexp i h1 hi
        · exact Or.inl (hsmall i (by omega) (by omega))
  have hk' : k' = k := by
    have := hA.k_lt
    simp only [JustRight.Big] at hbig hbig'
    rcases Nat.lt_trichotomy k' k with e | e | e
    · have := hrun' (k + 1) (by omega) (by omega)
      omega
    · exact e
    · have := hsmall (k' + 1) (by omega) (by omega)
      omega
  subst k'
  obtain ⟨u, v, rfl, rfl, hfix, huv, hu, hv, hαβ⟩ : ∃ u v : Fin (N + 1 + 1) → ℤ, E = [u] ∧
      F = [v] ∧ (∀ x, x = u ∨ x = v ↔ x = stdVec σ (a + 2) ∨ x = stdVec σ 1) ∧ u ⬝ᵥ v = 0 ∧
      u ⬝ᵥ unit 0 = 1 ∧ v ⬝ᵥ unit 0 = 1 ∧ α = [u ⬝ᵥ u] ∧ β = [v ⬝ᵥ v] := by
    rw [e0, hrun 1 le_rfl (by omega)]
    rcases hends with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · refine ⟨_, _, rfl, rfl, fun x => Iff.rfl, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try simp only [List.cons.injEq, and_true]
      all_goals simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction
    · refine ⟨_, _, rfl, rfl, fun x => or_comm, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try simp only [List.cons.injEq, and_true]
      all_goals simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction
  obtain ⟨rfl, rfl⟩ := hαβ
  obtain ⟨h2, hk⟩ := hA.isBergeParameter_squareList le_rfl hu hv
  have hjoin : (seg k N - unit (N + 1) : Fin (N + 1 + 1) → ℤ) =
      stdVec σ (N + 1) + (unit (k + 1) - unit N) := by
    rw [hG.stdVec_gap hnt]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, seg_apply, unit_apply]
    split_ifs <;> omega
  refine HasBergeBasis.of_chain h (hA.isChainList_squareList le_rfl (hsign.trans (one_mul 1)) huv)
    h2 ?_ ?_ (Or.inl hk)
  · have hstd : ∀ i, 1 ≤ i → i ≤ N + 1 → stdVec σ i ∈
        Submodule.span ℤ {y | ∃ i, 1 ≤ i ∧ i ≤ N + 1 ∧ y = stdVec σ i} :=
      fun i h1 h2 => Submodule.subset_span ⟨i, h1, h2, rfl⟩
    have hfixed : ∀ x, x = u ∨ x = v →
        x ∈ Submodule.span ℤ {y | ∃ i, 1 ≤ i ∧ i ≤ N + 1 ∧ y = stdVec σ i} := fun x hx => by
      rcases (hfix x).1 hx with rfl | rfl <;> exact hstd _ (by omega) (by omega)
    have hPQ : ∀ x ∈ P ++ Q,
        x ∈ Submodule.span ℤ {y | ∃ i, 1 ≤ i ∧ i ≤ N + 1 ∧ y = stdVec σ i} := fun x hx => by
      rcases hback x hx with hx | ⟨i, c, hi, hiN, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 (List.mem_reverse.1 (by simpa using hx))
        exact hrun i (by omega) (by omega) ▸ hstd i (by omega) (by omega)
      · exact Submodule.smul_mem _ _ (hvec i (by omega) hiN ▸ hstd i (by omega) (by omega))
    intro x hx
    simp only [squareList, List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse,
      List.not_mem_nil, or_false] at hx
    rcases hx with ⟨y, hy | rfl, rfl⟩ | rfl | hx | rfl
    · exact Submodule.neg_mem _ (hPQ y (List.mem_append_right _ hy))
    · exact Submodule.neg_mem _ (hfixed _ (Or.inr rfl))
    · rw [hjoin]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _ (hstd _ (by omega) le_rfl)
        (unit_sub_unit_mem (by omega) fun i h1 h2 => ?_))
      exact hG.stdVec_eq_stepVec hnt (by omega) (by omega) (by omega)
        (hsmall i (by omega) (by omega)) ▸ hstd i (by omega) (by omega)
    · exact hPQ x (List.mem_append_left _ hx)
    · exact hfixed _ (Or.inl rfl)
  · have hmem : ∀ x, x ∈ P ++ Q ∨ x = u ∨ x = v →
        x ∈ Submodule.span ℤ {y | y ∈ squareList N k ε P Q u v} := fun x hx => by
      simp only [List.mem_append, or_assoc] at hx
      rcases hx with hx | hx | rfl | rfl
      · exact Submodule.subset_span (by simp [squareList, hx])
      · refine neg_mem_iff.1 (Submodule.subset_span ?_)
        simp only [Set.mem_ofPred_eq, squareList, List.mem_append, List.mem_map, List.mem_reverse]
        exact Or.inl ⟨x, Or.inl hx, rfl⟩
      · exact Submodule.subset_span (by simp [squareList])
      · refine neg_mem_iff.1 (Submodule.subset_span ?_)
        simp [squareList]
    have hlow : ∀ i, 1 ≤ i → i ≤ N →
        stdVec σ i ∈ Submodule.span ℤ {y | y ∈ squareList N k ε P Q u v} := fun i h1 h2 => by
      rcases (show i = 1 ∨ (2 ≤ i ∧ i ≤ a + 1) ∨ i = a + 2 ∨ a + 2 < i by omega) with
        rfl | hi | rfl | hi
      · exact hmem _ (Or.inr ((hfix _).2 (Or.inr rfl)))
      · refine hmem _ (Or.inl (hold _ ?_))
        rw [hrun i h1 hi.2]
        simpa [mem_stepRun] using ⟨i, ⟨hi.1, by omega⟩, rfl⟩
      · exact hmem _ (Or.inr ((hfix _).2 (Or.inl rfl)))
      · obtain ⟨c, hc, hx⟩ := hnew i hi h2
        have := Submodule.smul_mem _ c (hmem _ (Or.inl hx))
        rwa [smul_smul, hc, one_smul, ← hvec i h1 h2] at this
    intro i h1 h2
    rcases h2.lt_or_eq with hi | rfl
    · exact hlow i h1 (by omega)
    · have hw : (-ε) • ((-ε) • (seg k N - unit (N + 1) : Fin (N + 1 + 1) → ℤ)) ∈
          Submodule.span ℤ {y | y ∈ squareList N k ε P Q u v} :=
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp [squareList]))
      rw [smul_smul, neg_mul_neg, hA.eps_sq, one_smul] at hw
      rw [eq_sub_of_add_eq hjoin.symm]
      refine Submodule.sub_mem _ hw (unit_sub_unit_mem (by omega) fun i h1 h2 => ?_)
      exact hG.stdVec_eq_stepVec hnt (by omega) (by omega) (by omega)
        (hsmall i (by omega) (by omega)) ▸ hlow i (by omega) h2

end Gappy

end Greene
