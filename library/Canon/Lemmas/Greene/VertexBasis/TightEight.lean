/-
Vertex bases for Proposition 8.3.
-/
import Canon.Lemmas.Greene.VertexBasis.GappySquare
import Canon.Lemmas.Greene.VertexBasis.SquareGlue
import Canon.Lemmas.Greene.VertexBasis.TightVectors

/-!
# The family of Proposition 8.3

Expansions below the tight index, which is the last one: the two branches of the expansions are
glued end to end, and the parameters are of type VIII.

## Main statements

* `Greene.Tight.hasBergeBasis_of_isEightShape`.
-/

namespace Greene.Tight

open Finset Matrix Gappy

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- **Proposition 8.3: a Berge basis.** -/
theorem hasBergeBasis_of_isEightShape (h : IsChangemaker σ) {T : Idx n} (hT : IsTightAt σ T)
    (hnt : ∀ i : Idx n, i ≠ T → ¬ IsTightAt σ i)
    (hS : IsEightShape (supports σ) ((T : Fin (n + 1)) : ℕ) n) : HasBergeBasis σ := by
  have htight := stdVec_tight hT
  obtain ⟨low, s, hs, hst, hnt', hbelow, l0, hexp, hJ⟩ := hS
  have hvec0 := fun j => @JustRightExcept.stdVec_eq _ _ _ _ hJ hnt j
  have hstep0 := fun j => @JustRightExcept.stdVec_eq_stepVec _ _ _ _ hJ hnt j
  generalize ((T : Fin (n + 1)) : ℕ) = t at *
  subst hnt'
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hvec : ∀ i, 1 ≤ i → i ≤ N → stdVec σ i = seg (low i) i - unit i := fun i h1 h2 =>
    hvec0 i h1 (by omega) (by omega)
  have hrun : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i := fun i h1 h2 =>
    hstep0 i h1 (by omega) (by omega) (hbelow i h1 (by omega))
  have e0 : stdVec σ (a + 2) = seg 0 (a + 2) - unit (a + 2) := by
    rw [hvec _ (by omega) (by omega), l0]
  obtain ⟨k, ε, δ, P, Q, E, F, α, β, hA, hsign, hbig, hrun', hends, hold, hback, hnew⟩ :=
    (isAugmented_square (n := N + 1) (a := a) (by omega)).exists_of_isExpansion (low := low) (by
      simp only [JustRight.Big]
      rw [show a + 1 + 1 = a + 2 by omega, l0]
      omega) (fun i h1 h2 => by omega) N (by omega) (by omega) fun i h1 h2 => hexp i h1 (by omega)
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
  obtain ⟨h2, hk⟩ := hA.isBergeParameter_squareGlueList le_rfl hu hv
  have hjoin : (seg k (N + 1) + unit N - unit (N + 1) : Fin (N + 1 + 1) → ℤ) =
      stdVec σ (N + 1) + (unit N - unit 0 - seg 0 k) := by
    rw [htight]
    have := hA.k_lt
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, seg_apply, unit_apply]
    split_ifs <;> omega
  have hD : ∀ S : Submodule ℤ (Fin (N + 1 + 1) → ℤ), (∀ i, 1 ≤ i → i ≤ N → stdVec σ i ∈ S) →
      unit N - unit 0 - seg 0 k ∈ S := fun S hmem => by
    have hle : ∀ {x y : ℕ}, x ≤ y → y ≤ N → (∀ i, x < i → i ≤ y → low i + 1 = i) →
        (unit x - unit y : Fin (N + 1 + 1) → ℤ) ∈ S := fun hxy hy hsm =>
      unit_sub_unit_mem hxy fun i h1 h2 =>
        hstep0 i (by omega) (by omega) (by omega) (hsm i h1 h2) ▸ hmem i (by omega) (by omega)
    have hbase : ∀ M, M + 1 ≤ N → JustRight.Big low (M + 1) →
        (unit (M + 1) - unit 0 - seg 0 M : Fin (N + 1 + 1) → ℤ) ∈ S := by
      intro M
      induction M using Nat.strong_induction_on with
      | _ M ih =>
        intro hMN hM
        simp only [JustRight.Big] at hM
        rcases Nat.lt_or_ge (M + 1) (a + 2) with hlt | hge
        · have := hbelow (M + 1) (by omega) hlt
          omega
        rcases hge.eq_or_lt with he | hlt
        · obtain rfl : M = a + 1 := by omega
          have h1 := hle (x := 0) (y := a + 1) (by omega) (by omega) fun i h1 h2 =>
            hbelow i (by omega) (by omega)
          rw [show (unit (a + 1 + 1) - unit 0 - seg 0 (a + 1) : Fin (N + 1 + 1) → ℤ) =
            -stdVec σ (a + 2) - (unit 0 - unit (a + 1)) by
              rw [e0, seg_succ (show 0 ≤ a + 1 by omega), show a + 1 + 1 = a + 2 from rfl]
              abel]
          exact Submodule.sub_mem _ (Submodule.neg_mem _ (hmem _ (by omega) (by omega))) h1
        obtain ⟨-, hb, hbet⟩ := (hexp (M + 1) hlt (by omega)).resolve_left (by omega)
        simp only [JustRight.Big] at hb
        have h1 := ih (low (M + 1)) (by omega) (by omega) (by simpa [JustRight.Big] using hb)
        have h2 := hle (x := low (M + 1) + 1) (y := M) (by omega) (by omega) fun i h1 h2 =>
          hbet i h1 (by omega)
        rw [show (unit (M + 1) - unit 0 - seg 0 M : Fin (N + 1 + 1) → ℤ) = -stdVec σ (M + 1) +
          (unit (low (M + 1) + 1) - unit 0 - seg 0 (low (M + 1))) -
            (unit (low (M + 1) + 1) - unit M) by
              rw [hvec (M + 1) (by omega) hMN]
              funext i
              simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, seg_apply, unit_apply]
              split_ifs <;> omega]
        exact Submodule.sub_mem _ (Submodule.add_mem _
          (Submodule.neg_mem _ (hmem _ (by omega) hMN)) h1) h2
    have := hA.k_lt
    have := hbase k (by omega) hbig
    rw [show (unit N - unit 0 - seg 0 k : Fin (N + 1 + 1) → ℤ) =
      unit (k + 1) - unit 0 - seg 0 k - (unit (k + 1) - unit N) by abel]
    exact Submodule.sub_mem _ this (hle (by omega) le_rfl hrun')
  refine HasBergeBasis.of_chain h (hA.isChainList_squareGlueList le_rfl (hsign.trans (one_mul 1))
    huv)
    h2 ?_ ?_ (Or.inr hk)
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
    simp only [squareGlueList, List.mem_append, List.mem_cons, List.mem_reverse,
      List.not_mem_nil, or_false] at hx
    rcases hx with (hy | rfl) | rfl | hx | rfl
    · exact hPQ x (List.mem_append_right _ hy)
    · exact hfixed _ (Or.inr rfl)
    · rw [hjoin]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hstd _ (by omega) le_rfl)
        (hD _ fun i h1 h2 => hstd i h1 (by omega)))
    · exact hPQ x (List.mem_append_left _ hx)
    · exact hfixed _ (Or.inl rfl)
  · have hmem : ∀ x, x ∈ P ++ Q ∨ x = u ∨ x = v →
        x ∈ Submodule.span ℤ {y | y ∈ squareGlueList N k ε P Q u v} := fun x hx => by
      simp only [List.mem_append, or_assoc] at hx
      rcases hx with hx | hx | rfl | rfl <;> refine Submodule.subset_span ?_
      all_goals simp [squareGlueList, *]
    have hlow : ∀ i, 1 ≤ i → i ≤ N →
        stdVec σ i ∈ Submodule.span ℤ {y | y ∈ squareGlueList N k ε P Q u v} := fun i h1 h2 => by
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
    · have hw : ε • (ε • (seg k (N + 1) + unit N - unit (N + 1) : Fin (N + 1 + 1) → ℤ)) ∈
          Submodule.span ℤ {y | y ∈ squareGlueList N k ε P Q u v} :=
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp [squareGlueList]))
      rw [smul_smul, hA.eps_sq, one_smul] at hw
      rw [eq_sub_of_add_eq hjoin.symm]
      exact Submodule.sub_mem _ hw (hD _ hlow)

end Greene.Tight
