/-
Limits of intervals of time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Marks
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Limits of intervals

Intervals that contain zero have a subsequence which converges to a closed interval, finite or
infinite.

## Main results

* `FurtherProofs.MonopoleKnot.exists_windows`: the limits of finitely many sequences.
-/

open Set Filter

namespace FurtherProofs.MonopoleKnot

/-- **Limits of intervals**: a subsequence converges to closed intervals `J i`.  Times which stay in
the intervals, also of a further subsequence, are in the limit, and times in the limit are near the
intervals. -/
theorem exists_windows {ι : Type*} [Finite ι] {K : ι → ℕ → Set ℝ}
    (hK : ∀ i n, (K i n).OrdConnected) (h0 : ∀ i n, 0 ∈ K i n) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ J : ι → Set ℝ, ∀ i, IsClosed (J i) ∧ (J i).OrdConnected ∧
      (∀ χ : ℕ → ℕ, Tendsto χ atTop atTop → ∀ s, (∀ᶠ n in atTop, s ∈ K i (ψ (χ n))) → s ∈ J i) ∧
      ∀ s ∈ J i, ∀ᶠ n in atTop, ∃ r ∈ K i (ψ n), |r - s| ≤ 1 / 2 := by
  set a : ℕ → ι → EReal × EReal := fun n i =>
    (⨅ s ∈ K i n, (s : EReal), ⨆ s ∈ K i n, (s : EReal))
  obtain ⟨c, ψ, hψ, hlim⟩ := CompactSpace.tendsto_subseq a
  refine ⟨ψ, hψ, fun i => (fun s : ℝ => (s : EReal)) ⁻¹' Icc (c i).1 (c i).2, fun i => ?_⟩
  have h1 := (continuous_fst.tendsto _).comp (tendsto_pi_nhds.1 hlim i)
  have h2 := (continuous_snd.tendsto _).comp (tendsto_pi_nhds.1 hlim i)
  refine ⟨isClosed_Icc.preimage continuous_coe_real_ereal, ordConnected_Icc.preimage_mono
    fun _ _ => EReal.coe_le_coe_iff.2, fun χ hχ s hs =>
      ⟨le_of_tendsto (h1.comp hχ) (hs.mono fun n hn => iInf₂_le_of_le s hn le_rfl),
        ge_of_tendsto (h2.comp hχ) (hs.mono fun n hn => le_iSup₂_of_le s hn le_rfl)⟩,
    fun s hs => ?_⟩
  by_cases hs1 : |s| ≤ 1 / 2
  · exact .of_forall fun n => ⟨0, h0 i _, by rwa [zero_sub, abs_neg]⟩
  rcases le_total 0 s with hs0 | hs0
  · rw [abs_of_nonneg hs0, not_le] at hs1
    have h3 : ((s - 1 / 2 : ℝ) : EReal) < (c i).2 :=
      (EReal.coe_lt_coe_iff.2 (by linarith)).trans_le hs.2
    filter_upwards [h2.eventually_const_lt h3] with n hn
    obtain ⟨r, hn⟩ := lt_iSup_iff.1 hn
    obtain ⟨hr, hr'⟩ := lt_iSup_iff.1 hn
    exact ⟨s - 1 / 2, (hK i _).out (h0 i _) hr ⟨by linarith, (EReal.coe_lt_coe_iff.1 hr').le⟩,
      by norm_num [abs_of_neg]⟩
  · rw [abs_of_nonpos hs0, not_le] at hs1
    have h3 : (c i).1 < ((s + 1 / 2 : ℝ) : EReal) :=
      hs.1.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
    filter_upwards [h1.eventually_lt_const h3] with n hn
    obtain ⟨r, hn⟩ := iInf_lt_iff.1 hn
    obtain ⟨hr, hr'⟩ := iInf_lt_iff.1 hn
    exact ⟨s + 1 / 2, (hK i _).out hr (h0 i _) ⟨(EReal.coe_lt_coe_iff.1 hr').le, by linarith⟩,
      by norm_num⟩

/-- **Times where energy concentrates, with the ends of the intervals.**  Far from these times, to
the left or to the right of all of them, there are only infinite intervals. -/
theorem exists_marks_ends {η E : ℝ} (hη : 0 < η) {I : ℕ → Set ℝ} (hI : ∀ n, IsClosed (I n))
    (hne : ∀ n, (I n).Nonempty) {f : ℕ → ℝ → ℝ} (hf : ∀ n, Continuous (f n))
    (hf0 : ∀ n t, 0 ≤ f n t)
    (hE : ∀ n, ∀ a ∈ I n, ∀ b ∈ I n, a ≤ b → ∫ t in (a - 2)..(b + 3), f n t ≤ E) {M : ℕ}
    {σ : Fin M → ℕ → ℝ} (hσ : ∀ i n, σ i n ∈ I n)
    (hσ' : ∀ i j, i ≠ j → Tendsto (fun n => |σ i n - σ j n|) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (N : ℕ) (τ : Fin (N + 1) → ℕ → ℝ), (∀ i n, τ i n ∈ I (φ n)) ∧
      (∀ i j, i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop) ∧
      (∀ i, ∃ j, ∀ᶠ n in atTop, τ j n = σ i (φ n)) ∧ ∃ R : ℝ, ∀ n, ∀ s ∈ I (φ n),
        ((∀ i, R ≤ |s - τ i n|) → ∫ t in (s - 2)..(s + 3), f (φ n) t ≤ η) ∧
        ((∀ i, s ≤ τ i n - R) → ¬BddBelow (I (φ n))) ∧
        ((∀ i, τ i n + R ≤ s) → ¬BddAbove (I (φ n))) := by
  have hl (n : ℕ) : ∃ l ∈ I n, BddBelow (I n) → ∀ s ∈ I n, l ≤ s := by
    by_cases h : BddBelow (I n)
    · exact ⟨sInf (I n), (hI n).csInf_mem (hne n) h, fun _ s hs => csInf_le h hs⟩
    · exact ⟨_, (hne n).some_mem, fun h' => absurd h' h⟩
  have hr (n : ℕ) : ∃ r ∈ I n, BddAbove (I n) → ∀ s ∈ I n, s ≤ r := by
    by_cases h : BddAbove (I n)
    · exact ⟨sSup (I n), (hI n).csSup_mem (hne n) h, fun _ s hs => le_csSup h hs⟩
    · exact ⟨_, (hne n).some_mem, fun h' => absurd h' h⟩
  choose l hl hl' using hl
  choose r hr hr' using hr
  -- two bumps mark the ends
  set β := fun c t : ℝ => η * (1 + (t - c) ^ 2)⁻¹
  have hβc (c : ℝ) : Continuous (β c) := by
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t => ?_)
    positivity
  have hβ0 (c t : ℝ) : 0 ≤ β c t := by positivity
  have hβ (a b c : ℝ) : ∫ t in a..b, β c t = η * (Real.arctan (b - c) - Real.arctan (a - c)) := by
    simp only [β]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right fun t => (1 + t ^ 2)⁻¹, integral_inv_one_add_sq]
  have hβ1 (a b c : ℝ) : ∫ t in a..b, β c t ≤ η * Real.pi := by
    have h1 := Real.arctan_lt_pi_div_two (b - c)
    have h2 := Real.neg_pi_div_two_lt_arctan (a - c)
    rw [hβ]
    exact mul_le_mul_of_nonneg_left (by linarith) hη.le
  have hβ2 (c : ℝ) : η < ∫ t in (c - 2)..(c + 3), β c t := by
    have h1 : Real.arctan 1 < Real.arctan 3 := Real.arctan_strictMono (by norm_num)
    have h2 : Real.arctan (-2) < Real.arctan (-1) := Real.arctan_strictMono (by norm_num)
    rw [Real.arctan_neg 1] at h2
    rw [Real.arctan_one] at h1 h2
    rw [hβ, add_sub_cancel_left, sub_right_comm, sub_self, zero_sub]
    exact lt_mul_of_one_lt_right hη (by linarith [Real.two_le_pi])
  have hf' (n : ℕ) (a b : ℝ) : ∫ t in a..b, (f n t + (β (l n) t + β (r n) t)) =
      (∫ t in a..b, f n t) + ((∫ t in a..b, β (l n) t) + ∫ t in a..b, β (r n) t) := by
    have h1 {g : ℝ → ℝ} (hg : Continuous g) := hg.intervalIntegrable (μ := MeasureTheory.volume) a b
    rw [intervalIntegral.integral_add (h1 (hf n)) ((h1 (hβc _)).add (h1 (hβc _))),
      intervalIntegral.integral_add (h1 (hβc _)) (h1 (hβc _))]
  have h0 {a b c : ℝ} (hab : a ≤ b) : 0 ≤ ∫ t in a..b, β c t :=
    intervalIntegral.integral_nonneg hab fun t _ => hβ0 c t
  obtain ⟨φ, hφ, N, τ, hτ, hτ', hφσ, R, hR⟩ := exists_marks
    (f := fun n t => f n t + (β (l n) t + β (r n) t)) (E := E + (η * Real.pi + η * Real.pi)) hη
    (fun n => (hf n).add ((hβc _).add (hβc _))) (fun n t => add_nonneg (hf0 n t)
      (add_nonneg (hβ0 _ t) (hβ0 _ t))) (fun n a ha b hb hab => by
        rw [hf']
        exact add_le_add (hE n a ha b hb hab) (add_le_add (hβ1 _ _ _) (hβ1 _ _ _))) hσ hσ'
  -- so each end is near one of the times
  have hN {n : ℕ} {s : ℝ} (hs : s ∈ I (φ n)) (h : s = l (φ n) ∨ s = r (φ n)) :
      ∃ i, |s - τ i n| < R := by
    by_contra! h1
    have h2 := hR n s hs h1
    have h3 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
      (show s - 2 ≤ s + 3 by linarith) fun t _ => hf0 (φ n) t
    have h4 := h0 (a := s - 2) (b := s + 3) (c := l (φ n)) (by linarith)
    have h5 := h0 (a := s - 2) (b := s + 3) (c := r (φ n)) (by linarith)
    rw [hf'] at h2
    rcases h with rfl | rfl
    · linarith [hβ2 (l (φ n))]
    · linarith [hβ2 (r (φ n))]
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := by
    obtain ⟨i, -⟩ := hN (hl (φ 0)) (.inl rfl)
    exact Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt i.is_lt)
  refine ⟨φ, hφ, N, τ, hτ, hτ', hφσ, R, fun n s hs => ⟨fun h => ?_, fun h h1 => ?_, fun h h1 => ?_⟩⟩
  · have h1 := hR n s hs h
    rw [hf'] at h1
    linarith [h0 (a := s - 2) (b := s + 3) (c := l (φ n)) (by linarith),
      h0 (a := s - 2) (b := s + 3) (c := r (φ n)) (by linarith)]
  · obtain ⟨i, hi⟩ := hN (hl (φ n)) (.inl rfl)
    linarith [h i, hl' _ h1 s hs, (abs_lt.1 hi).1]
  · obtain ⟨i, hi⟩ := hN (hr (φ n)) (.inr rfl)
    linarith [h i, hr' _ h1 s hs, (abs_lt.1 hi).2]

end FurtherProofs.MonopoleKnot
