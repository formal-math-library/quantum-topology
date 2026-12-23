/-
One noisy round before the exact reading of the toric code.
-/
import Canon.Lemmas.Checks.ToricThreshold
import Canon.FurtherTheorems.ToricThreshold

/-!
# One noisy round

If the checks are read only once with faults before they are read without error, then the faulty
reading says nothing new. So the accuracy threshold for one round is the threshold for perfect
syndromes.

Recovery with perfect syndromes is said to fail by the homology of chains, recovery of the noisy
memory by the stabilizer group. That both agree is a hypothesis here: examples prove it.

## Main results

* `FurtherTheorems.ToricThreshold.exists_le_mul`: independent guesses are best made separately.
* `FurtherTheorems.ToricThreshold.optimalFailureProbability_le_joint`: bit flips and phase flips are
  best decoded separately.
* `FurtherTheorems.ToricThreshold.accuracyThreshold_one_round`: the threshold for one noisy round.
-/

namespace FurtherTheorems.ToricThreshold

open CombinatorialMapB ToricCode Filter Topology Checks.ToricThreshold

/-- **Independent guesses are best made separately.** Of two independent variables `x` and `z` one
knows `s x` and `t z`. Two rewards, each for one variable, given for answers that use both values,
have together no larger mean than for answers that use one value each. -/
theorem exists_le_mul {X Z S T : Type*} [Fintype X] [Fintype Z] [Nonempty X] [Nonempty Z]
    [Fintype S] [Fintype T] {u : X → ℝ} {w : Z → ℝ} (hu : ∀ x, 0 ≤ u x) (hw : ∀ z, 0 ≤ w z)
    (s : X → S) (t : Z → T) {a : S → T → X → ℝ} {b : S → T → Z → ℝ}
    (ha : ∀ σ τ x, 0 ≤ a σ τ x) (hb : ∀ σ τ z, 0 ≤ b σ τ z) :
    ∃ (ξ : T → X) (ζ : S → Z),
      ∑ x, ∑ z, u x * w z * (a (s x) (t z) x * b (s x) (t z) z) ≤
        (∑ x, u x * a (s x) (t (ζ (s x))) x) * ∑ z, w z * b (s (ξ (t z))) (t z) z := by
  classical
  set A : S → T → ℝ := fun σ τ => ∑ x with s x = σ, u x * a σ τ x with hA
  set B : S → T → ℝ := fun σ τ => ∑ z with t z = τ, w z * b σ τ z with hB
  have hA0 : ∀ σ τ, 0 ≤ A σ τ := fun σ τ => Finset.sum_nonneg fun x _ => mul_nonneg (hu x) (ha ..)
  have hB0 : ∀ σ τ, 0 ≤ B σ τ := fun σ τ => Finset.sum_nonneg fun z _ => mul_nonneg (hw z) (hb ..)
  choose ζ hζ using fun σ => Finite.exists_max fun z => A σ (t z)
  choose ξ hξ using fun τ => Finite.exists_max fun x => B (s x) τ
  refine ⟨ξ, ζ, ?_⟩
  have h1 : ∑ x, ∑ z, u x * w z * (a (s x) (t z) x * b (s x) (t z) z) =
      ∑ σ, ∑ τ, A σ τ * B σ τ := by
    rw [← Finset.sum_fiberwise Finset.univ s]
    refine Finset.sum_congr rfl fun σ _ => ?_
    calc
      _ = ∑ x with s x = σ, ∑ τ, ∑ z with t z = τ, u x * a σ τ x * (w z * b σ τ z) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← Finset.sum_fiberwise Finset.univ t]
        refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun z hz => ?_
        rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hz).2]
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ => (Finset.sum_mul_sum ..).symm
  have h2 : ∑ x, u x * a (s x) (t (ζ (s x))) x = ∑ σ, A σ (t (ζ σ)) := by
    rw [← Finset.sum_fiberwise Finset.univ s]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun x hx => by
      rw [(Finset.mem_filter.1 hx).2]
  have h3 : ∑ z, w z * b (s (ξ (t z))) (t z) z = ∑ τ, B (s (ξ τ)) τ := by
    rw [← Finset.sum_fiberwise Finset.univ t]
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun z hz => by
      rw [(Finset.mem_filter.1 hz).2]
  rw [h1, h2, h3, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => ?_
  by_cases hσ : ∃ x, s x = σ
  · by_cases hτ : ∃ z, t z = τ
    · obtain ⟨x, rfl⟩ := hσ
      obtain ⟨z, rfl⟩ := hτ
      exact mul_le_mul (hζ _ z) (hξ _ x) (hB0 ..) (hA0 ..)
    · have : B σ τ = 0 := Finset.sum_eq_zero fun z hz => absurd ⟨z, (Finset.mem_filter.1 hz).2⟩ hτ
      rw [this, mul_zero]
      exact mul_nonneg (hA0 ..) (hB0 ..)
  · have : A σ τ = 0 := Finset.sum_eq_zero fun x hx => absurd ⟨x, (Finset.mem_filter.1 hx).2⟩ hσ
    rw [this, zero_mul]
    exact mul_nonneg (hA0 ..) (hB0 ..)

variable {L : ℕ} [NeZero L] {p q : ℝ}

open scoped Classical in
/-- **Nothing is gained by decoding bit flips and phase flips together**: a decoder for perfect
syndromes that sees both kinds of defects fails at least as often as the best pair of decoders. -/
theorem optimalFailureProbability_le_joint (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    {G : (Check L → ZMod 2) → PauliError L}
    (hG : ∀ e, syndrome L (G (syndrome L e)) = syndrome L e) :
    optimalFailureProbability L p ≤
      ∑ e : PauliError L with ¬(e.1 + (G (syndrome L e)).1 ∈ (squareTorus L).dual.boundaries ∧
        e.2 + (G (syndrome L e)).2 ∈ (squareTorus L).boundaries),
        bernoulliWeight p e.1 * bernoulliWeight p e.2 := by
  have hw (e : EdgeChain L) : 0 ≤ bernoulliWeight p e := bernoulliWeight_nonneg h₀ h₁ e
  have hcompl (R : PauliError L → Prop) [DecidablePred R] :
      ∑ e with ¬R e, bernoulliWeight p e.1 * bernoulliWeight p e.2 =
        1 - ∑ x, ∑ z, if R (x, z) then bernoulliWeight p x * bernoulliWeight p z else 0 := by
    have h1 : ∑ e : PauliError L, bernoulliWeight p e.1 * bernoulliWeight p e.2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, sum_bernoulliWeight, mul_one]
    rw [eq_sub_iff_add_eq, ← h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ R, add_comm,
      add_left_inj, Finset.sum_filter, Fintype.sum_prod_type]
  obtain ⟨ξ, ζ, h⟩ := exists_le_mul hw hw (squareTorus L).dual.boundary (squareTorus L).boundary
    (a := fun σ τ x =>
      if x + (G (Sum.elim τ σ)).1 ∈ (squareTorus L).dual.boundaries then 1 else 0)
    (b := fun σ τ z => if z + (G (Sum.elim τ σ)).2 ∈ (squareTorus L).boundaries then 1 else 0)
    (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)
  have hD : IsPerfectSyndromeDecoder L
      (fun τ => (G (Sum.elim τ ((squareTorus L).dual.boundary (ξ τ)))).2)
      fun σ => (G (Sum.elim ((squareTorus L).boundary (ζ σ)) σ)).1 :=
    ⟨fun e => funext fun v => congrFun (hG (ξ ((squareTorus L).boundary e), e)) (.inl v),
      fun e => funext fun v => congrFun (hG (e, ζ ((squareTorus L).dual.boundary e))) (.inr v)⟩
  refine (optimalFailureProbability_le h₀ h₁ hD).trans ?_
  rw [perfectSyndromeFailureProbability, hcompl fun E => _ ∧ _, hcompl fun E => _ ∧ _,
    sub_le_sub_iff_left]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, ← ite_and, Finset.sum_mul_sum] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ =>
    if_congr and_comm rfl rfl) (h.trans_eq ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by rw [mul_comm]

/-- What is recorded in one round: a faulty reading and an exact one. -/
theorem syndromeHistory_one (e : Fin 1 → PauliError L) (f : Fin 1 → Check L → ZMod 2) :
    syndromeHistory L (e, f) = (fun _ => syndrome L (e 0) + f 0, syndrome L (e 0)) := by
  refine Prod.ext (funext fun t => ?_) (by simp [syndromeHistory])
  change syndrome L (∑ s ∈ Finset.Iic t, e s) + f t = _
  rw [Subsingleton.elim t 0, show Finset.Iic (0 : Fin 1) = Finset.univ from rfl, Fin.sum_univ_one]

section Failure

variable (h : ∀ P : PauliError L, syndrome L P ≠ 0 ∨ IsLogicalError L P ↔
  ¬(P.1 ∈ (squareTorus L).dual.boundaries ∧ P.2 ∈ (squareTorus L).boundaries))
include h

open scoped Classical in
/-- The failures of a decoder of the noisy memory after one round, for each faulty reading. -/
theorem memoryFailureProbability_one_round (p q : ℝ) (D : SyndromeRecord L 1 → PauliError L) :
    memoryFailureProbability L p q D = ∑ f : Check L → ZMod 2, bernoulliWeight q f *
      ∑ e : PauliError L with
        ¬(e.1 + (D (fun _ => syndrome L e + f, syndrome L e)).1 ∈ (squareTorus L).dual.boundaries ∧
          e.2 + (D (fun _ => syndrome L e + f, syndrome L e)).2 ∈ (squareTorus L).boundaries),
        bernoulliWeight p e.1 * bernoulliWeight p e.2 := by
  simp only [memoryFailureProbability, h, syndromeHistory_one, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun f =>
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun e => ?_
  simp only [Fin.sum_univ_one, noiseWeight, Fin.prod_univ_one, Equiv.funUnique_apply, mul_ite,
    mul_zero, Prod.fst_add, Prod.snd_add]
  exact if_congr Iff.rfl (mul_comm _ _) rfl

/-- **A faulty reading before the exact one is of no use**: a decoder of the noisy memory fails
after one round at least as often as the best pair of decoders for perfect syndromes. -/
theorem optimalFailureProbability_le_memory (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {D : SyndromeRecord L 1 → PauliError L} (hD : IsMemoryDecoder L D) :
    optimalFailureProbability L p ≤ memoryFailureProbability L p q D := by
  rw [memoryFailureProbability_one_round h, ← one_mul (optimalFailureProbability L p),
    ← sum_bernoulliWeight (ι := Check L) q, Finset.sum_mul]
  refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
    (optimalFailureProbability_le_joint h₀ h₁ (G := fun s => D (fun _ => s + f, s)) fun e => ?_)
    (bernoulliWeight_nonneg hq₀ hq₁ f)
  have hD := hD (fun _ => e, fun _ => f)
  rwa [syndromeHistory_one, Fin.sum_univ_one] at hD

/-- A pair of decoders for perfect syndromes, applied to the exact reading after one noisy round,
fails as often as without that round. -/
theorem memoryFailureProbability_perfect (p q : ℝ)
    {DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L} :
    memoryFailureProbability L p q
        (fun r : SyndromeRecord L 1 => (DZ fun f => r.2 (.inr f), DX fun v => r.2 (.inl v))) =
      perfectSyndromeFailureProbability L p DX DZ := by
  classical
  rw [memoryFailureProbability_one_round h]
  refine (Finset.sum_congr rfl fun f _ => congrArg (bernoulliWeight q f * ·)
    (?_ : _ = perfectSyndromeFailureProbability L p DX DZ)).trans
    (by rw [← Finset.sum_mul, sum_bernoulliWeight, one_mul])
  rw [perfectSyndromeFailureProbability, Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun e =>
    if_congr (not_congr and_comm) (mul_comm _ _) rfl

end Failure

/-- The least failure probability is attained. -/
theorem exists_eq_optimalFailureProbability (p : ℝ) :
    ∃ DX DZ, IsPerfectSyndromeDecoder L DX DZ ∧
      perfectSyndromeFailureProbability L p DX DZ = optimalFailureProbability L p := by
  change optimalFailureProbability L p ∈ {r | ∃ DX DZ, IsPerfectSyndromeDecoder L DX DZ ∧
    perfectSyndromeFailureProbability L p DX DZ = r}
  refine Set.Nonempty.csInf_mem (exists_decoder.elim fun DX ⟨DZ, hD⟩ => ⟨_, DX, DZ, hD, rfl⟩)
    ((Set.finite_range fun D : ((ZMod L × ZMod L → ZMod 2) → EdgeChain L) ×
      ((ZMod L × ZMod L → ZMod 2) → EdgeChain L) =>
        perfectSyndromeFailureProbability L p D.1 D.2).subset ?_)
  rintro _ ⟨DX, DZ, -, rfl⟩
  exact ⟨(DX, DZ), rfl⟩

/-- **One noisy round before an exact one leaves the threshold for perfect syndromes.** -/
theorem accuracyThreshold_one_round
    (h : ∀ (n : ℕ) (P : PauliError (n + 2)), syndrome (n + 2) P ≠ 0 ∨ IsLogicalError (n + 2) P ↔
      ¬(P.1 ∈ (squareTorus (n + 2)).dual.boundaries ∧ P.2 ∈ (squareTorus (n + 2)).boundaries)) :
    accuracyThreshold (fun _ => 1) = optimalThreshold := by
  have h0 : ∀ (n : ℕ) {p : ℝ}, 0 ≤ p → p ≤ 1 → 0 ≤ optimalFailureProbability (n + 2) p :=
    fun n p h₀ h₁ => Real.sInf_nonneg (by rintro _ ⟨DX, DZ, -, rfl⟩; exact failure_nonneg h₀ h₁ ..)
  have hopt : optimalThreshold ≤ 1 / 2 := Real.sSup_le (fun p hp => hp.1.2.le) (by norm_num)
  have hopt0 : 0 ≤ optimalThreshold := Real.sSup_nonneg fun p hp => hp.1.1.le
  refine le_antisymm (csSup_le ⟨0, by norm_num, fun _ h h' => absurd h' h.not_gt⟩ ?_)
    (le_csSup ⟨1 / 2, fun _ h => h.1⟩ ⟨hopt, fun p hp hlt => ?_⟩)
  · rintro p₀ ⟨hp₀, hs⟩
    by_contra! hlt
    obtain ⟨p, h1, h2⟩ := exists_between hlt
    have hp : 0 < p := hopt0.trans_lt h1
    obtain ⟨D, hD, hlim⟩ := hs p hp.le h2
    exact h1.not_ge (le_csSup ⟨1 / 2, fun x hx => hx.1.2.le⟩ ⟨⟨hp, h2.trans_le hp₀⟩,
      squeeze_zero (fun n => h0 n hp.le (by linarith)) (fun n =>
        optimalFailureProbability_le_memory (h n) hp.le (by linarith) hp.le (by linarith) (hD n))
          hlim⟩)
  · obtain ⟨r, h1, h2⟩ := exists_between hlt
    have hr : Tendsto (fun n : ℕ => optimalFailureProbability (n + 2) r) atTop (𝓝 0) :=
      (tendsto_iff_lt ⟨hp.trans_lt h1, h2.trans_le hopt⟩ h2.ne).2 h2
    have hlim : Tendsto (fun n : ℕ => optimalFailureProbability (n + 2) p) atTop (𝓝 0) :=
      squeeze_zero (fun n => h0 n hp (by linarith)) (fun n =>
        optimalFailureProbability_mono hp h1.le (h2.le.trans hopt)) hr
    choose DX DZ hD hfail using fun n => exists_eq_optimalFailureProbability (L := n + 2) p
    refine ⟨fun n r => (DZ n fun f => r.2 (.inr f), DX n fun v => r.2 (.inl v)), fun n ω => ?_, ?_⟩
    · funext c
      rcases c with v | f
      exacts [congrFun ((hD n).1 _) v, congrFun ((hD n).2 _) f]
    · simpa only [memoryFailureProbability_perfect (h _), hfail] using hlim

end FurtherTheorems.ToricThreshold
