/-
Whole turns of limits over a line, and the signs of pairs of limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairTurns

/-!
# Whole turns and the signs of pairs

The limits of operators over a line are labelled, and each label may be turned any number of times.
If the turns keep the coherent signs and commute with the complex structure, then each turn changes
the signs of all pairs of limits by the same sign.

## Main results

* `FurtherProofs.InstantonKnot.AreAdjointSums.keepsGreenSigns`: turns of the first operators keep
  the signs of operators beside operators like adjoint ones.
* `FurtherProofs.InstantonKnot.ArePairSigns.exists_forall_eq_zpow_mul`: **one sign for each whole
  turn.**
-/

open ContinuousLinearMap (adjoint)

open private keepsGreenSigns_id from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairTurns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Sums

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {𝓛 : Type*} {σ : ℝ}
  {hσ : σ * σ = 1} {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {β₁ : 𝓛 → H₁ →L[ℝ] H₁}
  {β₂ : 𝓛 → H₂ →L[ℝ] H₂} {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {σ₂ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₂) (SquarePaths H₂)}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂)))
    (SquarePaths (WithLp 2 (H₁ × H₂)))}

/-- **Turns of the first operators** keep the signs of operators beside operators like adjoint ones
if they keep those of the first operators. -/
theorem AreAdjointSums.keepsGreenSigns (h : AreAdjointSums hσ R₁ R₂ β₁ β₂ σ₁ σ₂ τ)
    {g c : H₁ →L[ℝ] H₁} (hg : IsTurn R₁ (.const ℝ g) (.const ℝ c)) {x x' y y' : 𝓛}
    (hx : g ∘L β₁ x = c + β₁ x' ∘L g) (hy : g ∘L β₁ y = c + β₁ y' ∘L g) (hx' : β₂ x' = β₂ x)
    (hy' : β₂ y' = β₂ y) (hσ₁ : KeepsGreenSigns σ R₁ g c (β₁ x) (β₁ y) (σ₁ x y) (σ₁ x' y'))
    (hσ₂ : σ₂ x' y' = σ₂ x y) :
    KeepsGreenSigns σ (greenSum R₁ (adjoint R₂)) (termSum g (.id ℝ H₂)) (termSum c 0)
      (termSum (β₁ x) (adjoint (β₂ x))) (termSum (β₁ y) (adjoint (β₂ y))) (τ x y) (τ x' y') := by
  obtain ⟨d, υ, hυ, hs⟩ := h.exists_areAdjointSigns
  have h₂ := h.isGreenLine_right
  have h1 {s s' : 𝓛} (hs : β₂ s' = β₂ s) : d s' = d s := by
    obtain ⟨p, q, S, hS, hSi⟩ := (h₂.isSignedLine.isOperatorClass s s).exists_isInvertible
    have h3 := hυ.hasParity_greenHull h₂ s s hS hSi
    rw [CharTwo.add_self_eq_zero] at h3
    have h4 := hυ.hasParity_greenHull h₂ s s' (hs.symm ▸ hS) hSi
    rw [h3] at h4
    exact (CharTwo.add_eq_zero.1 h4.symm).symm
  have h2 {m n : ℕ} {T : SquarePaths H₂ × (Fin m → ℝ) →L[ℝ] SquarePaths H₂ × (Fin n → ℝ)}
      (hT : corner T ∈ greenHull σ (adjoint R₂) (adjoint (β₂ x)) (adjoint (β₂ y)))
      (hTi : T.IsInvertible) : υ x' y' T = υ x y T := by
    obtain ⟨ω, hω, -⟩ := hυ.exists_isSkewSign x y
    obtain ⟨p, q, S, hS, hSi⟩ := (h₂.isSignedLine.isOperatorClass x y).exists_isInvertible
    have h3 := hυ.eq_of_isSkewSign h₂ hω hS hSi hT hTi
    have h4 := hυ.eq_of_isSkewSign h₂ (s := x') (t := y') (by rwa [hx', hy']) (S₁ := S) (S₂ := T)
      (by rwa [hx', hy']) hSi (by rwa [hx', hy']) hTi
    rw [h3, h1 hx', hσ₂] at h4
    have h5 := (h₂.isSignedLine.orients x y).mul_self hS hSi
    have h6 := neg_one_pow_mul_self (p * (m + n) + (d x).val * (p + q))
    linear_combination (υ x y T - υ x' y' T) * (h5 + σ₂ x y S * σ₂ x y S * h6) -
      (-1) ^ (p * (m + n) + (d x).val * (p + q)) * σ₂ x y S * h4
  have h3 {s s' : 𝓛} (hs : β₂ s' = β₂ s) :
      .id ℝ H₂ ∘L adjoint (β₂ s) = 0 + adjoint (β₂ s') ∘L .id ℝ H₂ := hs ▸ (zero_add _).symm
  intro p q S S' hS hSi hSS'
  refine hs.eq_of_turned h.isGreenLine h.isGreenLine_left hυ.isGreenLine hg (isTurn_id _) hx hy
    (h3 hx') (h3 hy') ?_ hσ₁ (fun hT hTi hTT' => ?_) hS hSi hSS'
  · have h4 := hυ.hasParity x x'
    rwa [h1 hx', CharTwo.add_self_eq_zero] at h4
  · rw [keepsGreenSigns_id σ (adjoint R₂) _ _ (υ x' y') hT hTi hTT', h2 hT hTi]

end Sums

section Pairs

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {𝓛 𝓜 : Type*} {σ : ℝ}
  {hσ : σ * σ = 1} {R : PathOperator H} {R' : PathOperator H'}
  {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (H × H')))
    (SquarePaths (WithLp 2 (H × H')))} {E : LimitPath β → LimitPath β' → ℤ}

/-- **One sign for each whole turn.** The paths `x a k` of limits are turned `k` times, at most `n₀`
times in each direction, and one of them has the partner `i a`. -/
theorem ArePairSigns.exists_forall_eq_zpow_mul (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E)
    (hR : Function.Injective (greenSum R R')) (hRd : DenseRange (greenSum R R'))
    {g c : ℤ → H →L[ℝ] H} (hg : ∀ j, IsTurn R (.const ℝ (g j)) (.const ℝ (c j)))
    (hgJ : ∀ j, J ∘L termSum (g j) (.id ℝ H') = termSum (g j) (.id ℝ H') ∘L J) {ι : Type*} {n₀ : ℕ}
    {x : ι → ℤ → LimitPath β} {i : ι → LimitPath β'}
    (hx : ∀ a, ∃ k : ℤ, |k| ≤ n₀ ∧ ArePartnerPaths R R' J C (x a k).1.2 (i a).1.2)
    (hp : ∀ a (j k : ℤ), |k| ≤ n₀ → |j + k| ≤ n₀ → ∀ z,
      g j ∘L (x a (j + k)).1.2 z = c j + (x a k).1.2 z ∘L g j)
    (hτ : ∀ a b (k m : ℤ), |k| ≤ n₀ → |1 + k| ≤ n₀ → |m| ≤ n₀ → |1 + m| ≤ n₀ →
      KeepsGreenSigns σ R (g 1) (c 1) (β (x a (1 + k)).1.1) (β (x b (1 + m)).1.1)
        (τ₀ (x a (1 + k)).1.1 (x b (1 + m)).1.1) (τ₀ (x a k).1.1 (x b m).1.1)) :
    ∃ χ : ℤˣ, ∀ a (k : ℤ), |k| ≤ n₀ → E (x a k) (i a) = (χ ^ k : ℤˣ) * E (x a 0) (i a) := by
  have hx' (a) (k : ℤ) (hk : |k| ≤ n₀) : ArePartnerPaths R R' J C (x a k).1.2 (i a).1.2 := by
    obtain ⟨m, hm, h1⟩ := hx a
    have h2 := hp a (m - k) k hk (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at h2
    exact h1.turned (hg _) hR h.isComplexFor (hgJ _) h2
  obtain ⟨χ, hχ, h1⟩ := h.exists_forall_eq_mul hR hRd (hg 1) (hgJ 1)
    (ι := {p : ι × ℤ // |p.2| ≤ n₀ ∧ |1 + p.2| ≤ n₀}) (x := fun p => x p.1.1 (1 + p.1.2))
    (x' := fun p => x p.1.1 p.1.2) (i := fun p => i p.1.1) (fun p => hx' _ _ p.2.2)
    (fun p => hp _ 1 _ p.2.1 p.2.2) fun p q => hτ _ _ _ _ p.2.1 p.2.2 q.2.1 q.2.2
  have h2 (a) (n : ℕ) (hn : n ≤ n₀) : E (x a n) (i a) = χ ^ n * E (x a 0) (i a) ∧
      E (x a (-n)) (i a) = χ ^ n * E (x a 0) (i a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h2, h3⟩ := ih (by omega)
      have h4 := h1 ⟨(a, n), by simp only [abs_le]; omega⟩
      have h5 := h1 ⟨(a, -(n + 1)), by simp only [abs_le]; omega⟩
      dsimp only at h4 h5
      rw [show (1 : ℤ) + -(n + 1) = -n by ring, h3] at h5
      rw [show (1 : ℤ) + n = (n + 1 : ℕ) by push_cast; ring, h2] at h4
      refine ⟨?_, ?_⟩
      · linear_combination (-E (x a (n + 1 : ℕ)) (i a)) * hχ - χ * h4
      · rw [Nat.cast_succ, h5]
        ring
  refine ⟨⟨χ, χ, hχ, hχ⟩, fun a k hk => ?_⟩
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [(h2 a n (by simpa using hk)).1]
    simp
  · rw [(h2 a n (by simpa using hk)).2, zpow_neg, Int.units_inv_eq_self]
    simp

end Pairs

end FurtherProofs.InstantonKnot
