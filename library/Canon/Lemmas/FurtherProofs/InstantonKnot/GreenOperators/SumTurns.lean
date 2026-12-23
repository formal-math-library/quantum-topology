/-
Signs of direct sums of operators over a line, and turns of the summands.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartnerPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedLimits

/-!
# Turns of the summands

The signs of direct sums of operators over a line are products of the signs of the summands.  So
isomorphisms of the values which keep the signs of both summands keep those of the direct sums.

## Main definition

* `FurtherProofs.InstantonKnot.AreSumsOfSigns R₁ R₂ σ β₁ β₂ σ₁ σ₂ τ`: the signs of direct sums.

## Main results

* `FurtherProofs.InstantonKnot.IsTurn.keepsGreenSigns`: one operator is enough to see that a turn
  keeps the signs.
* `FurtherProofs.InstantonKnot.IsGreenLine.exists_sum_of_hasParity`,
  `FurtherProofs.InstantonKnot.IsGreenLine.exists_areSumsOfSigns`: there are coherent signs of
  direct sums.
* `FurtherProofs.InstantonKnot.AreSumsOfSigns.eq_of_turned`: **turns of the summands** keep the
  signs of direct sums.
-/

open MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **One operator is enough** to see that a turn keeps the signs. -/
theorem IsTurn.keepsGreenSigns {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {R : PathOperator H} {σ : ℝ} {g c β₀ β₁ β₀' β₁' : H →L[ℝ] H}
    {τ τ' : BorderFunction (SquarePaths H) (SquarePaths H)}
    (h : IsTurn R (.const ℝ g) (.const ℝ c)) (h₀ : g ∘L β₀ = c + β₀' ∘L g)
    (h₁ : g ∘L β₁ = c + β₁' ∘L g) (hc : IsOperatorClass (greenHull σ R β₀ β₁))
    (hτ : Orients (greenHull σ R β₀ β₁) τ) (hτ' : Orients (greenHull σ R β₀' β₁') τ') {m n : ℕ}
    {T : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    (hT : corner T ∈ greenHull σ R β₀ β₁) (hi : T.IsInvertible)
    (hTτ : τ' (turnedOperator R g c T) = τ T) : KeepsGreenSigns σ R g c β₀ β₁ τ τ' := by
  intro p q S S' hS hSi hSS'
  have h2 := sign_comp_prodMap hi hSi (hc.sub_mem hT hS) h.isInvertible_turnUnknowns.inverse
    h.isInvertible_compLpL
  rw [← h.turnedOperator_eq hSS', hτ.eq_mul_sign hT hS hi hSi, ← hTτ,
    hτ'.eq_mul_sign (h.corner_turnedOperator_mem h₀ h₁ hT) (h.corner_turnedOperator_mem h₀ h₁ hS)
      (h.isInvertible_turnedOperator hi) (h.isInvertible_turnedOperator hSi)]
  exact congrArg _ h2

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {R₁ : PathOperator H₁}
  {R₂ : PathOperator H₂} {σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*} {β₁ : 𝓛 → H₁ →L[ℝ] H₁}
  {β₂ : 𝓛 → H₂ →L[ℝ] H₂} {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {σ₂ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₂) (SquarePaths H₂)}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂)))
    (SquarePaths (WithLp 2 (H₁ × H₂)))}

/-- **Coherent signs of direct sums** of operators whose parities are given. -/
theorem IsGreenLine.exists_sum_of_hasParity (h₁ : IsGreenLine hσ R₁ β₁ σ₁)
    (h₂ : IsGreenLine hσ R₂ β₂ σ₂) {e : 𝓛 → 𝓛 → ZMod 2} {d : 𝓛 → ZMod 2}
    (he : ∀ s t, HasParity (greenHull σ R₁ (β₁ s) (β₁ t)) (e s t))
    (hd : ∀ s t, HasParity (greenHull σ R₂ (β₂ s) (β₂ t)) (d s + d t)) :
    ∃ τ, IsGreenLine hσ (greenSum R₁ R₂) (fun s => termSum (β₁ s) (β₂ s)) τ ∧
      ∀ {s t p₁ q₁ p₂ q₂}
        {S₁ : SquarePaths H₁ × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H₁ × (Fin q₁ → ℝ)}
        {S₂ : SquarePaths H₂ × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q₂ → ℝ)},
        corner S₁ ∈ greenHull σ R₁ (β₁ s) (β₁ t) → corner S₂ ∈ greenHull σ R₂ (β₂ s) (β₂ t) →
        S₁.IsInvertible → S₂.IsInvertible → τ s t (greenTogether S₁ S₂) =
          (-1) ^ (p₁ * (p₂ + q₂)) * ((-1) ^ (d s * e s t).val * (σ₁ s t S₁ * σ₂ s t S₂)) := by
  obtain ⟨τ, hτ, h3, -⟩ := h₁.exists_sum h₂ hd
  refine ⟨τ, hτ, fun m₁ m₂ i₁ i₂ => ?_⟩
  rw [← he _ _ m₁ i₁]
  exact h3 m₁ m₂ i₁ i₂

variable (R₁ R₂ σ β₁ β₂ σ₁ σ₂ τ) in
/-- The signs `τ` of direct sums are products of the signs of the summands, up to their order. -/
def AreSumsOfSigns : Prop :=
  ∃ (e : 𝓛 → 𝓛 → ZMod 2) (d : 𝓛 → ZMod 2),
    (∀ s t, HasParity (greenHull σ R₁ (β₁ s) (β₁ t)) (e s t)) ∧
    (∀ s t, HasParity (greenHull σ R₂ (β₂ s) (β₂ t)) (d s + d t)) ∧ ∀ {s t p₁ q₁ p₂ q₂}
      {S₁ : SquarePaths H₁ × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H₁ × (Fin q₁ → ℝ)}
      {S₂ : SquarePaths H₂ × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q₂ → ℝ)},
      corner S₁ ∈ greenHull σ R₁ (β₁ s) (β₁ t) → corner S₂ ∈ greenHull σ R₂ (β₂ s) (β₂ t) →
      S₁.IsInvertible → S₂.IsInvertible → τ s t (greenTogether S₁ S₂) =
        (-1) ^ (p₁ * (p₂ + q₂)) * ((-1) ^ (d s * e s t).val * (σ₁ s t S₁ * σ₂ s t S₂))

/-- **Coherent signs of direct sums.** -/
theorem IsGreenLine.exists_areSumsOfSigns (h₁ : IsGreenLine hσ R₁ β₁ σ₁)
    (h₂ : IsGreenLine hσ R₂ β₂ σ₂) :
    ∃ τ, IsGreenLine hσ (greenSum R₁ R₂) (fun s => termSum (β₁ s) (β₂ s)) τ ∧
      AreSumsOfSigns R₁ R₂ σ β₁ β₂ σ₁ σ₂ τ := by
  obtain ⟨d₁, hd₁⟩ := h₁.isSignedLine.exists_hasParity
  obtain ⟨d, hd⟩ := h₂.isSignedLine.exists_hasParity
  obtain ⟨τ, hτ, h3⟩ := h₁.exists_sum_of_hasParity h₂ hd₁ hd
  exact ⟨τ, hτ, fun s t => d₁ s + d₁ t, d, hd₁, hd, h3⟩

/-- **Turns of the summands** keep the signs of direct sums if they keep those of the summands. -/
theorem AreSumsOfSigns.eq_of_turned (h : AreSumsOfSigns R₁ R₂ σ β₁ β₂ σ₁ σ₂ τ)
    (hτ : IsGreenLine hσ (greenSum R₁ R₂) (fun s => termSum (β₁ s) (β₂ s)) τ)
    (h₁ : IsGreenLine hσ R₁ β₁ σ₁) (h₂ : IsGreenLine hσ R₂ β₂ σ₂) {g c : H₁ →L[ℝ] H₁}
    {g' c' : H₂ →L[ℝ] H₂} (hg : IsTurn R₁ (.const ℝ g) (.const ℝ c))
    (hg' : IsTurn R₂ (.const ℝ g') (.const ℝ c')) {x x' y y' : 𝓛}
    (hx : g ∘L β₁ x = c + β₁ x' ∘L g) (hy : g ∘L β₁ y = c + β₁ y' ∘L g)
    (hx' : g' ∘L β₂ x = c' + β₂ x' ∘L g') (hy' : g' ∘L β₂ y = c' + β₂ y' ∘L g')
    (hp : HasParity (greenHull σ R₂ (β₂ x) (β₂ x')) 0)
    (hσ₁ : KeepsGreenSigns σ R₁ g c (β₁ x) (β₁ y) (σ₁ x y) (σ₁ x' y'))
    (hσ₂ : KeepsGreenSigns σ R₂ g' c' (β₂ x) (β₂ y) (σ₂ x y) (σ₂ x' y')) {p q : ℕ}
    {S S' : SquarePaths (WithLp 2 (H₁ × H₂)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (WithLp 2 (H₁ × H₂)) × (Fin q → ℝ)}
    (hS : corner S ∈ greenHull σ (greenSum R₁ R₂) (termSum (β₁ x) (β₂ x)) (termSum (β₁ y) (β₂ y)))
    (hi : S.IsInvertible) (hSS' : ((termSum g g').compLpL 2 volume).prodMap (.id ℝ _) ∘L S =
      S' ∘L (turnUnknowns (greenSum R₁ R₂) (.const ℝ (termSum g g'))
        (.const ℝ (termSum c c'))).prodMap (.id ℝ _)) : τ x' y' S' = τ x y S := by
  obtain ⟨e, d, he, hd, h3⟩ := h
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := (h₁.isSignedLine.isOperatorClass x y).exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := (h₂.isSignedLine.isOperatorClass x y).exists_isInvertible
  have m₁ := hg.corner_turnedOperator_mem hx hy hS₁
  have m₂ := hg'.corner_turnedOperator_mem hx' hy' hS₂
  have i₁' := hg.isInvertible_turnedOperator i₁
  have i₂' := hg'.isInvertible_turnedOperator i₂
  have h4 : d x' = d x := (CharTwo.add_eq_zero.1
    ((hd x x').unique hp (h₂.isSignedLine.isOperatorClass x x'))).symm
  have h5 : e x' y' = e x y := (he x' y' m₁ i₁').symm.trans (he x y hS₁ i₁)
  refine (hg.sum hg').keepsGreenSigns (termSum_comp_termSum hx hx')
    (termSum_comp_termSum hy hy') (hτ.isSignedLine.isOperatorClass x y)
    (hτ.isSignedLine.orients x y) (hτ.isSignedLine.orients x' y')
    (corner_greenTogether_mem hS₁ hS₂) (isInvertible_carried (isInvertible_together i₁ i₂)) ?_
    hS hi hSS'
  rw [turnedOperator_greenTogether hg hg', h3 m₁ m₂ i₁' i₂', h3 hS₁ hS₂ i₁ i₂, h4, h5,
    hσ₁ hS₁ i₁ (hg.comp_eq_turnedOperator_comp S₁),
    hσ₂ hS₂ i₂ (hg'.comp_eq_turnedOperator_comp S₂)]

end FurtherProofs.InstantonKnot
