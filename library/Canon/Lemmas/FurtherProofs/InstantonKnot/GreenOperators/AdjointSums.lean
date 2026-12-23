/-
Signs of operators over a line beside operators like adjoint ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovingSkewSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SumTurns

/-!
# Signs of operators beside operators like adjoint ones

Operators over a line stand beside operators like the adjoints of others.  Such an operator and its
adjoint have a distinguished sign beside each other, since they are skew-adjoint.  So the signs of
the first operators and of those whose adjoints stand beside them determine the signs of these
direct sums, provided that the index is even.

## Main definitions

* `FurtherProofs.InstantonKnot.IsAdjointSum`: the signs of these operators between two limits.
* `FurtherProofs.InstantonKnot.AreAdjointSums`: **coherent signs** of these operators.

## Main results

* `FurtherProofs.InstantonKnot.AreAdjointSigns.eq_of_isSkewSign`: the signs of operators beside
  operators like their adjoints.
* `FurtherProofs.InstantonKnot.AreAdjointSigns.areAdjointSums`: direct sums with the signs of
  adjoint operators.
* `FurtherProofs.InstantonKnot.IsGreenLine.exists_areAdjointSums`: these signs exist.
* `FurtherProofs.InstantonKnot.AreAdjointSums.isMultiple`: they are unique if the index is even.
* `FurtherProofs.InstantonKnot.AreAdjointSums.eq_mul`: the sign of an operator beside an adjoint
  one.
* `FurtherProofs.InstantonKnot.AreAdjointSums.exists_areAdjointSigns`: the signs of the adjoint
  operators.
-/

open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

private theorem neg_one_pow_val_add : ∀ a b : ZMod 2,
    (-1 : ℤ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by decide

section Adjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {𝓛 : Type*}
  {σ : ℝ} {hσ : σ * σ = 1} {R : PathOperator H} {β : 𝓛 → H →L[ℝ] H} {d : 𝓛 → ZMod 2}
  {τ υ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- Coherent signs are signs of the operators `1 + b R` themselves. -/
theorem IsGreenLine.isSignedLine_greenOperators (h : IsGreenLine hσ R β τ) :
    IsSignedLine atTop (fun a : Ioi (0 : ℝ) => timePieces hσ a)
      (fun s t => greenOperators σ R (β s) (β t)) τ where
  isGlueing r s t := .of_forall fun a =>
    h.isGreen.isGlueing hσ a (h.isInvertible r) (h.isInvertible s) (h.isInvertible t)
  orients s t := ⟨fun hS hS' => (h.isSignedLine.orients s t).mul_eq_sign (subset_hull _ hS)
    (subset_hull _ hS')⟩
  multiplies r s t := by
    filter_upwards [h.isSignedLine.multiplies r s t] with a m p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
    obtain ⟨ε, hε, h2⟩ := m S₁ S₂ (subset_hull _ hS₁) (subset_hull _ hS₂) i₁ i₂
    exact ⟨ε, hε, h2.mono fun j hj T hT => hj T (subset_hull _ hT)⟩

/-- **Signs of adjoint operators** exist. -/
theorem IsGreenLine.exists_areAdjointSigns (h : IsGreenLine hσ R β τ)
    (hd : ∀ s t, HasParity (greenHull σ R (β s) (β t)) (d s + d t)) :
    ∃ υ, AreAdjointSigns hσ R β d τ υ :=
  h.isSignedLine_greenOperators.exists_areAdjointSigns h.isGreen h.isInvertible
    fun s t _ _ _ hS => hd s t (subset_hull _ hS)

/-- **The signs of operators beside operators like adjoint ones.** -/
theorem AreAdjointSigns.eq_of_isSkewSign (h : AreAdjointSigns hσ R β d τ υ)
    (hτ : IsGreenLine hσ R β τ) {s t : 𝓛} {ω} (hω : IsSkewSign σ (greenSum R (adjoint R))
      (exchangeValues H) (termSum (β s) (adjoint (β s))) (termSum (β t) (adjoint (β t))) ω)
    {p₁ q₁ p₂ q₂ : ℕ} {S₁ : SquarePaths H × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H × (Fin q₁ → ℝ)}
    {S₂ : SquarePaths H × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H × (Fin q₂ → ℝ)}
    (m₁ : corner S₁ ∈ greenHull σ R (β s) (β t)) (i₁ : S₁.IsInvertible)
    (m₂ : corner S₂ ∈ greenHull σ (adjoint R) (adjoint (β s)) (adjoint (β t)))
    (i₂ : S₂.IsInvertible) : ω (greenTogether S₁ S₂) =
      (-1) ^ (p₁ * (p₂ + q₂) + (d s).val * (p₁ + q₁)) * (τ s t S₁ * υ s t S₂) := by
  obtain ⟨e, he⟩ := hτ.exists_degree
  obtain ⟨τ₂, hτ₂, h1⟩ := hτ.exists_sum_of_hasParity h.isGreenLine he h.hasParity
  obtain ⟨ω₁, hω₁, h2⟩ := (isSkewBy_greenSum_adjoint R).exists_isGreenLine hτ₂.isGreen hσ
    (fun s => inner_termSum_adjoint (β s)) hτ₂.isInvertible
  obtain ⟨ρ, hρ, h3⟩ := hτ₂.isSignedLine.exists_isMultiple hω₁.isSignedLine
  obtain ⟨ω', h4, h5⟩ := h.exists_isSkewSign s t
  obtain ⟨p, q, S, hS, hSi⟩ := (h.isSignedLine.isOperatorClass s t).exists_isInvertible
  have h6 {p q : ℕ} {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
      (hS : corner S ∈ greenHull σ R (β s) (β t)) (hSi : S.IsInvertible) :
      τ₂ s t (greenTogether S S₂) =
        (-1) ^ (p * (p₂ + q₂) + (d s).val * (p + q)) * (τ s t S * υ s t S₂) := by
    have h7 : d s * (e s + e t) = (((d s).val * (p + q) : ℕ) : ZMod 2) := by
      rw [← he s t hS hSi, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [h1 hS m₂ hSi i₂, h7, neg_one_pow_val, pow_add, mul_assoc]
  have h7 {ω ω' p q} {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
      (hω : IsSkewSign σ (greenSum R (adjoint R)) (exchangeValues H)
        (termSum (β s) (adjoint (β s))) (termSum (β t) (adjoint (β t))) ω)
      (hω' : IsSkewSign σ (greenSum R (adjoint R)) (exchangeValues H)
        (termSum (β s) (adjoint (β s))) (termSum (β t) (adjoint (β t))) ω')
      (hS : corner S ∈ greenHull σ R (β s) (β t)) (hSi : S.IsInvertible) :
      ω (greenTogether S S₂) = ω' (greenTogether S S₂) :=
    hω.eq hω' hσ (isSkewBy_greenSum_adjoint R) hτ₂.isGreen (inner_termSum_adjoint (β s))
      (inner_termSum_adjoint (β t)) (hτ₂.isInvertible s) (hτ₂.isInvertible t)
      (corner_greenTogether_mem hS m₂) (isInvertible_carried (isInvertible_together hSi i₂))
  have h8 {p q} {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
      (hS : corner S ∈ greenHull σ R (β s) (β t)) (hSi : S.IsInvertible) :
      ω₁ s t (greenTogether S S₂) = ρ s * ρ t * τ₂ s t (greenTogether S S₂) :=
    h3 s t _ (corner_greenTogether_mem hS m₂) (isInvertible_carried (isInvertible_together hSi i₂))
  have h9 : ρ s * ρ t = 1 := by
    have hS' : corner S ∈ greenHull σ R (β s) (β t) := subset_hull _ hS
    have h10 := h8 hS' hSi
    have h11 := (hτ₂.isSignedLine.orients s t).mul_self (corner_greenTogether_mem hS' m₂)
      (isInvertible_carried (isInvertible_together hSi i₂))
    rw [← h7 h4 (h2 s t) hS' hSi, h5 hS m₂ hSi i₂, ← h6 hS' hSi] at h10
    linear_combination (1 - ρ s * ρ t) * h11 - τ₂ s t (greenTogether S S₂) * h10
  rw [h7 hω (h2 s t) m₁ i₁, h8 m₁ i₁, h9, one_mul, h6 m₁ i₁]

/-- The parities of operators whose adjoints have coherent signs. -/
theorem AreAdjointSigns.hasParity_greenHull (h : AreAdjointSigns hσ R β d τ υ)
    (hτ : IsGreenLine hσ R β τ) (s t : 𝓛) : HasParity (greenHull σ R (β s) (β t)) (d s + d t) := by
  obtain ⟨e, he⟩ := hτ.exists_degree
  have h1 : HasParity (greenOperators σ (adjoint R) (adjoint (β s)) (adjoint (β t))) (e s + e t) :=
    hasParity_adjoint hτ.isGreen hσ hτ.isInvertible fun _ _ _ hS => he s t (subset_hull _ hS)
  obtain ⟨p, q, S, hS, hSi⟩ := (h.isGreenLine.isSignedLine_greenOperators.isOperatorClass
    s t).exists_isInvertible
  rw [← h.hasParity s t (subset_hull _ hS) hSi, h1 hS hSi]
  exact he s t

/-- Signs of adjoint operators for the other degrees of the limits. -/
private theorem AreAdjointSigns.twist (h : AreAdjointSigns hσ R β d τ υ)
    (hτ : IsGreenLine hσ R β τ) : AreAdjointSigns hσ R β (fun s => d s + 1) τ
      (twistedSigns (fun s => (-1) ^ (d s).val) υ) := by
  refine ⟨h.isSignedLine, ⟨h.isGreenLine.isGreen, h.isGreenLine.isInvertible,
    h.isGreenLine.isSignedLine.twist fun s => neg_one_pow_mul_self _⟩, fun s t => ?_, fun s t => ?_⟩
  · rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
    exact h.hasParity s t
  · obtain ⟨ω, hω, h1⟩ := h.exists_isSkewSign s t
    refine ⟨ω, hω, fun {p₁ q₁ p₂ q₂ S₁ S₂} m₁ m₂ i₁ i₂ => ?_⟩
    have h2 : (-1 : ℤ) ^ (d s).val * (-1) ^ (d t).val = (-1) ^ (p₁ + q₁) := by
      rw [← neg_one_pow_val_add, ← h.hasParity_greenHull hτ s t (subset_hull _ m₁) i₁,
        neg_one_pow_val]
    have h3 : (-1 : ℤ) ^ ((d s + 1).val * (p₁ + q₁)) =
        (-1) ^ ((d s).val * (p₁ + q₁)) * (-1) ^ (p₁ + q₁) := by
      rw [pow_mul, neg_one_pow_val_add, mul_pow, ← pow_mul]
      simp [ZMod.val_one]
    change _ = _ * (_ * ((-1) ^ (d s).val * (-1) ^ (d t).val * υ s t S₂))
    rw [h1 m₁ m₂ i₁ i₂, h2, pow_add, pow_add, h3]
    linear_combination (-(-1) ^ (p₁ * (p₂ + q₂)) * (-1) ^ ((d s).val * (p₁ + q₁)) * τ s t S₁ *
      υ s t S₂) * neg_one_pow_mul_self (p₁ + q₁)

end Adjoint

section Sum

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {𝓛 : Type*} {σ : ℝ}
  {hσ : σ * σ = 1} {R₁ : PathOperator H₁} {R₂ : PathOperator H₂}

/-- The signs `τ` of operators beside operators like adjoint ones belong to the signs `σ₁` and `σ₂`
of the operators with the limits `a₀`, `a₁` and `b₀`, `b₁`. -/
def IsAdjointSum (σ : ℝ) (R₁ : PathOperator H₁) (R₂ : PathOperator H₂) (a₀ a₁ : H₁ →L[ℝ] H₁)
    (b₀ b₁ : H₂ →L[ℝ] H₂) (σ₁ : BorderFunction (SquarePaths H₁) (SquarePaths H₁))
    (σ₂ : BorderFunction (SquarePaths H₂) (SquarePaths H₂))
    (τ : BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂))) (SquarePaths (WithLp 2 (H₁ × H₂)))) :
    Prop :=
  ∀ ⦃ω⦄ ⦃p₁ q₁ p₂ q₂ p q : ℕ⦄
    ⦃S₁ : SquarePaths H₁ × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H₁ × (Fin q₁ → ℝ)⦄
    ⦃S₂ : SquarePaths H₂ × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q₂ → ℝ)⦄
    ⦃X : SquarePaths H₂ × (Fin p → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q → ℝ)⦄,
    IsSkewSign σ (greenSum R₂ (adjoint R₂)) (exchangeValues H₂) (termSum b₀ (adjoint b₀))
      (termSum b₁ (adjoint b₁)) ω →
    corner S₁ ∈ greenHull σ R₁ a₀ a₁ → S₁.IsInvertible →
    corner S₂ ∈ greenHull σ R₂ b₀ b₁ → S₂.IsInvertible →
    corner X ∈ greenHull σ (adjoint R₂) (adjoint b₀) (adjoint b₁) → X.IsInvertible →
      τ (greenTogether S₁ X) =
        (-1) ^ ((p₁ + p₂) * (p + q)) * (σ₁ S₁ * σ₂ S₂ * ω (greenTogether S₂ X))

variable {β₁ : 𝓛 → H₁ →L[ℝ] H₁} {β₂ : 𝓛 → H₂ →L[ℝ] H₂} {d : 𝓛 → ZMod 2}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {σ₂ υ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₂) (SquarePaths H₂)}
  {τ τ' : 𝓛 → 𝓛 → BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂)))
    (SquarePaths (WithLp 2 (H₁ × H₂)))}

omit [CompleteSpace H₁] in
/-- Direct sums with the signs `υ` of adjoint operators, with the limits `a₀` and `a₁`. -/
theorem AreAdjointSigns.isAdjointSum (h : AreAdjointSigns hσ R₂ β₂ d σ₂ υ)
    (h₂ : IsGreenLine hσ R₂ β₂ σ₂) {s t : 𝓛} {e : ZMod 2} (he : d s * e = d s * (d s + d t))
    {a₀ a₁ : H₁ →L[ℝ] H₁} {σ₁ : BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
    {τ : BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂))) (SquarePaths (WithLp 2 (H₁ × H₂)))}
    (hτ : ∀ {p₁ q₁ p₂ q₂ : ℕ}
      {S₁ : SquarePaths H₁ × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H₁ × (Fin q₁ → ℝ)}
      {S₂ : SquarePaths H₂ × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q₂ → ℝ)},
      corner S₁ ∈ greenHull σ R₁ a₀ a₁ →
      corner S₂ ∈ greenHull σ (adjoint R₂) (adjoint (β₂ s)) (adjoint (β₂ t)) →
      S₁.IsInvertible → S₂.IsInvertible → τ (greenTogether S₁ S₂) =
        (-1) ^ (p₁ * (p₂ + q₂)) * ((-1) ^ (d s * e).val * (σ₁ S₁ * υ s t S₂))) :
    IsAdjointSum σ R₁ R₂ a₀ a₁ (β₂ s) (β₂ t) σ₁ (σ₂ s t) τ := by
  intro ω p₁ q₁ p₂ q₂ p q S₁ S₂ X hω m₁ i₁ m₂ i₂ m i
  have h1 := (h₂.isSignedLine.orients s t).mul_self m₂ i₂
  have h2 := neg_one_pow_mul_self (p₂ * (p + q))
  have h3 : (-1 : ℤ) ^ ((p₁ + p₂) * (p + q)) = (-1) ^ (p₁ * (p + q)) * (-1) ^ (p₂ * (p + q)) := by
    rw [add_mul, pow_add]
  have h4 : d s * (d s + d t) = (((d s).val * (p₂ + q₂) : ℕ) : ZMod 2) := by
    rw [← h.hasParity_greenHull h₂ s t m₂ i₂, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hτ m₁ m i₁ i, h.eq_of_isSkewSign h₂ hω m₂ i₂ m i, he, h4, neg_one_pow_val, h3, pow_add]
  linear_combination (-(-1) ^ (p₁ * (p + q)) * (-1) ^ ((d s).val * (p₂ + q₂)) * σ₁ S₁ *
    υ s t X) * (h2 + (-1) ^ (p₂ * (p + q)) * (-1) ^ (p₂ * (p + q)) * h1)

variable (hσ R₁ R₂ β₁ β₂ σ₁ σ₂ τ) in
/-- The signs `τ` are **coherent signs of operators beside operators like adjoint ones**.  If these
operators have an even index, then their signs belong to the signs `σ₁` and `σ₂` of the first
operators and of those whose adjoints stand beside them. -/
structure AreAdjointSums : Prop where
  isGreenLine_left : IsGreenLine hσ R₁ β₁ σ₁
  isGreenLine_right : IsGreenLine hσ R₂ β₂ σ₂
  isGreenLine : IsGreenLine hσ (greenSum R₁ (adjoint R₂))
    (fun s => termSum (β₁ s) (adjoint (β₂ s))) τ
  isAdjointSum {s t : 𝓛} (h : HasParity (greenHull σ (greenSum R₁ (adjoint R₂))
    (termSum (β₁ s) (adjoint (β₂ s))) (termSum (β₁ t) (adjoint (β₂ t)))) 0) :
      IsAdjointSum σ R₁ R₂ (β₁ s) (β₁ t) (β₂ s) (β₂ t) (σ₁ s t) (σ₂ s t) (τ s t)

omit [CompleteSpace H₁] in
/-- The parities of operators beside operators like adjoint ones. -/
private theorem add_eq_of_hasParity {s t : 𝓛} {e : ZMod 2} (h₁ : IsGreenLine hσ R₁ β₁ σ₁)
    (h : AreAdjointSigns hσ R₂ β₂ d σ₂ υ) (he : HasParity (greenHull σ R₁ (β₁ s) (β₁ t)) e)
    (hst : HasParity (greenHull σ (greenSum R₁ (adjoint R₂))
      (termSum (β₁ s) (adjoint (β₂ s))) (termSum (β₁ t) (adjoint (β₂ t)))) 0) : e = d s + d t := by
  obtain ⟨p, q, S, hS, hSi⟩ := (h₁.isSignedLine.isOperatorClass s t).exists_isInvertible
  obtain ⟨p', q', X, hX, hXi⟩ := (h.isGreenLine.isSignedLine.isOperatorClass
    s t).exists_isInvertible
  have h1 := hst (corner_greenTogether_mem hS hX)
    (isInvertible_carried (isInvertible_together hSi hXi))
  rw [← he hS hSi, ← h.hasParity s t hX hXi]
  push_cast at h1 ⊢
  linear_combination h1 - (p' + q') * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)

omit [CompleteSpace H₁] in
/-- **Direct sums with the signs of adjoint operators** have such signs. -/
theorem AreAdjointSigns.areAdjointSums (h : AreAdjointSigns hσ R₂ β₂ d σ₂ υ)
    (h₁ : IsGreenLine hσ R₁ β₁ σ₁) (h₂ : IsGreenLine hσ R₂ β₂ σ₂)
    (hτ : IsGreenLine hσ (greenSum R₁ (adjoint R₂)) (fun s => termSum (β₁ s) (adjoint (β₂ s))) τ)
    {e : 𝓛 → 𝓛 → ZMod 2} (he : ∀ s t, HasParity (greenHull σ R₁ (β₁ s) (β₁ t)) (e s t))
    (hs : ∀ {s t p₁ q₁ p₂ q₂}
      {S₁ : SquarePaths H₁ × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H₁ × (Fin q₁ → ℝ)}
      {S₂ : SquarePaths H₂ × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q₂ → ℝ)},
      corner S₁ ∈ greenHull σ R₁ (β₁ s) (β₁ t) →
      corner S₂ ∈ greenHull σ (adjoint R₂) (adjoint (β₂ s)) (adjoint (β₂ t)) →
      S₁.IsInvertible → S₂.IsInvertible → τ s t (greenTogether S₁ S₂) =
        (-1) ^ (p₁ * (p₂ + q₂)) * ((-1) ^ (d s * e s t).val * (σ₁ s t S₁ * υ s t S₂))) :
    AreAdjointSums hσ R₁ R₂ β₁ β₂ σ₁ σ₂ τ :=
  ⟨h₁, h₂, hτ, fun {s t} hst => h.isAdjointSum h₂
    (congrArg (d s * ·) (add_eq_of_hasParity h₁ h (he s t) hst)) hs⟩

/-- **Signs of operators beside operators like adjoint ones** exist.  If the first limit is `o`,
the index may be odd. -/
theorem IsGreenLine.exists_areAdjointSums (h₁ : IsGreenLine hσ R₁ β₁ σ₁)
    (h₂ : IsGreenLine hσ R₂ β₂ σ₂) (o : 𝓛) : ∃ τ, AreAdjointSums hσ R₁ R₂ β₁ β₂ σ₁ σ₂ τ ∧
      ∀ t, IsAdjointSum σ R₁ R₂ (β₁ o) (β₁ t) (β₂ o) (β₂ t) (σ₁ o t) (σ₂ o t) (τ o t) := by
  obtain ⟨e, he⟩ := h₁.exists_degree
  obtain ⟨d, hd⟩ := h₂.exists_degree
  obtain ⟨υ, hυ⟩ := h₂.exists_areAdjointSigns (d := fun s => d s + d o)
    fun s t p q S hS hSi => by
      rw [hd s t hS hSi, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  obtain ⟨τ, hτ, h3⟩ := h₁.exists_sum_of_hasParity hυ.isGreenLine he hυ.hasParity
  refine ⟨τ, hυ.areAdjointSums h₁ h₂ hτ he h3, fun t => hυ.isAdjointSum h₂ (e := e o + e t) ?_ h3⟩
  rw [CharTwo.add_self_eq_zero, zero_mul, zero_mul]

omit [CompleteSpace H₁] in
/-- Signs of operators beside operators like adjoint ones agree. -/
theorem IsAdjointSum.isMultiple (h₁ : IsGreenLine hσ R₁ β₁ σ₁) (h₂ : IsGreenLine hσ R₂ β₂ σ₂)
    (hτ : IsGreenLine hσ (greenSum R₁ (adjoint R₂)) (fun s => termSum (β₁ s) (adjoint (β₂ s))) τ)
    (hτ' : IsGreenLine hσ (greenSum R₁ (adjoint R₂)) (fun s => termSum (β₁ s) (adjoint (β₂ s))) τ')
    {s t : 𝓛}
    (h : IsAdjointSum σ R₁ R₂ (β₁ s) (β₁ t) (β₂ s) (β₂ t) (σ₁ s t) (σ₂ s t) (τ s t))
    (h' : IsAdjointSum σ R₁ R₂ (β₁ s) (β₁ t) (β₂ s) (β₂ t) (σ₁ s t) (σ₂ s t) (τ' s t)) :
    IsMultiple 1 (greenHull σ (greenSum R₁ (adjoint R₂)) (termSum (β₁ s) (adjoint (β₂ s)))
      (termSum (β₁ t) (adjoint (β₂ t)))) (τ s t) (τ' s t) := by
  have hi (s) : (greenOperator (adjoint R₂) (.const ℝ (adjoint (β₂ s)))).IsInvertible := by
    have h3 := isInvertible_greenOperator_adjoint (h₂.isInvertible s)
    rwa [adjointTerm_const] at h3
  obtain ⟨ω, -, hω⟩ := (isSkewBy_greenSum_adjoint R₂).exists_isGreenLine
    (h₂.isGreen.sum h₂.isGreen.adjoint) hσ (fun s => inner_termSum_adjoint (β₂ s)) fun s =>
      isInvertible_greenOperator_termSum (h₂.isInvertible s) (hi s)
  obtain ⟨p₁, q₁, S₁, m₁, i₁⟩ := (h₁.isSignedLine.isOperatorClass s t).exists_isInvertible
  obtain ⟨p₂, q₂, S₂, m₂, i₂⟩ := (h₂.isSignedLine.isOperatorClass s t).exists_isInvertible
  obtain ⟨p, q, X, m, i⟩ :=
    (h₂.isGreen.adjoint.isOperatorClass hσ (hi s) (hi t)).exists_isInvertible
  have h3 := corner_greenTogether_mem m₁ (subset_hull _ m)
  have h4 := isInvertible_carried (a := (lpProd H₁ H₂ volume).symm)
    (b := (lpProd H₁ H₂ volume).symm) (isInvertible_together i₁ i)
  obtain ⟨c, -, hc⟩ := (hτ.isSignedLine.orients s t).exists_isMultiple
    (hτ'.isSignedLine.orients s t) (hτ.isSignedLine.isOperatorClass s t)
  have h5 := hc (greenTogether S₁ X) h3 h4
  have h6 := (hτ.isSignedLine.orients s t).mul_self h3 h4
  have h7 : c = 1 := by
    rw [h' (hω s t) m₁ i₁ m₂ i₂ (subset_hull _ m) i, ← h (hω s t) m₁ i₁ m₂ i₂ (subset_hull _ m) i]
      at h5
    linear_combination (1 - c) * h6 - τ s t (greenTogether S₁ X) * h5
  exact h7 ▸ hc

/-- Signs of limits which are equal where the degrees are equal. -/
private theorem mul_eq_neg_one_pow {ρ : 𝓛 → ℤ} (hρ : ∀ s, ρ s * ρ s = 1)
    (h : ∀ s t, d s = d t → ρ s * ρ t = 1) {s₀ t₀ : 𝓛} (h0 : ρ s₀ * ρ t₀ ≠ 1) (s t : 𝓛) :
    ρ s * ρ t = (-1) ^ (d s + d t).val := by
  have h1 : ∀ a b c : ZMod 2, a ≠ b → b ≠ c → a = c := by decide
  have h2 : ∀ a b : ZMod 2, a ≠ b → (-1 : ℤ) ^ (a + b).val = -1 := by decide
  have h3 : ρ s₀ * ρ t₀ = -1 := (mul_self_eq_one_iff.1 (by
    linear_combination ρ t₀ * ρ t₀ * hρ s₀ + hρ t₀)).resolve_left h0
  have h4 (s) : ρ s = ρ s₀ * (-1) ^ (d s + d s₀).val := by
    by_cases hs : d s = d s₀
    · rw [hs, CharTwo.add_self_eq_zero, ZMod.val_zero, pow_zero]
      linear_combination ρ s₀ * h s s₀ hs - ρ s * hρ s₀
    · rw [h2 _ _ hs]
      have h5 := h s t₀ (h1 _ _ _ hs fun h5 => h0 (h s₀ t₀ h5))
      linear_combination ρ t₀ * h5 - ρ s * hρ t₀ + ρ s₀ * h3 - ρ t₀ * hρ s₀
  have h5 : d s + d t = d s + d s₀ + (d t + d s₀) := by
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  rw [h4 s, h4 t, h5]
  linear_combination (-1) ^ (d s + d s₀).val * (-1) ^ (d t + d s₀).val * hρ s₀ -
    neg_one_pow_val_add (d s + d s₀) (d t + d s₀)

variable (h : AreAdjointSums hσ R₁ R₂ β₁ β₂ σ₁ σ₂ τ)

include h

omit [CompleteSpace H₁] in
/-- **These signs are unique** if the index is even. -/
theorem AreAdjointSums.isMultiple (h' : AreAdjointSums hσ R₁ R₂ β₁ β₂ σ₁ σ₂ τ') {s t : 𝓛}
    (hst : HasParity (greenHull σ (greenSum R₁ (adjoint R₂)) (termSum (β₁ s) (adjoint (β₂ s)))
      (termSum (β₁ t) (adjoint (β₂ t)))) 0) :
    IsMultiple 1 (greenHull σ (greenSum R₁ (adjoint R₂)) (termSum (β₁ s) (adjoint (β₂ s)))
      (termSum (β₁ t) (adjoint (β₂ t)))) (τ s t) (τ' s t) :=
  (h.isAdjointSum hst).isMultiple h.isGreenLine_left h.isGreenLine_right h.isGreenLine
    h'.isGreenLine (h'.isAdjointSum hst)

/-- **The sign of an operator beside an adjoint one.** -/
theorem AreAdjointSums.eq_mul {s t : 𝓛} {m n : ℕ} {b : ℝ →ᵇ H₂ →L[ℝ] H₂}
    {S₁ : SquarePaths H₁ × (Fin 0 → ℝ) →L[ℝ] SquarePaths H₁ × (Fin m → ℝ)}
    {S₂ : SquarePaths H₂ × (Fin 0 → ℝ) →L[ℝ] SquarePaths H₂ × (Fin n → ℝ)}
    {S₂' : SquarePaths H₂ × (Fin n → ℝ) →L[ℝ] SquarePaths H₂ × (Fin 0 → ℝ)} (hmn : Even (m + n))
    (hb₀ : Tendsto (fun t => b (σ * t)) atBot (𝓝 (β₂ s)))
    (hb₁ : Tendsto (fun t => b (σ * t)) atTop (𝓝 (β₂ t))) (hS : AreAdjoint R₂ b S₂ S₂')
    (m₁ : corner S₁ ∈ greenHull σ R₁ (β₁ s) (β₁ t)) (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible) :
    τ s t (greenTogether S₁ S₂') = σ₁ s t S₁ * σ₂ s t S₂ := by
  obtain ⟨d, hd⟩ := h.isGreenLine_right.exists_degree
  obtain ⟨υ, hυ⟩ := h.isGreenLine_right.exists_areAdjointSigns hd
  obtain ⟨ω, hω, -⟩ := hυ.exists_isSkewSign s t
  obtain ⟨m', i', h1⟩ := hυ.eq_mul hb₀ hb₁ hS i₂
  have m₂ : corner S₂ ∈ greenHull σ R₂ (β₂ s) (β₂ t) :=
    subset_hull (greenOperators σ R₂ (β₂ s) (β₂ t)) ⟨b, hb₀, hb₁, hS.corner_fst⟩
  obtain ⟨e, he⟩ := h.isGreenLine.exists_degree
  have h2 : HasParity (greenHull σ (greenSum R₁ (adjoint R₂)) (termSum (β₁ s) (adjoint (β₂ s)))
      (termSum (β₁ t) (adjoint (β₂ t)))) 0 := by
    have h3 := he s t (corner_greenTogether_mem m₁ m')
      (isInvertible_carried (isInvertible_together i₁ i'))
    rw [show 0 + n + (m + 0) = m + n by ring, ZMod.natCast_eq_zero_iff_even.2 hmn] at h3
    exact h3 ▸ he s t
  rw [h.isAdjointSum h2 hω m₁ i₁ m₂ i₂ m' i',
    hυ.eq_of_isSkewSign h.isGreenLine_right hω m₂ i₂ m' i', h1]
  have h3 := (hυ.isGreenLine.isSignedLine.orients s t).mul_self m' i'
  have h4 := neg_one_pow_mul_self ((d s).val * n)
  simp only [zero_mul, add_zero, zero_add, pow_zero, one_mul]
  linear_combination (σ₁ s t S₁ * (-1) ^ ((d s).val * n) * υ s t S₂') *
    (υ s t S₂' * υ s t S₂' * h4 + h3)

/-- **The signs of the adjoint operators** in direct sums. -/
theorem AreAdjointSums.exists_areAdjointSigns :
    ∃ d υ, AreAdjointSigns hσ R₂ β₂ d σ₂ υ ∧
      AreSumsOfSigns R₁ (adjoint R₂) σ β₁ (fun s => adjoint (β₂ s)) σ₁ υ τ := by
  have h₁ := h.isGreenLine_left
  have h₂ := h.isGreenLine_right
  obtain ⟨e, he⟩ := h₁.exists_degree
  obtain ⟨d, hd⟩ := h₂.exists_degree
  obtain ⟨υ, hυ⟩ := h₂.exists_areAdjointSigns hd
  obtain ⟨τ', hτ', hs⟩ := h₁.exists_sum_of_hasParity hυ.isGreenLine he hυ.hasParity
  have h' := hυ.areAdjointSums h₁ h₂ hτ' he hs
  obtain ⟨ρ, hρ, h1⟩ := hτ'.isSignedLine.exists_isMultiple h.isGreenLine.isSignedLine
  by_cases h2 : ∃ s t, ρ s * ρ t ≠ 1
  · obtain ⟨s₀, t₀, h2⟩ := h2
    obtain ⟨D, hD⟩ := h.isGreenLine.exists_degree
    have h3 (s t) (hst : D s = D t) : ρ s * ρ t = 1 := by
      have h4 := hD s t
      rw [hst, CharTwo.add_self_eq_zero] at h4
      obtain ⟨p, q, S, hS, hSi⟩ :=
        (h.isGreenLine.isSignedLine.isOperatorClass s t).exists_isInvertible
      have h5 := (h1 s t S hS hSi).symm.trans (h'.isMultiple h h4 S hS hSi)
      have h7 := (hτ'.isSignedLine.orients s t).mul_self hS hSi
      linear_combination τ' s t S * h5 + (1 - ρ s * ρ t) * h7
    refine ⟨_, _, hυ.twist h₂, fun s t => e s + e t, fun s => d s + 1, he,
      (hυ.twist h₂).hasParity, fun {s t p₁ q₁ p₂ q₂ S₁ S₂} m₁ m₂ i₁ i₂ => ?_⟩
    have h4 := corner_greenTogether_mem m₁ m₂
    have h5 := isInvertible_carried (a := (lpProd H₁ H₂ volume).symm)
      (b := (lpProd H₁ H₂ volume).symm) (isInvertible_together i₁ i₂)
    have h6 : D s + D t = e s + e t + (d s + d t) := by
      rw [← hD s t h4 h5, ← he s t m₁ i₁, ← hυ.hasParity s t m₂ i₂]
      push_cast
      ring
    rw [h1 s t _ h4 h5, mul_eq_neg_one_pow hρ h3 h2, h6, hs m₁ m₂ i₁ i₂]
    change _ = _ * (_ * (_ * ((-1) ^ (d s).val * (-1) ^ (d t).val * υ s t S₂)))
    rw [neg_one_pow_val_add (e s + e t), neg_one_pow_val_add (d s), add_mul, one_mul,
      neg_one_pow_val_add (d s * (e s + e t))]
    ring
  · push Not at h2
    refine ⟨d, υ, hυ, fun s t => e s + e t, d, he, hυ.hasParity,
      fun {s t _ _ _ _ _ _} m₁ m₂ i₁ i₂ => ?_⟩
    rw [h1 s t _ (corner_greenTogether_mem m₁ m₂)
      (isInvertible_carried (isInvertible_together i₁ i₂)), h2, one_mul, hs m₁ m₂ i₁ i₂]

end Sum

end FurtherProofs.InstantonKnot
