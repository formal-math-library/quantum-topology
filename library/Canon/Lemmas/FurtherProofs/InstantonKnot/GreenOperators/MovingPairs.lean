/-
Signs of pairs of limits of operators over a line, and complex structures which move.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovingPartners
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairSigns

/-!
# Pairs of limits and moving complex structures

Two operators over a line become complex linear beside each other.  If the complex structure moves,
and if this stays true for two pairs of limits, then the product of their signs does not change.

## Main results

* `FurtherProofs.InstantonKnot.ArePartnerPaths.hasParity`: the index of operators between limits
  with one partner is even.
* `FurtherProofs.InstantonKnot.ArePairSigns.mul_eq_mul`: **moving complex structures.**
-/

open MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {R : PathOperator H}
  {R' : PathOperator H'} {σ : ℝ}

/-- **The index of operators** between two limits which have one partner is even. -/
theorem ArePartnerPaths.hasParity {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
    {p p' : unitInterval → H →L[ℝ] H} {q : unitInterval → H' →L[ℝ] H'}
    (h : ArePartnerPaths R R' J C p q) (h' : ArePartnerPaths R R' J C p' q)
    (hJ : IsComplexFor (greenSum R R') J C) (hσ : σ * σ = 1) (hR : IsGreen R) (hR' : IsGreen R') :
    HasParity (greenHull σ R (p 0) (p' 0)) 0 := by
  obtain ⟨D, hD⟩ := exists_isMoving_greenHull hσ continuous_const (fun _ => hR.sum hR')
    (continuous_besidePath h.continuous_fst h.continuous_snd)
    (continuous_besidePath h'.continuous_fst h'.continuous_snd) (h.isInvertible hJ)
    (h'.isInvertible hJ)
  have h1 {p : unitInterval → H →L[ℝ] H} :
      conjugateTerm J C (besidePath J C p q 1) = besidePath J C p q 1 := by
    rw [besidePath_one]
    exact hJ.conjugateTerm_linearTerm _
  have h2 : onUnknowns (greenSum R R') J C ∘L onUnknowns (greenSum R R') J C =
      -.id ℝ (SquarePaths (WithLp 2 (H × H'))) := ContinuousLinearMap.ext hJ.onUnknowns_onUnknowns
  have h3 : J.compLpL 2 volume ∘L J.compLpL 2 volume =
      -.id ℝ (SquarePaths (WithLp 2 (H × H'))) := ContinuousLinearMap.ext hJ.apply_apply
  have hc : ∀ T ∈ greenHull σ (greenSum R R') (besidePath J C p q 1) (besidePath J C p' q 1),
      IsAlmostComplex (onUnknowns (greenSum R R') J C) (J.compLpL 2 volume) T := by
    intro T hT
    have h4 := hJ.neg_comp_comp_mem_greenHull hT
    rw [h1, h1] at h4
    have h5 := comp_mem_approximable (J.compLpL 2 volume) ((hD.isOperatorClass 1).sub_mem hT h4)
    have h6 : J.compLpL 2 volume ∘L
        (-(J.compLpL 2 volume ∘L T ∘L onUnknowns (greenSum R R') J C) - T) =
          T ∘L onUnknowns (greenSum R R') J C - J.compLpL 2 volume ∘L T := by
      refine ContinuousLinearMap.ext fun f => ?_
      change J.compLpL 2 volume
        (-J.compLpL 2 volume (T (onUnknowns (greenSum R R') J C f)) - T f) =
          T (onUnknowns (greenSum R R') J C f) - J.compLpL 2 volume (T f)
      rw [map_sub, map_neg, hJ.apply_apply, neg_neg]
    rwa [h6] at h5
  have h4 := hD.hasParity (z₀ := 1) (hasParity_of_isAlmostComplex h2 h3 hc) 0
  rw [besidePath_zero, besidePath_zero] at h4
  intro m n S hS hi
  have h5 := corner_greenTogether_mem hS (T := withoutBorder (greenOperator R' (.const ℝ (q 0))))
    (subset_hull _ (const_mem_greenOperators σ R' (q 0)))
  exact h4 h5 (isInvertible_carried (isInvertible_together hi
    (isInvertible_withoutBorder (h.isInvertible_snd 0))))

variable {hσ : σ * σ = 1}

omit [CompleteSpace H] [CompleteSpace H'] in
/-- **The signs of direct sums** are unique if the index of the first summands is even. -/
theorem AreSumsOfSigns.isMultiple {𝓛 : Type*} {β₁ : 𝓛 → H →L[ℝ] H} {β₂ : 𝓛 → H' →L[ℝ] H'}
    {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
    {σ₂ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H') (SquarePaths H')}
    {τ υ : 𝓛 → 𝓛 →
      BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))}
    (h : AreSumsOfSigns R R' σ β₁ β₂ σ₁ σ₂ τ) (h' : AreSumsOfSigns R R' σ β₁ β₂ σ₁ σ₂ υ)
    (hτ : IsGreenLine hσ (greenSum R R') (fun s => termSum (β₁ s) (β₂ s)) τ)
    (hυ : IsGreenLine hσ (greenSum R R') (fun s => termSum (β₁ s) (β₂ s)) υ)
    (h₁ : IsGreenLine hσ R β₁ σ₁) (h₂ : IsGreenLine hσ R' β₂ σ₂) {s t : 𝓛}
    (he : HasParity (greenHull σ R (β₁ s) (β₁ t)) 0) :
    IsMultiple 1 (greenHull σ (greenSum R R') (termSum (β₁ s) (β₂ s)) (termSum (β₁ t) (β₂ t)))
      (τ s t) (υ s t) := by
  have hc := h₁.isSignedLine.isOperatorClass s t
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := hc.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := (h₂.isSignedLine.isOperatorClass s t).exists_isInvertible
  have h1 {τ} (h : AreSumsOfSigns R R' σ β₁ β₂ σ₁ σ₂ τ) : τ s t (greenTogether S₁ S₂) =
      (-1) ^ (p₁ * (p₂ + q₂)) * (σ₁ s t S₁ * σ₂ s t S₂) := by
    obtain ⟨e, d, he', -, h⟩ := h
    rw [h hS₁ hS₂ i₁ i₂, (he' s t).unique he hc, mul_zero, ZMod.val_zero, pow_zero, one_mul]
  have h2 := corner_greenTogether_mem hS₁ hS₂
  have h3 : (greenTogether S₁ S₂).IsInvertible := isInvertible_carried (isInvertible_together i₁ i₂)
  obtain ⟨c, -, h4⟩ := (hτ.isSignedLine.orients s t).exists_isMultiple
    (hυ.isSignedLine.orients s t) (hτ.isSignedLine.isOperatorClass s t)
  have h5 := (h1 h').symm.trans (h4 _ h2 h3)
  have h6 := (hτ.isSignedLine.orients s t).mul_self h2 h3
  rw [← h1 h] at h5
  have h7 : c = 1 := by
    linear_combination (1 - c) * h6 - τ s t (greenTogether S₁ S₂) * h5
  exact h7 ▸ h4

variable {𝓛 𝓜 : Type*} {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ υ : 𝓛 × 𝓜 → 𝓛 × 𝓜 →
    BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))}
  {J C : unitInterval → WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
  {E E' : LimitPath β → LimitPath β' → ℤ}

/-- **The product of the signs of two pairs** does not change if the complex structure moves. -/
theorem ArePairSigns.mul_eq_mul (hJ : Continuous J) (hC : Continuous C)
    (hJC : ∀ θ, IsComplexFor (greenSum R R') (J θ) (C θ))
    (h : ArePairSigns hσ R R' (J 0) (C 0) β β' τ₀ τ' τ E)
    (h' : ArePairSigns hσ R R' (J 1) (C 1) β β' τ₀ τ' υ E') {p p' : LimitPath β}
    {q q' : LimitPath β'} (hp : ∀ θ, ArePartnerPaths R R' (J θ) (C θ) p.1.2 q.1.2)
    (hp' : ∀ θ, ArePartnerPaths R R' (J θ) (C θ) p'.1.2 q'.1.2) {θ : unitInterval}
    (hθ : ArePartnerPaths R R' (J θ) (C θ) p'.1.2 q.1.2) :
    E p q * E p' q' = E' p q * E' p' q' := by
  have hR := h.isGreenLine_left.isGreen
  have hR' := h.isGreenLine_right.isGreen
  have h1 := (hp θ).hasParity hθ (hJC θ) hσ hR hR'
  rw [p.2, p'.2] at h1
  have h2 := h'.areSumsOfSigns.isMultiple h.areSumsOfSigns h'.isGreenLine h.isGreenLine
    (h.isGreenLine_left.comp Prod.fst) (h.isGreenLine_right.comp Prod.snd)
    (s := (p.1.1, q.1.1)) (t := (p'.1.1, q'.1.1)) h1
  obtain ⟨D, ς, hς, h3, h4⟩ := IsPathRatio.of_arePartnerPaths hσ hR hR' hJ hC hJC hp hp'
    (h.isPathRatio (hp 0) (hp' 0))
  refine IsPathRatio.eq ⟨D, ς, hς, fun m n S hS i => ?_, h4⟩ (h'.isPathRatio (hp 1) (hp' 1))
  rw [h3 S hS i, one_mul, one_mul]
  rw [besidePath_zero, besidePath_zero, p.2, p'.2, q.2, q'.2] at hS
  exact (h2 S hS i).trans (one_mul _)

end FurtherProofs.InstantonKnot
