/-
Signs which static operators have along a segment of limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Passages
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticPairs

/-!
# Signs of static operators along a segment

Coherent signs of operators over a line may have two labels for nearly the same limit. If operators
which go slowly from the first limit to the second one are invertible and have the sign one, then
the signs do not jump along the segment of the limits. So neither do the signs of direct sums.

## Main results

* `FurtherProofs.InstantonKnot.IsGreen.isStaticSign_lineMap`: **signs along a segment.**
* `FurtherProofs.InstantonKnot.AreAdjointSums.isStaticSign_of_path`: signs of operators beside
  adjoint ones, while the limits of both operators move.
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory Set
open AffineMap (lineMap lineMap_apply_module lineMap_apply_zero lineMap_apply_one)
open scoped BoundedContinuousFunction

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {σ : ℝ}

/-- Passages to the points of a segment are points of a segment. -/
private theorem passage_lineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℝ)
    (b b' : E) (z : ℝ) :
    passage k b (lineMap b b' z) = lineMap (.const ℝ b) (passage k b b') z := by
  ext1 t
  simp only [passage_apply, lineMap_apply_module, BoundedContinuousFunction.coe_add,
    BoundedContinuousFunction.coe_smul, Pi.add_apply, BoundedContinuousFunction.const_apply]
  module

/-- **Signs along a segment** of limits are static if the passage has the sign one. -/
theorem IsGreen.isStaticSign_lineMap {R : PathOperator H} (hR : IsGreen R) (hσ : σ * σ = 1)
    {b b' : H →L[ℝ] H} {k : ℝ} (hk : 0 < k)
    (hi : ∀ z : unitInterval, (greenOperator R (.const ℝ (lineMap b b' (z : ℝ)))).IsInvertible)
    (hi' : ∀ z : unitInterval,
      (greenOperator R (passage (σ * k) b (lineMap b b' (z : ℝ)))).IsInvertible)
    {τ : BorderFunction (SquarePaths H) (SquarePaths H)} (hτ : Orients (greenHull σ R b b') τ)
    (h1 : τ (withoutBorder (greenOperator R (passage (σ * k) b b'))) = 1) :
    IsStaticSign σ R (fun z : unitInterval => lineMap b b' (z : ℝ)) τ := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have e0 : lineMap b b' ((0 : unitInterval) : ℝ) = b := lineMap_apply_zero _ _
  have e1 : lineMap b b' ((1 : unitInterval) : ℝ) = b' := lineMap_apply_one _ _
  have hγ : Continuous fun z : unitInterval => lineMap b b' (z : ℝ) :=
    AffineMap.lineMap_continuous.comp continuous_subtype_val
  obtain ⟨D, hD⟩ := exists_isMoving_greenHull hσ (R := fun _ : unitInterval => R) continuous_const
    (fun _ => hR) (β₀ := fun _ => b) continuous_const hγ (fun _ => e0 ▸ hi 0) hi
  rw [← e1] at hτ
  obtain ⟨ς, hς, h2⟩ := hD.exists_orientsMoving (z₀ := 1) hτ
  have hm (z : unitInterval) : corner (withoutBorder (greenOperator R
      (passage (σ * k) b (lineMap b b' (z : ℝ))))) ∈ greenHull σ R b (lineMap b b' (z : ℝ)) :=
    greenOperator_passage_mem hσ hk R _ _
  have hc : Continuous fun z : unitInterval => greenOperator R
      (passage (σ * k) b (lineMap b b' (z : ℝ))) := by
    simp only [passage_lineMap, greenOperator_lineMap]
    exact AffineMap.lineMap_continuous.comp continuous_subtype_val
  have h3 := hς.eq_of_continuous (S := fun z => withoutBorder (greenOperator R
    (passage (σ * k) b (lineMap b b' (z : ℝ))))) (hc.prod_mapL ℝ continuous_const) hm
    (fun z => isInvertible_withoutBorder (hi' z)) 0 1
  have h4 := h2 _ (hm 1) (isInvertible_withoutBorder (hi' 1))
  have h5 : passage (σ * k) b b = .const ℝ b := by
    ext1 t
    exact AffineMap.lineMap_same_apply ..
  refine ⟨D, ς, ?_, ?_, ?_⟩
  · simpa only [e0] using hς
  · simp only [e0] at h3 ⊢
    rw [← h5, h3, h4, e1, h1, one_mul]
  · simpa only [e0] using h2

/-! ### Operators beside adjoint ones -/

variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {hσ : σ * σ = 1} {R₁ : PathOperator H} {R₂ : PathOperator H₂} {𝓛 : Type*} {β₁ : 𝓛 → H →L[ℝ] H}
  {β₂ : 𝓛 → H₂ →L[ℝ] H₂} {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {σ₂ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₂) (SquarePaths H₂)}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (WithLp 2 (H × H₂)))
    (SquarePaths (WithLp 2 (H × H₂)))}

/-- **Signs of operators beside adjoint ones** which do not jump while both limits move. -/
theorem AreAdjointSums.isStaticSign_of_path (h : AreAdjointSums hσ R₁ R₂ β₁ β₂ σ₁ σ₂ τ) {x x' : 𝓛}
    {γ₁ : Path (β₁ x) (β₁ x')} (hi₁ : ∀ z, (greenOperator R₁ (.const ℝ (γ₁ z))).IsInvertible)
    (h₁ : IsStaticSign σ R₁ γ₁ (σ₁ x x')) {γ₂ : Path (β₂ x) (β₂ x')}
    (hi₂ : ∀ z, (greenOperator R₂ (.const ℝ (γ₂ z))).IsInvertible)
    (h₂ : ∀ {d υ}, AreAdjointSigns hσ R₂ β₂ d σ₂ υ →
      IsStaticSign σ (adjoint R₂) (fun z => adjoint (γ₂ z)) (υ x x')) :
    IsStaticSign σ (greenSum R₁ (adjoint R₂)) (fun z => termSum (γ₁ z) (adjoint (γ₂ z)))
      (τ x x') := by
  obtain ⟨d, υ, h3, h4⟩ := h.exists_areAdjointSigns
  refine h4.isStaticSign (γ₁ := γ₁) (γ₂ := γ₂.map (adjoint (𝕜 := ℝ)).continuous) h.isGreenLine
    h.isGreenLine_left.isGreen h.isGreenLine_right.isGreen.adjoint hi₁ (fun z => ?_) h₁ (h₂ h3)
  have h5 := isInvertible_greenOperator_adjoint (hi₂ z)
  rwa [adjointTerm_const] at h5

end FurtherProofs.InstantonKnot
