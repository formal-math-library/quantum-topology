/-
Coherent signs and complex ones along paths of limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Linear

/-!
# The ratio of coherent signs and complex ones

The limits of operators over a line move along paths to complex linear limits.  So the coherent
signs of these operators can be compared with the complex ones.  The ratio is a product of two
numbers, which belong to the paths.

## Main definition

* `FurtherProofs.InstantonKnot.IsPathRatio`: the ratio for two paths of limits.

## Main results

* `FurtherProofs.InstantonKnot.IsGreenLine.exists_isPathRatio`: **ratios are products.**
* `FurtherProofs.InstantonKnot.IsPathRatio.eq`: there is only one ratio.
-/

open MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The signs `τ` of the operators with the limits `p₀ 0` and `p₁ 0` become `c` times the complex
signs if the limits move along the paths `p₀` and `p₁`. -/
def IsPathRatio (σ : ℝ) (R : PathOperator H) (J C : H →L[ℝ] H) (p₀ p₁ : unitInterval → H →L[ℝ] H)
    (τ : BorderFunction (SquarePaths H) (SquarePaths H)) (c : ℤ) : Prop :=
  ∃ (D : unitInterval → PathOperator H)
    (ς : unitInterval → BorderFunction (SquarePaths H) (SquarePaths H)),
    OrientsMoving D (fun z => greenHull σ R (p₀ z) (p₁ z)) ς ∧
      IsMultiple 1 (greenHull σ R (p₀ 0) (p₁ 0)) τ (ς 0) ∧
      IsMultiple c (greenHull σ R (p₀ 1) (p₁ 1))
        (complexSigns (onUnknowns R J C) (J.compLpL 2 volume)) (ς 1)

variable [CompleteSpace H] {σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*} {R : PathOperator H}
  {J C : H →L[ℝ] H} {p : 𝓛 → unitInterval → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- **The ratio of coherent signs and complex ones** is a product of two numbers, which belong to
the paths of limits. -/
theorem IsGreenLine.exists_isPathRatio (h : IsGreenLine hσ R (fun s => p s 0) τ)
    (hJ : IsComplexFor R J C) (hp : ∀ s, Continuous (p s))
    (hi : ∀ s z, (greenOperator R (.const ℝ (p s z))).IsInvertible)
    (h1 : ∀ s, conjugateTerm J C (p s 1) = p s 1) :
    ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧
      ∀ s t, IsPathRatio σ R J C (p s) (p t) (τ s t) (ρ s * ρ t) := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨ς, hς, h2, h3⟩ := IsGreenLine.exists_orientsMoving (hσ := hσ) (τ := τ) (R := fun _ => R)
    (β := fun z s => p s z) (z₀ := 0) continuous_const (fun _ => h.isGreen) h hp hi
  obtain ⟨ρ, hρ, h4⟩ := (hς 1).exists_isMultiple_complexSigns hJ h1
  refine ⟨ρ, hρ, fun s t => ?_⟩
  obtain ⟨D, hD⟩ := h3 s t
  have h5 : ρ s * ρ t * (ρ s * ρ t) = 1 := by rw [mul_mul_mul_comm, hρ, hρ, one_mul]
  exact ⟨D, fun z => ς z s t, hD, h2 s t, fun _ _ S hS i => by
    rw [h4 s t S hS i, ← mul_assoc, h5, one_mul]⟩

/-- There is only one ratio for two paths of limits. -/
theorem IsPathRatio.eq {σ : ℝ} {p₀ p₁ : unitInterval → H →L[ℝ] H}
    {τ : BorderFunction (SquarePaths H) (SquarePaths H)} {c c' : ℤ}
    (h : IsPathRatio σ R J C p₀ p₁ τ c) (h' : IsPathRatio σ R J C p₀ p₁ τ c') : c = c' := by
  obtain ⟨D, ς, hς, h0, h1⟩ := h
  obtain ⟨D', ς', hς', h0', h1'⟩ := h'
  have h2 := hς.isMultiple (hς'.of_isMoving hς.toIsMoving) (c := 1) (z₀ := 0) (fun p q S hS i => by
    rw [h0 S hS i, h0' S hS i, one_mul, one_mul]) 1
  obtain ⟨p, q, S, hS, i⟩ := (hς.isOperatorClass 1).exists_isInvertible
  have h3 := (hς.orients 1).mul_self hS i
  have h4 := h2 S hS i
  rw [h1 S hS i] at h3 h4
  rw [h1' S hS i] at h4
  refine mul_right_cancel₀ (b := complexSigns (onUnknowns R J C) (J.compLpL 2 volume) S)
    (fun h => ?_) (h4.trans (one_mul _)).symm
  simp [h] at h3

end FurtherProofs.InstantonKnot
