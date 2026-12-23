/-
Signs of operators over a line which are joined to operators that become complex linear.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Joined
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LinearPairs

/-!
# Operators which are joined to nearly complex linear ones

An operator `1 + b R` over a line may become complex linear beside a static operator only after a
segment that also moves its limits.  Its coherent sign is the product of two numbers, which belong
to the limits.

## Main result

* `FurtherProofs.InstantonKnot.IsGreenLine.exists_joined_linear`: **the signs of such operators.**
-/

open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory WithLp
open AffineMap (lineMap)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : PathOperator H} {J₀ C : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)} {σ : ℝ} {hσ : σ * σ = 1}
  {𝓛 : Type*} {β β' : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- **The signs of operators which are joined to nearly complex linear ones** by segments along
which they stay bounded below.  The turn `v` keeps the signs, and it commutes with the complex
structures if it acts on the first operator only.  Then the signs of the limits `s` and `φ s` are
equal, if this is so for one limit. -/
theorem IsGreenLine.exists_joined_linear (h : IsGreenLine hσ R β τ)
    (hβ : ∀ s, ∀ z : unitInterval,
      IsBelow (greenOperator R (.const ℝ (lineMap (β s) (β' s) (z : ℝ)))))
    (hJ : IsComplexFor (greenSum R R) J₀ C) (o : 𝓛 → 𝓛)
    {u : 𝓛 → unitInterval → (WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H))ˣ}
    {c : 𝓛 → unitInterval → WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    {j : 𝓛 → WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    (huc : ∀ s, IsTurnPath σ (greenSum R R) (γ := fun z => constTurn (u s z))
      (c := fun z => .const ℝ (c s z)) (g₀ := fun z => ((u s z).1, c s z))
      (g₁ := fun z => ((u s z).1, c s z)))
    (hj : ∀ s, (u s 1).1 * j s = J₀ * (u s 1).1)
    (hb : ∀ s, StaysBelow (greenSum R R) (.const ℝ (j s)) (greenSum
      (greenOperator R (.const ℝ (β' s))) (greenOperator R (.const ℝ (β' (o s)))))) :
    ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧ (∀ {s t}
      {U : unitInterval → (ℝ →ᵇ WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H))ˣ} {B J}, o s = o t →
      IsTurnPath σ (greenSum R R) (γ := fun z => (U z).1) (c := B)
        (g₀ := fun z => ((u s z).1, c s z)) (g₁ := fun z => ((u t z).1, c t z)) →
      (U 1).1 * J = .const ℝ J₀ * (U 1).1 → ∀ {p q}
        {S S' : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}, Even p → Even q →
          corner S ∈ greenHull σ R (β s) (β t) → corner S' ∈ greenHull σ R (β' s) (β' t) →
          S.IsInvertible → (∀ z : unitInterval, IsBelow (lineMap S S' (z : ℝ))) →
          BecomesLinear (greenSum R R) J
            (greenTogether S' (withoutBorder (greenOperator R (.const ℝ (β' (o s)))))) →
          τ s t S = ρ s * ρ t) ∧
      (IsInverse R → ∀ {φ v w} (hv : IsTurn R (constTurn v) (.const ℝ w)),
        KeepsLine φ hv.unknowns (turnValues (constTurn v))
          (fun s t => greenHull σ R (β s) (β t)) τ → (∀ s, β' (φ s) = turnedLimit v w (β' s)) →
        (∀ s, o (φ s) = o s ∧ u (φ s) = u s ∧ c (φ s) = c s ∧
          ∀ z, u s z * unitSum v 1 = unitSum v 1 * u s z) →
        J₀ * (unitSum v 1).1 = (unitSum v 1).1 * J₀ → ∀ {b p q}
          {S S' : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}, Even p → Even q →
            corner S ∈ greenHull σ R (β b) (β (φ b)) →
            corner S' ∈ greenHull σ R (β' b) (β' (φ b)) → S.IsInvertible →
            (∀ z : unitInterval, IsBelow (lineMap S S' (z : ℝ))) →
            BecomesLinear (greenSum R R) (.const ℝ (j b))
              (greenTogether S' (withoutBorder (greenOperator R (.const ℝ (β' (o b)))))) →
            τ b (φ b) S = 1 → ∀ s, ρ (φ s) = ρ s) := by
  obtain ⟨τ', h1, h2, h3⟩ := h.exists_joined_kept hβ
  obtain ⟨ρ, hρ, h4, h5⟩ := h1.exists_linear_of_pair hJ o huc hj hb
  refine ⟨ρ, hρ, fun {s t U B J} hst hU hJ' {p q S S'} hp hq hS hS' hi hz hb' => ?_,
    fun hR {φ v w} hv hk hφ hφ' hJv {b p q S S'} hp hq hS hS' hi hz hb' h1' => ?_⟩
  · obtain ⟨h6, h7⟩ := h2 hS hS' hi hz
    rw [← h7]
    exact h4 hst hU hJ' hp hq hS' h6 hb'
  · obtain ⟨h6, h7⟩ := h2 hS hS' hi hz
    refine h5 hR hv (h3 hk fun {s t T} hT => ?_) hφ hφ' hJv hp hq hS' h6 hb' (h7.trans h1')
    rw [hφ, hφ]
    exact hv.comp_comp_mem_of_const hT

end FurtherProofs.InstantonKnot
