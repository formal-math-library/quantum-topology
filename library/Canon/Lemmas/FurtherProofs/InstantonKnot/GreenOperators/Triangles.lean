/-
Signs of operators between three limits which move with a parameter.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Sum

/-!
# Signs around a triangle

The signs of operators `1 + b R` with given limits are coherent, but each limit may change the signs
of all operators which begin or end there.  In the product of the signs of three operators which
lead around a triangle of limits these changes cancel.  So this product does not change if the Green
operator `R`, the limits and the operators move.

## Main result

* `FurtherProofs.InstantonKnot.IsGreenLine.mul_mul_eq_of_path`: **the signs around a triangle.**
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {σ : ℝ}

/-- **The signs around a triangle** of limits are the same at both ends of a path. -/
theorem IsGreenLine.mul_mul_eq_of_path {hσ : σ * σ = 1} {R : unitInterval → PathOperator H}
    (hR : Continuous R) (hG : ∀ z, IsGreen (R z)) {β : unitInterval → Fin 3 → H →L[ℝ] H}
    (hβ : ∀ i, Continuous fun z => β z i)
    (hi : ∀ z i, (greenOperator (R z) (.const ℝ (β z i))).IsInvertible)
    {τ τ' : Fin 3 → Fin 3 → BorderFunction (SquarePaths H) (SquarePaths H)}
    (hτ : IsGreenLine hσ (R 0) (β 0) τ) (hτ' : IsGreenLine hσ (R 1) (β 1) τ')
    {m n m' n' m'' n'' : ℕ}
    {T : unitInterval → SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    {T' : unitInterval → SquarePaths H × (Fin m' → ℝ) →L[ℝ] SquarePaths H × (Fin n' → ℝ)}
    {T'' : unitInterval → SquarePaths H × (Fin m'' → ℝ) →L[ℝ] SquarePaths H × (Fin n'' → ℝ)}
    (hT : Continuous T) (hT' : Continuous T') (hT'' : Continuous T'')
    (h01 : ∀ z, corner (T z) ∈ greenHull σ (R z) (β z 0) (β z 1))
    (h12 : ∀ z, corner (T' z) ∈ greenHull σ (R z) (β z 1) (β z 2))
    (h02 : ∀ z, corner (T'' z) ∈ greenHull σ (R z) (β z 0) (β z 2))
    (i01 : ∀ z, (T z).IsInvertible) (i12 : ∀ z, (T' z).IsInvertible)
    (i02 : ∀ z, (T'' z).IsInvertible) :
    τ 0 1 (T 0) * τ 1 2 (T' 0) * τ 0 2 (T'' 0) =
      τ' 0 1 (T 1) * τ' 1 2 (T' 1) * τ' 0 2 (T'' 1) := by
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨ρ, hρ, h1⟩ := hτ.isSignedLine.exists_eq_mul hτ'.isSignedLine
    (𝒟 := fun z i j => greenHull σ (R z) (β z i) (β z j)) (z₀ := (0 : unitInterval)) (z₁ := 1)
    (fun z i j k => .of_forall fun a => ((hG z).isGlueing hσ a (hi z i) (hi z j) (hi z k)).hull)
    ⟨2, .of_forall fun a => .of_forall (isBoundedBy_timePieces hσ a)⟩ fun i j =>
      exists_isMoving_greenHull hσ hR hG (hβ i) (hβ j) (hi · i) (hi · j)
  rw [h1 0 1 hT h01 i01, h1 1 2 hT' h12 i12, h1 0 2 hT'' h02 i02]
  linear_combination -(τ 0 1 (T 0) * τ 1 2 (T' 0) * τ 0 2 (T'' 0)) *
    (ρ 1 * ρ 1 * ρ 2 * ρ 2 * hρ 0 + ρ 2 * ρ 2 * hρ 1 + hρ 2)

end FurtherProofs.InstantonKnot
