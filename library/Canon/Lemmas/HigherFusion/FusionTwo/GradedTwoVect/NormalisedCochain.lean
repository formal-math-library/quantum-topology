/-
Cochains that compare normalised 4-cocycles can be normalised.
-/
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Cocycle
import Mathlib.Tactic.Abel

/-!
# Normalised cochains

If two normalised 4-cocycles differ by the coboundary of a 3-cochain, they differ by the coboundary
of a 3-cochain that is trivial whenever its middle entry is.

* `HigherFusion.exists_normalised_coboundary`: the statement.
-/

open scoped Classical

namespace HigherFusion

private theorem cancel_coboundary {M : Type*} [CommGroup M]
    {x₁ x₂ x₃ y₁ y₂ z z' p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ : M}
    (h : x₁ * x₂ * x₃ * z' = y₁ * y₂ * z) :
    x₁ * (p₁ * p₂ / (p₃ * p₄)) * (x₂ * (p₅ * p₆ / (p₇ * p₂))) * (x₃ * (p₈ * p₉ / (p₅ * p₁))) * z' =
      y₁ * (p₈ * p₁₀ / (p₇ * p₃)) * (y₂ * (p₉ * p₆ / (p₁₀ * p₄))) * z := by
  replace h := congrArg Additive.ofMul h
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div] at h ⊢
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  abel

/-- A 3-cochain that compares two normalised 4-cocycles can be replaced by one that is trivial when
its middle entry is. -/
theorem exists_normalised_coboundary {M G : Type*} [CommGroup M] [Group G] {ω ω' : (Fin 4 → G) → M}
    (hω : IsNormalizedCocycle ω) (hω' : IsNormalizedCocycle ω') (ψ : G → G → G → M)
    (h : ∀ a b c d, ψ a b c * ψ a (b * c) d * ψ b c d * ω' ![a, b, c, d] =
      ψ (a * b) c d * ψ a b (c * d) * ω ![a, b, c, d]) :
    ∃ ψ' : G → G → G → M, (∀ a b, ψ' a 1 b = 1) ∧
      ∀ a b c d, ψ' a b c * ψ' a (b * c) d * ψ' b c d * ω' ![a, b, c, d] =
        ψ' (a * b) c d * ψ' a b (c * d) * ω ![a, b, c, d] := by
  have h₁ (a d : G) : ψ a 1 1 * ψ 1 1 d = ψ a 1 d := by
    have := h a 1 1 d
    rw [one_mul, mul_one, one_mul, hω'.apply_eq_one _ ⟨1, rfl⟩, hω.apply_eq_one _ ⟨1, rfl⟩, mul_one,
      mul_one, mul_right_comm, mul_comm] at this
    exact mul_left_cancel this
  have h₂ : ψ 1 1 1 = 1 := by simpa using h₁ 1 1
  let φ (a b : G) : M := if b = 1 then ψ a 1 1 else if a = 1 then (ψ 1 1 b)⁻¹ else 1
  have hφ₁ (a : G) : φ a 1 = ψ a 1 1 := if_pos rfl
  have hφ₂ (b : G) : φ 1 b = (ψ 1 1 b)⁻¹ := by
    by_cases hb : b = 1
    · rw [hb, hφ₁, h₂, inv_one]
    · exact (if_neg hb).trans (if_pos rfl)
  refine ⟨fun a b c => ψ a b c * (φ b c * φ a (b * c) / (φ (a * b) c * φ a b)), fun a b => ?_,
    fun a b c d => ?_⟩
  · simp only [one_mul, mul_one]
    rw [hφ₁, hφ₂, ← h₁ a b, mul_comm (φ a b), mul_div_mul_right_eq_div, div_eq_mul_inv,
      ← mul_inv, mul_comm (ψ 1 1 b), mul_inv_cancel]
  · have := cancel_coboundary (h a b c d) (p₁ := φ b c) (p₂ := φ a (b * c)) (p₃ := φ (a * b) c)
      (p₄ := φ a b) (p₅ := φ (b * c) d) (p₆ := φ a (b * c * d)) (p₇ := φ (a * (b * c)) d)
      (p₈ := φ c d) (p₉ := φ b (c * d)) (p₁₀ := φ (a * b) (c * d))
    simp only [mul_assoc] at this ⊢
    exact this

end HigherFusion
