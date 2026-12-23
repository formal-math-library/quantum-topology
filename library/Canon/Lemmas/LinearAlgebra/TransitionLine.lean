/-
The line of functions that transform by a multiplicative cocycle of unit complex numbers.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Lines of transforming functions

Let `C` be a nonempty set with a relation `R` under which any two points are related, and let each
related pair carry a unit complex number, multiplicative along the pairs.  The functions on `C`
that transform by these numbers form a line, on which `σ a * conj (ρ a)` does not depend on `a`.

## Main results

* `Complex.exists_transition_generator`: a function of modulus one spans the line.
* `Complex.mul_conj_eq_of_transition`: the Hermitian product does not depend on the point.
-/

open scoped ComplexConjugate

noncomputable section

namespace Complex

variable {C : Type*} {R : C → C → Type*} {t : ∀ {a b}, R a b → ℂ}

/-- When the numbers compose there is a function of modulus one that transforms by them, and
every such function is a multiple of it. -/
theorem exists_transition_generator [Nonempty C] (hR : ∀ a b, Nonempty (R a b))
    (ht : ∀ a b (r : R a b), ‖t r‖ = 1)
    (hadd : ∀ a b c (r : R a b) (r' : R b c) (r'' : R a c), t r'' = t r * t r') :
    ∃ u : C → ℂ, (∀ a, ‖u a‖ = 1) ∧ (∀ a b (r : R a b), u b = t r * u a) ∧
      ∀ σ : C → ℂ, (∀ a b (r : R a b), σ b = t r * σ a) → ∃ c : ℂ, σ = c • u := by
  obtain ⟨a₀⟩ := ‹Nonempty C›
  refine ⟨fun b => t (hR a₀ b).some, fun b => ht _ _ _, fun a b r => ?_, fun σ hσ => ?_⟩
  · show t (hR a₀ b).some = t r * t (hR a₀ a).some
    rw [hadd a₀ a b (hR a₀ a).some r (hR a₀ b).some, mul_comm]
  · refine ⟨σ a₀, funext fun b => ?_⟩
    rw [hσ a₀ b (hR a₀ b).some, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The product `σ a * conj (ρ a)` of two transforming functions is the same at related points. -/
theorem mul_conj_eq_of_transition {σ ρ : C → ℂ} {a b : C} {r : R a b} (ht : ‖t r‖ = 1)
    (hσ : σ b = t r * σ a) (hρ : ρ b = t r * ρ a) : σ b * conj (ρ b) = σ a * conj (ρ a) := by
  rw [hσ, hρ, map_mul, mul_mul_mul_comm, Complex.mul_conj', ht]
  simp

end Complex
