/-
The Euclidean Hodge star on two-forms in dimension four.
-/
import Canon.Gauge.KapustinWitten
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The Euclidean star

The antisymmetric symbol of four indices is a quotient of Vandermonde products, so the Euclidean
star of a skew two-form has the six values `(⋆ω)₀₃ = ω₁₂` and so on.

## Main results

* `KapustinWitten.starTwo_one_values`: the Euclidean star.
* `KapustinWitten.leviCivita_eq`: the antisymmetric symbol as a polynomial.
-/

open Matrix

noncomputable section

namespace KapustinWitten

variable {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸]

/-- The antisymmetric symbol as a quotient of Vandermonde products. -/
theorem leviCivita_eq (a b c d : Fin 4) :
    leviCivita ![a, b, c, d] = (((b : ℕ) : ℝ) - (a : ℕ)) * ((c : ℕ) - (a : ℕ)) *
      ((d : ℕ) - (a : ℕ)) * ((c : ℕ) - (b : ℕ)) * ((d : ℕ) - (b : ℕ)) *
      ((d : ℕ) - (c : ℕ)) / 12 := by
  have key : ∀ r : Fin 4 → Fin 4, vandermonde (fun i => ((r i : ℕ) : ℝ)) =
      (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix r id *
        vandermonde (fun i : Fin 4 => ((i : ℕ) : ℝ)) := fun r => by
    ext i j
    rw [mul_apply]
    simp [vandermonde_apply, one_apply]
  have h := congrArg det (key ![a, b, c, d])
  rw [det_mul, det_vandermonde, det_vandermonde, ← leviCivita] at h
  simp only [Fin.prod_univ_four, show Finset.Ioi (0 : Fin 4) = {1, 2, 3} by decide,
    show Finset.Ioi (1 : Fin 4) = {2, 3} by decide, show Finset.Ioi (2 : Fin 4) = {3} by decide,
    show Finset.Ioi (3 : Fin 4) = ∅ by decide] at h
  simp at h
  linarith

/-- **The Euclidean star** of a skew two-form. -/
theorem starTwo_one_values {ω : Fin 4 → Fin 4 → 𝔸} (hω : ∀ μ ν, ω ν μ = -ω μ ν) :
    starTwo 1 ω 0 3 = ω 1 2 ∧ starTwo 1 ω 1 3 = ω 2 0 ∧ starTwo 1 ω 2 3 = ω 0 1 ∧
      starTwo 1 ω 1 2 = ω 0 3 ∧ starTwo 1 ω 2 0 = ω 1 3 ∧ starTwo 1 ω 0 1 = ω 2 3 := by
  have h0 : ∀ μ, ω μ μ = 0 := fun μ => by
    have h2 : (2 : ℝ) • ω μ μ = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 (hω μ μ)
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [starTwo, leviCivita_eq, Fin.sum_univ_four, one_apply, h0,
      hω 1 0, hω 2 0, hω 3 0, hω 2 1, hω 3 1, hω 3 2] <;>
    module

end KapustinWitten
