/-
The open potential of a torus-knot brane and the powers of a cohomology class.
-/
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.Insertions

/-!
# The open potential as the series of the powers of a class

The open potential of a torus-knot brane is the generating series of `⟨(τ₀ 1 + τ₁ H)^ℓ⟩ / ℓ!`, where
`1` and `H` are a basis of the equivariant cohomology of the resolved conifold.  Its coefficients
are the invariants with insertions `1` and `H`.

## Main results

* `GromovWitten.TorusKnotBrane.openInvariant_smul_add_smul_div_factorial`: for numbers `τ₀` and `τ₁`
  the terms of order `ℓ` of the open potential add up to `⟨(τ₀ 1 + τ₁ H)^ℓ⟩ / ℓ!`.
-/

open Finset

namespace GromovWitten.TorusKnotBrane

variable {P Q n : ℕ}

/-- **The open potential**: for numbers `τ₀` and `τ₁`, the terms of order `ℓ` of its coefficient at
the windings `μ` and the degree `d` add up to `⟨(τ₀ 1 + τ₁ H)^ℓ⟩ / ℓ!`. -/
theorem openInvariant_smul_add_smul_div_factorial (hP : 0 < P) (hQ : 0 < Q) (g d : ℕ)
    {μ : Fin (n + 1) → ℕ} (hμ : ∀ j, 0 < μ j) (ℓ : ℕ) (τ₀ τ₁ : ℚ) :
    openInvariant P Q g d μ (List.replicate ℓ (τ₀ • 1 + τ₁ • ![0, (P : ℚ) + Q])) / ℓ.factorial =
      ∑ l ∈ antidiagonal ℓ, MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![l.1, l.2])
        (PowerSeries.coeff d (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ)
          (openPotential P Q g (n + 1)))) * (τ₀ ^ l.1 * τ₁ ^ l.2) := by
  have hc (l : ℕ × ℕ) : MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![l.1, l.2])
      (PowerSeries.coeff d (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ)
        (openPotential P Q g (n + 1)))) = openInvariant P Q g d μ (List.replicate l.1 1 ++
          List.replicate l.2 ![0, (P : ℚ) + Q]) / ((l.1.factorial * l.2.factorial : ℕ) : ℚ) := by
    simp only [MvPowerSeries.coeff_apply, openPotential]
    erw [PowerSeries.coeff_mk]
    exact if_pos hμ
  have hS : (P : ℚ) + Q ≠ 0 := by positivity
  simp only [hc, FurtherTheory.TorusKnotBrane.openInvariant_insertions hP hQ hμ (_ ++ _),
    FurtherTheory.TorusKnotBrane.openInvariant_insertions hP hQ hμ (List.replicate ℓ _),
    List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]
  rw [show (τ₀ • 1 + τ₁ • ![0, (P : ℚ) + Q] : Fin 2 → ℚ) 0 * ∑ j, (μ j : ℚ) +
      ((τ₀ • 1 + τ₁ • ![0, (P : ℚ) + Q] : Fin 2 → ℚ) 1 -
        (τ₀ • 1 + τ₁ • ![0, (P : ℚ) + Q] : Fin 2 → ℚ) 0) * d / ((P : ℚ) + Q) =
      τ₀ * ∑ j, (μ j : ℚ) + τ₁ * d by simp; field_simp, (Commute.all _ _).add_pow', sum_mul,
    sum_div]
  refine sum_congr rfl fun l hl => ?_
  obtain rfl := mem_antidiagonal.1 hl
  have := Nat.factorial_ne_zero (l.1 + l.2)
  rw [nsmul_eq_mul, Nat.cast_add_choose, mul_pow, mul_pow]
  simp
  field_simp

end GromovWitten.TorusKnotBrane
