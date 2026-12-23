/-
The open potential of a torus-knot brane is a polynomial in the Novikov variable.
-/
import Canon.Lemmas.GromovWitten.Proofs.HodgeValues
import Canon.Lemmas.GromovWitten.TorusKnotBrane.OpenPotential
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.DegreeBound
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The open potential as a polynomial in the Novikov variable

For given windings only finitely many degrees have open invariants, so the coefficient of the open
potential is a polynomial in the Novikov variable `𝔔`.  Its value at `𝔔 = 1` is the sum over all
degrees.

## Main results

* `GromovWitten.TorusKnotBrane.exists_polynomial_openPotential`
-/

open Finset

namespace GromovWitten.TorusKnotBrane

variable {P Q n : ℕ}

/-- There are no open invariants of windings `μ` in the degrees above `Q ∑ μ_j`, whatever classes
are inserted. -/
theorem openInvariant_eq_zero_of_lt (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) (g : ℕ)
    {μ : Fin (n + 1) → ℕ} (hμ : ∀ j, 0 < μ j) (γ : List (Fin 2 → ℚ)) {d : ℕ}
    (hd : Q * ∑ j, μ j < d) : openInvariant P Q g d μ γ = 0 := by
  rw [FurtherTheory.TorusKnotBrane.openInvariant_insertions hP hQ hμ γ,
    FurtherNotions.TorusKnotBrane.openInvariant_eq_zero hP hQ hPQ (hasHodgeNumbers g) hμ hd, mul_zero]

/-- **The open potential with `𝔔 = 1`.**  For positive windings `μ` the coefficient of the open
potential is a polynomial in the Novikov variable `𝔔`, of degree at most `Q ∑ μ_j`.  For numbers
`τ₀` and `τ₁` the terms of order `ℓ` of its value at `𝔔 = 1` add up to the sum of
`⟨(τ₀ 1 + τ₁ H)^ℓ⟩ / ℓ!` over all degrees `d`. -/
theorem exists_polynomial_openPotential (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) (g : ℕ)
    {μ : Fin (n + 1) → ℕ} (hμ : ∀ j, 0 < μ j) :
    ∃ p : Polynomial (MvPowerSeries (Fin 2) ℚ), p.natDegree ≤ Q * ∑ j, μ j ∧
      (p : PowerSeries (MvPowerSeries (Fin 2) ℚ)) =
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ) (openPotential P Q g (n + 1)) ∧
      ∀ (ℓ : ℕ) (τ₀ τ₁ : ℚ),
        ∑ l ∈ antidiagonal ℓ, MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![l.1, l.2])
            (p.eval 1) * (τ₀ ^ l.1 * τ₁ ^ l.2) =
          ∑ᶠ d, openInvariant P Q g d μ (List.replicate ℓ (τ₀ • 1 + τ₁ • ![0, (P : ℚ) + Q])) /
            ℓ.factorial := by
  set N := Q * ∑ j, μ j with hN
  set F := MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ) (openPotential P Q g (n + 1))
    with hF
  have h0 : ∀ d, N < d → PowerSeries.coeff d F = 0 := fun d hd => by
    ext l
    rw [hF]
    simp only [MvPowerSeries.coeff_apply, openPotential]
    erw [PowerSeries.coeff_mk]
    refine (if_pos hμ).trans ?_
    erw [openInvariant_eq_zero_of_lt hP hQ hPQ g hμ _ hd]
    exact zero_div _
  have hp : ((PowerSeries.trunc (N + 1) F : Polynomial (MvPowerSeries (Fin 2) ℚ)) :
      PowerSeries (MvPowerSeries (Fin 2) ℚ)) = F := by
    ext1 d
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hd
    · rfl
    · exact (h0 d (by omega)).symm
  refine ⟨PowerSeries.trunc (N + 1) F, Nat.lt_succ_iff.1 (PowerSeries.natDegree_trunc_lt F N), hp,
    fun ℓ τ₀ τ₁ => ?_⟩
  have hfin : ∀ d, d ∉ range (N + 1) → openInvariant P Q g d μ
      (List.replicate ℓ (τ₀ • 1 + τ₁ • ![0, (P : ℚ) + Q])) / (ℓ.factorial : ℚ) = 0 := fun d hd => by
    rw [openInvariant_eq_zero_of_lt hP hQ hPQ g hμ _ (by simpa using hd), zero_div]
  rw [finsum_eq_sum_of_support_subset _ (s := range (N + 1)) fun d hd => by
    by_contra h
    exact hd (hfin d h)]
  simp only [openInvariant_smul_add_smul_div_factorial hP hQ g _ hμ]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_mul, Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range, map_sum]
  simp [← hF]

end GromovWitten.TorusKnotBrane
