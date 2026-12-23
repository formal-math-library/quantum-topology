/-
The coefficients of the open potential are polynomials in the Novikov variable.
-/
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.Insertions
import Canon.Lemmas.GromovWitten.Proofs.HodgeValues
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.DegreeBound

/-!
# The Novikov variable of the open potential

For windings `μ` only the degrees up to `Q ∑ μ_j` have open invariants, whatever the insertions are.
So the Novikov variable `𝔔` may be set to `1` in the open potential of a torus-knot brane.

## Main results

* `GromovWitten.TorusKnotBrane.exists_polynomial_eq_coeff_openPotential`: the coefficients of the
  open potential are polynomials in `𝔔`.
-/

namespace GromovWitten.TorusKnotBrane

/-- **The coefficient of the open potential at the windings `μ` is a polynomial in the Novikov
variable**, of degree at most `Q ∑ μ_j`. -/
theorem exists_polynomial_eq_coeff_openPotential {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (hPQ : P.Coprime Q) (g : ℕ) {n : ℕ} (μ : Fin (n + 1) →₀ ℕ) :
    ∃ p : Polynomial (MvPowerSeries (Fin 2) ℚ), p.natDegree ≤ Q * ∑ j, μ j ∧
      (p : PowerSeries (MvPowerSeries (Fin 2) ℚ)) =
        MvPowerSeries.coeff μ (openPotential P Q g (n + 1)) := by
  refine ⟨PowerSeries.trunc _ (MvPowerSeries.coeff μ (openPotential P Q g (n + 1))),
    Nat.lt_succ_iff.1 (PowerSeries.natDegree_trunc_lt _ _), PowerSeries.ext fun d => ?_⟩
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  refine ite_eq_left_iff.2 fun hd => ?_
  ext l
  simp only [map_zero, MvPowerSeries.coeff_apply, openPotential]
  erw [PowerSeries.coeff_mk]
  refine (ite_eq_right_iff.2 fun hμ => ?_).symm
  rw [FurtherTheory.TorusKnotBrane.openInvariant_insertions hP hQ hμ,
    FurtherNotions.TorusKnotBrane.openInvariant_eq_zero hP hQ hPQ (hasHodgeNumbers g) hμ (by omega),
    mul_zero, zero_div]

end GromovWitten.TorusKnotBrane
