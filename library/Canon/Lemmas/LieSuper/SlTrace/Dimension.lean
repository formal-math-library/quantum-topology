/-
Weyl's dimension formula for the trace series of type A.
-/
import Canon.Lemmas.LieSuper.SlTrace.Series

/-!
# The constant term of the trace series

The coefficients of the alternant are symmetric in the weight and the diagonal variables, so the
constant term of the trace series at `μ` is the quotient of the Vandermonde products at `μ` and
at `ρ`: Weyl's dimension formula.

## Main results

* `SlTrace.eval_rhoVector_vandermondeProd_ne_zero`
* `SlTrace.eval_vandermondeProd_rhoVector_mul_coeff_zero_traceSeries`
* `SlTrace.natCast_card_mul_eval_vandermondeProd_rhoVector`
-/

noncomputable section

open Finset MvPolynomial

namespace SlTrace

variable {n : ℕ}

/-- The coefficients of the alternant are symmetric in the two sets of variables. -/
theorem eval_map_eval_coeff_alternantSeries_comm (k : ℕ) (μ x : Fin n → ℂ) :
    eval x (MvPolynomial.map (eval μ) (PowerSeries.coeff k (alternantSeries n))) =
      eval μ (MvPolynomial.map (eval x) (PowerSeries.coeff k (alternantSeries n))) := by
  rw [coeff_alternantSeries]
  simp only [map_sum, map_mul, map_pow, pairingForm, map_C, map_X, eval_C, eval_X]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  rw [Equiv.inv_apply, Equiv.Perm.sign_inv]
  congr 2
  exact Fintype.sum_equiv σ _ _ fun i => by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply, mul_comm]

/-- The Vandermonde product does not vanish at the Weyl vector. -/
theorem eval_rhoVector_vandermondeProd_ne_zero :
    eval (rhoVector n) (vandermondeProd n ℂ) ≠ 0 := by
  simp only [vandermondeProd, map_prod, map_sub, eval_X, rhoVector, sub_sub_sub_cancel_right]
  refine prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 fun h => ?_
  simp only [orderedPairs, mem_filter] at hp
  exact hp.2.ne' (Fin.ext (Nat.cast_injective h))

/-- **The constant term of the trace series** at `μ`, times the Vandermonde product at `ρ`, is
that at `μ`. -/
theorem eval_vandermondeProd_rhoVector_mul_coeff_zero_traceSeries (μ : Fin n → ℂ) :
    eval (rhoVector n) (vandermondeProd n ℂ) *
        eval (rhoVector n) (MvPolynomial.map (eval μ) (PowerSeries.coeff 0 (traceSeries n))) =
      eval μ (vandermondeProd n ℂ) := by
  have hV : ∀ ν : Fin n → ℂ,
      MvPolynomial.map (eval ν) (vandermondeProd n (MvPolynomial (Fin n) ℂ)) = vandermondeProd n ℂ :=
    fun ν => by simp [vandermondeProd]
  have hF : ∀ ν x : Fin n → ℂ, eval x (vandermondeProd n ℂ) *
      eval x (MvPolynomial.map (eval ν) (PowerSeries.coeff 0 (orbitSeries n))) =
      eval x (MvPolynomial.map (eval ν)
        (PowerSeries.coeff (0 + numPositiveRoots n) (alternantSeries n))) := fun ν x => by
    rw [← vandermondeProd_mul_coeff_orbitSeries, map_mul, map_mul, hV]
  have h0 : PowerSeries.coeff 0 (traceSeries n) = PowerSeries.coeff 0 (orbitSeries n) := by
    have h := congrArg (PowerSeries.coeff 0) (denominatorLift_mul_traceSeries n)
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul] at h ⊢
    rwa [show PowerSeries.constantCoeff (denominatorLift n) = 1 from by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_denominatorSeries, map_one],
      one_mul] at h
  have h1 : MvPolynomial.map (eval (rhoVector n)) (PowerSeries.coeff 0 (orbitSeries n)) = 1 := by
    rw [← PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_denominatorSeries n
  have h2 := hF (rhoVector n) μ
  rw [h1, map_one, mul_one] at h2
  rw [h0, hF, eval_map_eval_coeff_alternantSeries_comm, h2]

/-- **Weyl's dimension formula:** a space on which the powers of the diagonal matrices have the
traces of the trace series at `μ` has the dimension `Δ μ / Δ ρ`. -/
theorem natCast_card_mul_eval_vandermondeProd_rhoVector {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix κ κ ℂ) (μ : Fin n → ℂ)
    (hchar : ∀ (k : ℕ) (x : Fin n → ℂ), Matrix.trace (π (Matrix.diagonal x) ^ k) =
      (k.factorial : ℂ) *
        eval x (MvPolynomial.map (eval μ) (PowerSeries.coeff k (traceSeries n)))) :
    (Fintype.card κ : ℂ) * eval (rhoVector n) (vandermondeProd n ℂ) =
      eval μ (vandermondeProd n ℂ) := by
  rw [← eval_vandermondeProd_rhoVector_mul_coeff_zero_traceSeries μ, mul_comm]
  congr 1
  simpa using hchar 0 (rhoVector n)

end SlTrace

end
