/-
The series behind the Drinfeld polynomials.
-/
import Canon.Lemmas.QuantumLoop.DrinfeldSeries
import Canon.Published2.QuantumLoop.DrinfeldSeries

/-!
# The series behind the Drinfeld polynomials

In the proofs the coefficients of the series `P` with `Ψ(u) P(u) = ν P(b u)` depend on the values
`Ψ r` and on the number `ν`, which takes the place of `Ψ 0`.  They are the coefficients of the
official series.

## Main results

* `Published2.Links.QuantumLoop.mk_drinfeldCoeff_eq`: for any number `ν`.
* `Published2.Links.QuantumLoop.mk_drinfeldCoeff`: for `ν = Ψ 0`.
-/

namespace Published2.Links.QuantumLoop

variable {K : Type*} [Field K]

/-- The coefficients of the proofs are those of the official series of the power series with the
coefficients `ν, Ψ 1, Ψ 2, …`. -/
theorem mk_drinfeldCoeff_eq (b ν : K) (Ψ : ℕ → K) :
    PowerSeries.mk (_root_.QuantumLoop.drinfeldCoeff b ν Ψ) =
      QuantumLoop.drinfeldSeries b (PowerSeries.mk (Function.update Ψ 0 ν)) := by
  refine congrArg PowerSeries.mk (funext fun n => ?_)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | n
    · rw [_root_.QuantumLoop.drinfeldCoeff, QuantumLoop.drinfeldCoeff]
    · rw [_root_.QuantumLoop.drinfeldCoeff, QuantumLoop.drinfeldCoeff, div_eq_inv_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, Function.update_self]
      refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
      rw [ih k k.2, PowerSeries.coeff_mk, Function.update_of_ne (by omega)]

/-- For `ν = Ψ 0` the coefficients of the proofs are those of the official series of the power
series with the coefficients `Ψ r`. -/
theorem mk_drinfeldCoeff (b : K) (Ψ : ℕ → K) :
    PowerSeries.mk (_root_.QuantumLoop.drinfeldCoeff b (Ψ 0) Ψ) =
      QuantumLoop.drinfeldSeries b (PowerSeries.mk Ψ) := by
  rw [mk_drinfeldCoeff_eq, Function.update_eq_self]

end Published2.Links.QuantumLoop
