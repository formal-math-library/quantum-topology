/-
The series of a knot is the motivic series of its quiver at multiples of one variable.
-/
import Canon.Lemmas.KnotsQuivers.NormalForm
import Canon.Lemmas.QuiverSeries.PlethysticExp
import Canon.Lemmas.QuiverSeries.Specialization

/-!
# Motivic series at multiples of one variable

* `KnotsQuivers.subst_motivicSeries`: the motivic series at `x_i = u_i x`.
* `KnotsQuivers.specializedSeries_eq_subst`: the substitution of the knots-quivers correspondence.
-/

noncomputable section

namespace KnotsQuivers

open Homfly

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (C : Matrix σ σ ℤ)

/-- **The motivic series at `x_i = u_i x`** is the specialised series with the multipliers
`q u_i`. -/
theorem subst_motivicSeries (u : σ → AQField) :
    MvPowerSeries.subst (fun i => PowerSeries.C (u i) * PowerSeries.X)
      ((motivicSeries C).map AQField.ofQ) = specializedSeries C fun i => AQField.q * u i := by
  ext r
  rw [coeff_specializedSeries, PowerSeries.coeff, QuiverSeries.coeff_specialize,
    Finsupp.single_eq_same]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_motivicSeries]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_div₀,
    map_zpow₀, map_neg, map_prod, map_pow, qPochhammerSelf, map_sub, map_one, ofQ_X]
  ring

/-- **The substitution of the knots-quivers correspondence**: the specialised series with the
multipliers `(-1) ^ t i a ^ α i q ^ l i` is the motivic series at
`x_i = a ^ α i q ^ (l i - 1) (-1) ^ t i x`. -/
theorem specializedSeries_eq_subst (t : σ → ℕ) (α l : σ → ℤ) :
    specializedSeries C
        (fun i => ((-1) ^ t i * AQField.a ^ α i * AQField.q ^ l i : AQFieldˣ)) =
      MvPowerSeries.subst (fun i => PowerSeries.C
          (((AQField.a ^ α i * AQField.q ^ (l i - 1) * (-1) ^ t i : AQFieldˣ)) : AQField) *
            PowerSeries.X) ((motivicSeries C).map AQField.ofQ) := by
  rw [subst_motivicSeries]
  congr 1
  funext i
  rw [← Units.val_mul, zpow_sub_one]
  congr 1
  simp only [mul_assoc, mul_left_comm AQField.q, inv_mul_cancel_left]
  rw [mul_left_comm, mul_comm ((-1) ^ t i)]

end KnotsQuivers
