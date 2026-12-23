/-
The quiver series in four variables is the motivic series at multiples of one variable.
-/
import Canon.KnotsQuivers.RefinedSeries
import Canon.Lemmas.KnotsQuivers.NormalForm
import Canon.Lemmas.QuiverSeries.PlethysticExp

/-!
# The quiver series in four variables and the motivic series

* `KnotsQuivers.refinedSeries_eq_subst`: at `t_c = -q` the series in four variables is the motivic
  series of the quiver at `x_i = a ^ α i Q ^ l i t_r ^ τ i q⁻¹ x`.
-/

noncomputable section

namespace KnotsQuivers

variable {σ : Type*} [Fintype σ] {F : Type*} [Field F]

/-- **The series of the Poincaré polynomials is a specialisation of the motivic series.** For
`t_c = -q` the quiver series in four variables is the motivic series of the quiver at
`x_i = a ^ α i Q ^ l i t_r ^ τ i q⁻¹ x`. -/
theorem refinedSeries_eq_subst (ι : RatFunc ℚ →+* F) (C : Matrix σ σ ℤ) (a Q tr : F)
    (α l τ : σ → ℤ) :
    refinedSeries C a Q tr (-ι RatFunc.X) α l τ =
      MvPowerSeries.subst (fun i => PowerSeries.C
          (a ^ α i * Q ^ l i * tr ^ τ i * (ι RatFunc.X)⁻¹) * PowerSeries.X)
        ((motivicSeries C).map ι) := by
  classical
  have hX : ι RatFunc.X ≠ 0 := (map_ne_zero ι).2 RatFunc.X_ne_zero
  ext r
  rw [refinedSeries, PowerSeries.coeff_mk, PowerSeries.coeff, QuiverSeries.coeff_specialize,
    Finsupp.single_eq_same]
  refine Finset.sum_congr (by congr!) fun d _ => ?_
  have h (c : F) (n : ℕ) : (c * (ι RatFunc.X)⁻¹) ^ n * ι RatFunc.X ^ n = c ^ n := by
    rw [← mul_pow, inv_mul_cancel_right₀ hX]
  have hprod : (∏ i, (a ^ α i * Q ^ l i * tr ^ τ i * (ι RatFunc.X)⁻¹) ^ d i) *
      ι RatFunc.X ^ (∑ i, d i) = ∏ i, (a ^ α i * Q ^ l i * tr ^ τ i) ^ d i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => h _ _
  rw [coeff_motivicSeries, ← hprod]
  simp only [map_mul, map_div₀, map_zpow₀, map_neg, map_prod, map_pow, qPochhammerSelf, map_sub,
    map_one, neg_sq]
  ring

end KnotsQuivers
