import Canon.Algebra.BigOperators.QPochhammerSymbol
import Canon.Lemmas.Homfly.SymmetricColoured.QProperShifted

/-!
# Products of shifted brackets

`Homfly.SymColour.shiftProd a v z` is the product of the brackets `a v ^ t - a⁻¹ v ^ (-t)` for
`0 ≤ t < z`, and `0` for negative `z`.  Up to a monomial it is the official `q`-Pochhammer symbol
`(a²; v²)_z`.

## Main results

* `Published2.Links.QSeries.shiftProd_natCast_eq`: the agreement for every natural number.
-/

open Finset Homfly.SymColour

namespace Published2.Links.QSeries

variable {K : Type*} [Field K]

/-- **The product of shifted brackets is a `q`-Pochhammer symbol**: for units `a` and `v` of a field
and every natural number `n`, the product of `a v ^ t - a⁻¹ v ^ (-t)` over `t < n` is
`(-1) ^ n a ^ (-n) v ^ (-n (n - 1) / 2) (a²; v²)_n`. For negative integers, where the symbol is not
defined, the product is `0` by `Homfly.SymColour.shiftProd_of_neg`. -/
theorem shiftProd_natCast_eq (a v : Kˣ) (n : ℕ) :
    shiftProd a v n = (-1) ^ n * (a : K)⁻¹ ^ n * (v : K)⁻¹ ^ (n * (n - 1) / 2) *
      Ring.qPochhammer ((a : K) ^ 2) ((v : K) ^ 2) n := by
  have ha : (a : K) ≠ 0 := a.ne_zero
  have hv : (v : K) ≠ 0 := v.ne_zero
  rw [shiftProd_natCast, Ring.qPochhammer, ← Finset.sum_range_id, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.card_range n, ← Finset.prod_const, ← Finset.prod_const, Finset.card_range,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  rw [shiftBrc]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, zpow_natCast, Units.val_pow_eq_pow_val,
    inv_pow, ← pow_mul, mul_comm 2 t]
  field_simp
  ring

end Published2.Links.QSeries
