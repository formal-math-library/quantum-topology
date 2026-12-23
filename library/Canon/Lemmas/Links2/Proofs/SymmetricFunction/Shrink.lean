/-
The substitution of `(1 - Q) X` for the alphabet: the version of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.SymmetricFunction.Involution
import Canon.Lemmas.Links2.SymmetricFunction.OneSub
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Series

/-!
# The substitution of `(1 - Q) X`

The proofs substitute `(1 - Q) X` for the alphabet of symmetric functions over the integers.  On
symmetric functions this is the official plethystic substitution for the variable `Q` of power
series, and on power series in `Q` it is the official extension of that substitution.

## Main results

* `Published2.Links.SymmetricFunction.shrink_eq`: the substitutions in symmetric functions agree.
* `Published2.Links.SymmetricFunction.shrinkSeries_eq`: the substitutions in power series agree.
-/

open SkeinStructure

namespace Published2.Links.SymmetricFunction

/-- The substitution of `(1 - Q) X` in symmetric functions is the official one, for the variable `Q`
of power series. -/
theorem shrink_eq : PlaneCurve.shrink =
    Published2.SymmetricFunction.oneSub ℤ (PowerSeries.X : PowerSeries (MvPolynomial ℕ ℤ)) := by
  refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun m => ?_
  rw [PlaneCurve.shrink, Published2.SymmetricFunction.oneSub, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_X']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [elementary_eq, mul_comm, mul_comm (Published2.SymmetricFunction.elementary ℤ j)]
  rfl

/-- The substitution of `(1 - Q) X` in the power series in `Q` is the official one, for every power
series of symmetric functions. -/
theorem shrinkSeries_eq (G : PowerSeries (MvPolynomial ℕ ℤ)) :
    PlaneCurve.shrinkSeries G = Published2.SymmetricFunction.oneSubSeries ℤ G := by
  refine PowerSeries.ext fun l => ?_
  rw [Published2.SymmetricFunction.coeff_oneSubSeries, PlaneCurve.shrinkSeries,
    PowerSeries.coeff_mk, shrink_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => PowerSeries.coeff j
    (Published2.SymmetricFunction.oneSub ℤ PowerSeries.X (PowerSeries.coeff i G))]

end Published2.Links.SymmetricFunction
