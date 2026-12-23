/-
Divided differences are leading coefficients of interpolation polynomials.
-/
import Canon.Bridge.Proofs.HenningsSmall.CentralTop
import Mathlib.LinearAlgebra.Lagrange

/-!
# Divided differences

`HenningsSmall.dividedDiff y f S` is the divided difference of the values `f r` at the nodes `y r`
for `r ∈ S`.  It is the coefficient of the highest possible power in Mathlib's interpolation
polynomial `Lagrange.interpolate S y f`.

## Main statements

* `Published2.Links.Interpolation.dividedDiff_eq`
-/

open Polynomial

namespace Published2.Links.Interpolation

/-- **Divided differences agree with interpolation.**  For all nodes `y`, all values `f` and every
finite set `S` the divided difference is the coefficient of degree `#S - 1` of the interpolation
polynomial.  The nodes need not be different; both sides then take the inverse of `0` to be `0`. -/
theorem dividedDiff_eq {ι k : Type*} [DecidableEq ι] [Field k] (y f : ι → k) (S : Finset ι) :
    HenningsSmall.dividedDiff y f S = (Lagrange.interpolate S y f).coeff (S.card - 1) := by
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : (∏ j ∈ S.erase i, (X - C (y j))).coeff (S.card - 1) = 1 := by
    simpa [hi] using (monic_prod_X_sub_C y (S.erase i)).coeff_natDegree
  simp [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod, h]

end Published2.Links.Interpolation
