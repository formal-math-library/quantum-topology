import Canon.Lemmas.Unicity.DimBound
import Canon.Published.PolynomialIdentity.Capelli

/-!
# The Capelli sum and the Capelli polynomial

The Capelli polynomial `Published.PolynomialIdentity.capelli n` is linear in `x₀, …, xₙ₋₁` and in
`y₀, …, yₙ`, and its products begin and end with some `y`. The products of the Capelli sum
`Capelli.capelliSum` of two families `x` and `y` of `n` ring elements begin with some `x`. So the
sum is the value of the polynomial with `1` in the place of `y₀`, and the value of the polynomial is
`y₀` times the sum.

## Main results

* `Published.Links.Capelli.capelliSum_eq`: the Capelli sum is a value of the Capelli polynomial.
* `Published.Links.Capelli.lift_capelli_eq`: every value of the Capelli polynomial is a Capelli sum
  multiplied by `y₀`.
-/

namespace Published.Links.Capelli

open PolynomialIdentity _root_.Capelli

variable {A : Type*} [Ring A] {n : ℕ}

/-- The alternating map `Published.PolynomialIdentity.capelliMap` is the first of the `y` times the
Capelli sum. -/
theorem capelliMap_eq (R : Type*) [CommRing R] [Algebra R A] (x : Fin n → A) (y : Fin (n + 1) → A) :
    capelliMap R y x = y 0 * capelliSum x (Fin.tail y) := by
  rw [capelliMap, MultilinearMap.alternatization_apply, capelliSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm]
  simp [MultilinearMap.mkPiAlgebraFin_apply, Fin.tail]

/-- **Values of the Capelli polynomial.** The value of `Published.PolynomialIdentity.capelli` at two
families `x` and `y` of elements of a ring is the first of the `y` times the Capelli sum
`Capelli.capelliSum` of `x` and the other `y`. -/
theorem lift_capelli_eq (x : Fin n → A) (y : Fin (n + 1) → A) :
    FreeAlgebra.lift ℤ (Sum.elim x y) (capelli n) = y 0 * capelliSum x (Fin.tail y) := by
  rw [capelli, capelliMap_eq, map_mul, FreeAlgebra.lift_ι_apply]
  refine congrArg (y 0 * ·) ?_
  refine (map_capelliSum (FreeAlgebra.lift ℤ (Sum.elim x y)).toRingHom _ _).trans ?_
  refine congrArg₂ capelliSum (funext fun i => ?_) (funext fun i => ?_)
  · simp
  · simp [Fin.tail]

/-- **The Capelli sum is a value of the Capelli polynomial.** The Capelli sum `Capelli.capelliSum`
of two families `x` and `y` of `n` elements of a ring is the value of
`Published.PolynomialIdentity.capelli` at `x` and at `1` followed by `y`. -/
theorem capelliSum_eq (x y : Fin n → A) :
    capelliSum x y = FreeAlgebra.lift ℤ (Sum.elim x (Fin.cons 1 y)) (capelli n) := by
  rw [lift_capelli_eq, Fin.cons_zero, one_mul, Fin.tail_cons]

end Published.Links.Capelli
