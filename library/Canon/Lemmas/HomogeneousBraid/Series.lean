/-
Exchanging the variables of a double power series; polynomial families of series.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Double power series and polynomial families

* `HomogeneousBraid.swapVars`: the ring endomorphism of `R⟦X⟧⟦Y⟧` that exchanges the variables.
* `HomogeneousBraid.IsPolyFun`: a function of integer variables that is given by a polynomial.
* `HomogeneousBraid.IsPolySeries`: a family of series with polynomial coefficients.

Lemma-level file: no notion of the library is defined here.
-/

namespace HomogeneousBraid

open PowerSeries

variable {R : Type*} [CommSemiring R]

/-- The ring endomorphism of double power series that exchanges the two variables. -/
noncomputable def swapVars : PowerSeries (PowerSeries R) →+* PowerSeries (PowerSeries R) where
  toFun f := PowerSeries.mk fun j => PowerSeries.mk fun i => coeff j (coeff i f)
  map_one' := by
    ext j i
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [coeff_one, hi, hj]
  map_mul' f g := by
    ext j i
    simp only [coeff_mk, coeff_mul, map_sum]
    exact Finset.sum_comm
  map_zero' := by
    ext j i
    simp
  map_add' f g := by
    ext j i
    simp

/-- The coefficients of a double series after the exchange of the variables. -/
@[simp]
theorem coeff_coeff_swapVars (f : PowerSeries (PowerSeries R)) (i j : ℕ) :
    coeff i (coeff j (swapVars f)) = coeff j (coeff i f) := by
  simp [swapVars]

variable {σ : Type*} {A : Type*} [CommRing A]

/-- `f` is a polynomial in its integer variables. -/
def IsPolyFun (f : (σ → ℤ) → A) : Prop :=
  ∃ p : MvPolynomial σ A, ∀ x, f x = MvPolynomial.eval (fun v => (x v : A)) p

/-- Every coefficient of the series `f x` is a polynomial in the integer variables `x`. -/
def IsPolySeries (f : (σ → ℤ) → PowerSeries A) : Prop :=
  ∀ j : ℕ, IsPolyFun fun x => coeff j (f x)

end HomogeneousBraid
