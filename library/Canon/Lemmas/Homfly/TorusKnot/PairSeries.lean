/-
The factor by which two vertex operators fail to commute.
-/
import Canon.Lemmas.Homfly.TorusKnot.VarsigmaBasic
import Canon.Lemmas.SymmetricFunction.CompleteSeries

/-!
# The pair series

The series `exp (∑ ς(k a) ς(k b) t^k / k)` has the coefficients
`ς(a) ς(b) ς(h (a + b)) / ς(a + b)` for `h ≥ 1`.

## Main results

* `Homfly.TorusKnot.varsigma_mul_pairCoeff`: that formula without denominators.
-/

noncomputable section

namespace Homfly.TorusKnot

open SymmetricFunction PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The coefficients of `exp (∑ ς(k a) ς(k b) t^k / k)`. -/
def pairCoeff (a b : R) (h : ℕ) : LaurentSeries R :=
  completeOfPowerSum (fun k => varsigma ((k : R) * a) * varsigma ((k : R) * b)) h

/-- The series starts with `1`. -/
@[simp]
theorem pairCoeff_zero (a b : R) : pairCoeff a b 0 = 1 := by
  simp [pairCoeff, completeOfPowerSum]

/-- The series is symmetric. -/
theorem pairCoeff_comm (a b : R) (h : ℕ) : pairCoeff a b h = pairCoeff b a h := by
  simp_rw [pairCoeff, mul_comm (varsigma (_ * a))]

/-- The series is a quotient of quadratic polynomials. -/
theorem quadratic_mul_pairSeries (a b : R) :
    (1 - C (halfPow (a + b)) * X) * (1 - C (halfPow (-(a + b))) * X) *
        completeSeries (fun k => varsigma ((k : R) * a) * varsigma ((k : R) * b)) =
      (1 - C (halfPow (a - b)) * X) * (1 - C (halfPow (-(a - b))) * X) := by
  simp only [← completeSeries_neg_pow, ← completeSeries_add]
  congr 1
  funext k
  simp only [Pi.add_apply]
  rw [varsigma_mul_varsigma, halfPow_pow, halfPow_pow, halfPow_pow, halfPow_pow, ← mul_add,
    ← mul_sub, mul_neg, mul_neg]
  ring

/-- For `h ≥ 1` the coefficient is `ς(a) ς(b) ς(h (a + b)) / ς(a + b)`. -/
theorem varsigma_mul_pairCoeff (a b : R) {h : ℕ} (hh : 0 < h) :
    varsigma (a + b) * pairCoeff a b h =
      varsigma a * varsigma b * varsigma ((h : R) * (a + b)) := by
  set x := halfPow (a + b) with hx
  set x' := halfPow (-(a + b)) with hx'
  set A := halfPow (a - b) + halfPow (-(a - b)) with hA
  set P := fun k : ℕ => varsigma ((k : R) * a) * varsigma ((k : R) * b) with hP
  have hxx : x * x' = 1 := halfPow_mul_neg _
  have hq : (1 - C (x + x') * X + X ^ 2) * completeSeries P =
      1 - C A * X + X ^ 2 := by
    have e : ∀ u v : LaurentSeries R, u * v = 1 →
        (1 - C u * X) * (1 - C v * X) = 1 - C (u + v) * X + X ^ 2 := fun u v huv => by
      have : C (R := LaurentSeries R) u * C v = 1 := by rw [← map_mul, huv, map_one]
      rw [map_add]
      linear_combination (X ^ 2) * this
    rw [← e x x' hxx, hA, ← e _ _ (halfPow_mul_neg (a - b))]
    exact quadratic_mul_pairSeries a b
  have c0 : coeff 0 (completeSeries P) = 1 := by simp [constantCoeff_completeSeries]
  have c1 : coeff 1 (completeSeries P) = x + x' - A := by
    have := congrArg (coeff 1) hq
    simp [sub_mul, add_mul, mul_assoc, coeff_succ_X_mul, sq, coeff_one, constantCoeff_completeSeries] at this
    linear_combination this
  have c2 : coeff 2 (completeSeries P) = (x + x') * coeff 1 (completeSeries P) := by
    have := congrArg (coeff 2) hq
    simp [sub_mul, add_mul, mul_assoc, coeff_succ_X_mul, sq, coeff_one, constantCoeff_completeSeries] at this
    linear_combination this
  have crec : ∀ n, coeff (n + 3) (completeSeries P) =
      (x + x') * coeff (n + 2) (completeSeries P) - coeff (n + 1) (completeSeries P) := fun n => by
    have := congrArg (coeff (n + 3)) hq
    simp [sub_mul, add_mul, mul_assoc, coeff_succ_X_mul, sq, coeff_one, coeff_X] at this
    linear_combination this
  have hab : varsigma a * varsigma b = x + x' - A := varsigma_mul_varsigma a b
  have hs : varsigma (a + b) = x - x' := varsigma_eq_halfPow _
  have hn : ∀ n : ℕ, varsigma ((n : R) * (a + b)) = x ^ n - x' ^ n := fun n => by
    rw [varsigma_eq_halfPow, hx, hx', halfPow_pow, halfPow_pow, mul_neg]
  have key : ∀ n, (x - x') * coeff (n + 1) (completeSeries P) =
      (x + x' - A) * (x ^ (n + 1) - x' ^ (n + 1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => rw [c1]; ring
      | 1 => rw [c2, c1]; ring
      | n + 2 =>
        rw [crec, mul_sub, mul_left_comm, ih (n + 1) (by omega), ih n (by omega)]
        have e1 : x ^ (n + 1) * x * x' = x ^ (n + 1) := by rw [mul_assoc, hxx, mul_one]
        have e2 : x' ^ (n + 1) * x * x' = x' ^ (n + 1) := by rw [mul_assoc, hxx, mul_one]
        linear_combination (x + x' - A) * e1 - (x + x' - A) * e2
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  rw [hs, hn, hab]
  simpa [completeSeries, pairCoeff, hP] using key n

end Homfly.TorusKnot
