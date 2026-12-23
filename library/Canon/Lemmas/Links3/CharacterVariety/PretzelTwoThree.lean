import Canon.Published3.CharacterVariety.PretzelTwoThree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The resultant of the trace equations of the pretzel knots `(-2, 3, 2 n + 1)`

The two trace equations have the degrees three and two in `z`, and so their resultant with respect
to `z` is a determinant of size five.

## Main results

* `Published3.PretzelTwoThree.inZ_traceP`, `inZ_traceQ`: the equations as polynomials in `z`.
* `Published3.PretzelTwoThree.traceResultant_eq_det`: their resultant as a determinant.
-/

noncomputable section

namespace Published3.PretzelTwoThree

open MvPolynomial

/-- Mapping a polynomial in `S_k` to another ring. -/
theorem map_chebyshevY {B : Type*} [CommRing B] [Algebra ℂ B]
    (f : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] B) (k : ℤ) :
    f (chebyshevY k) = Polynomial.aeval (f (X 1)) (Polynomial.Chebyshev.S ℂ k) := by
  rw [chebyshevY, Polynomial.aeval_algHom_apply]

/-- The Chebyshev polynomial `S_k` in the second of the variables `x`, `y`. -/
def chebyshev (k : ℤ) : MvPolynomial (Fin 2) ℂ :=
  Polynomial.aeval (X 1) (Polynomial.Chebyshev.S ℂ k)

/-- Mapping a polynomial in `S_k` to another ring. -/
theorem map_chebyshev {B : Type*} [CommRing B] [Algebra ℂ B]
    (f : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] B) (k : ℤ) :
    f (chebyshev k) = Polynomial.aeval (f (X 1)) (Polynomial.Chebyshev.S ℂ k) := by
  rw [chebyshev, Polynomial.aeval_algHom_apply]

/-- The polynomial `P` as a polynomial in `z`. -/
theorem inZ_traceP : inZ traceP =
    Polynomial.C (X 0 - X 0 * X 1) + Polynomial.C (-3 + X 0 ^ 2 + X 1 ^ 2) * Polynomial.X +
      Polynomial.C (-(X 0 * X 1)) * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X ^ 3 := by
  have h : (Polynomial.C 3 : Polynomial (MvPolynomial (Fin 2) ℂ)) = 3 := map_ofNat _ 3
  simp [traceP, inZ, h]
  ring

/-- The polynomial `Q_n` as a polynomial in `z`. -/
theorem inZ_traceQ (n : ℤ) : inZ (traceQ n) =
    Polynomial.C (chebyshev (n - 2) + chebyshev (n - 3) - chebyshev (n - 4) - chebyshev (n - 5) -
      chebyshev (n - 2) * X 0 ^ 2) +
      Polynomial.C ((chebyshev (n - 1) + chebyshev (n - 3) + chebyshev (n - 4)) * X 0) *
        Polynomial.X +
      Polynomial.C (-(chebyshev (n - 2) + chebyshev (n - 3))) * Polynomial.X ^ 2 := by
  have h (k : ℤ) : inZ (chebyshevY k) = Polynomial.C (chebyshev k) := by
    rw [map_chebyshevY, inZ, aeval_X]
    exact Polynomial.aeval_algebraMap_apply (Polynomial (MvPolynomial (Fin 2) ℂ)) (X 1) _
  simp only [traceQ, map_sub, map_add, map_mul, map_pow, h]
  simp [inZ]
  ring

/-- The degree of `P` in `z`. -/
theorem natDegree_inZ_traceP : (inZ traceP).natDegree = 3 := by
  rw [inZ_traceP]
  compute_degree!

/-- The degree of `Q_n` in `z`: at `y = 2` the coefficient of `z²` has the value `3 - 2 n`. -/
theorem natDegree_inZ_traceQ (n : ℤ) : (inZ (traceQ n)).natDegree = 2 := by
  rw [inZ_traceQ]
  compute_degree!
  intro h
  have h₁ := congrArg (aeval ![0, 2] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) h
  simp only [map_neg, map_add, map_chebyshev, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Polynomial.coe_aeval_eq_eval, Polynomial.Chebyshev.S_eval_two, map_zero] at h₁
  have h₂ : ((2 * n - 3 : ℤ) : ℂ) = 0 := by
    push_cast at h₁ ⊢
    linear_combination -h₁
  have h₃ := Int.cast_eq_zero.mp h₂
  omega

/-- The resultant of a polynomial of degree three and one of degree two. -/
theorem resultant_three_two {R : Type*} [CommRing R] (p₀ p₁ p₂ p₃ q₀ q₁ q₂ : R) :
    Polynomial.resultant (Polynomial.C p₀ + Polynomial.C p₁ * Polynomial.X +
      Polynomial.C p₂ * Polynomial.X ^ 2 + Polynomial.C p₃ * Polynomial.X ^ 3)
      (Polynomial.C q₀ + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₂ * Polynomial.X ^ 2)
      3 2 = Matrix.det !![p₀, p₁, p₂, p₃, 0; 0, p₀, p₁, p₂, p₃; q₀, q₁, q₂, 0, 0;
        0, q₀, q₁, q₂, 0; 0, 0, q₀, q₁, q₂] := by
  have h : Polynomial.sylvester (Polynomial.C p₀ + Polynomial.C p₁ * Polynomial.X +
      Polynomial.C p₂ * Polynomial.X ^ 2 + Polynomial.C p₃ * Polynomial.X ^ 3)
      (Polynomial.C q₀ + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₂ * Polynomial.X ^ 2)
      3 2 = !![q₀, 0, 0, p₀, 0; q₁, q₀, 0, p₁, p₀; q₂, q₁, q₀, p₂, p₁; 0, q₂, q₁, p₃, p₂;
        0, 0, q₂, 0, p₃] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Polynomial.sylvester, Fin.addCases, Polynomial.coeff_X, Polynomial.coeff_C]
  rw [Polynomial.resultant, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- **The determinant of the resultant**, with the coefficients of `P` and `Q_n` in its rows. -/
theorem traceResultant_eq_det (n : ℤ) {p₀ p₁ p₂ p₃ q₀ q₁ q₂ : MvPolynomial (Fin 2) ℂ}
    (hp₀ : p₀ = X 0 - X 0 * X 1) (hp₁ : p₁ = -3 + X 0 ^ 2 + X 1 ^ 2) (hp₂ : p₂ = -(X 0 * X 1))
    (hp₃ : p₃ = 1) (hq₀ : q₀ = chebyshev (n - 2) + chebyshev (n - 3) - chebyshev (n - 4) -
      chebyshev (n - 5) - chebyshev (n - 2) * X 0 ^ 2)
    (hq₁ : q₁ = (chebyshev (n - 1) + chebyshev (n - 3) + chebyshev (n - 4)) * X 0)
    (hq₂ : q₂ = -(chebyshev (n - 2) + chebyshev (n - 3))) :
    traceResultant n = Matrix.det !![p₀, p₁, p₂, p₃, 0; 0, p₀, p₁, p₂, p₃; q₀, q₁, q₂, 0, 0;
      0, q₀, q₁, q₂, 0; 0, 0, q₀, q₁, q₂] := by
  subst hp₀ hp₁ hp₂ hp₃ hq₀ hq₁ hq₂
  rw [traceResultant, natDegree_inZ_traceP, natDegree_inZ_traceQ, inZ_traceP, inZ_traceQ]
  exact resultant_three_two _ _ _ _ _ _ _

end Published3.PretzelTwoThree

end
