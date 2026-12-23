/-
Vertex operators on symmetric functions in power sums.
-/
import Canon.Homfly.TorusKnotExpansion
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Vertex operators

The symmetric functions are the polynomials in `X j = p_(j+1)` with coefficients in Laurent series
in the coupling over a `ℚ`-algebra `R`.  For `a` in `R` and an integer `m` the operator
`vertexOp a m` is the coefficient of `y^m` in
`exp (∑ ς(k a) p_k y^k / k) ∘ (p_k ↦ p_k + ς(k a) y^(-k))`, where `ς(a) = q^(a/2) - q^(-a/2)`.

## Main definitions

* `Homfly.TorusKnot.varsigma a`: the series `q^(a/2) - q^(-a/2)`.
* `Homfly.TorusKnot.shift a`: the substitution `p_k ↦ p_k + ς(k a) z^k`.
* `Homfly.TorusKnot.vertexCoeff a n`: the coefficient of `y^n` in `exp (∑ ς(k a) p_k y^k / k)`.
* `Homfly.TorusKnot.vertexOp a m`: the vertex operator.
-/

noncomputable section

namespace Homfly.TorusKnot

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The series `q^a` with `a` in any `ℚ`-algebra. -/
def expPow (a : R) : LaurentSeries R :=
  HahnSeries.ofPowerSeries ℤ R (PowerSeries.rescale a (PowerSeries.exp R))

/-- The series `q^(a/2) - q^(-a/2)`. -/
def varsigma (a : R) : LaurentSeries R :=
  expPow ((2⁻¹ : ℚ) • a) - expPow (-((2⁻¹ : ℚ) • a))

/-- The substitution `p_k ↦ p_k + ς(k a) z^k`. -/
def shift (a : R) :
    MvPolynomial ℕ (LaurentSeries R) →+* Polynomial (MvPolynomial ℕ (LaurentSeries R)) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) fun j =>
    Polynomial.C (MvPolynomial.X j) +
      Polynomial.C (MvPolynomial.C (varsigma (((j + 1 : ℕ) : R) * a))) * Polynomial.X ^ (j + 1)

/-- The coefficient of `y^n` in `exp (∑ ς(k a) p_k y^k / k)`. -/
def vertexCoeff (a : R) : ℕ → MvPolynomial ℕ (LaurentSeries R) :=
  SymmetricFunction.completeOfPowerSum fun k =>
    MvPolynomial.C (varsigma ((k : R) * a)) * MvPolynomial.X (k - 1)

/-- The coefficient of `y^n` in `exp (∑ ς(k a) p_k y^k / k)` for an integer `n`. -/
def vertexCoeffInt (a : R) (n : ℤ) : MvPolynomial ℕ (LaurentSeries R) :=
  if 0 ≤ n then vertexCoeff a n.toNat else 0

/-- The vertex operator: the coefficient of `y^m` in
`exp (∑ ς(k a) p_k y^k / k)` times the substitution `p_k ↦ p_k + ς(k a) y^(-k)`. -/
def vertexOp (a : R) (m : ℤ) :
    MvPolynomial ℕ (LaurentSeries R) →+ MvPolynomial ℕ (LaurentSeries R) where
  toFun G := (shift a G).sum fun j c => vertexCoeffInt a (m + j) * c
  map_zero' := by simp
  map_add' G H := by
    rw [map_add]
    exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) fun _ _ _ => mul_add _ _ _

end Homfly.TorusKnot
