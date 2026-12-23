import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.PDG.Fixture

/-!
# The polynomials in one variable as a p-DG algebra

In characteristic `p` the polynomials in a variable `x` of degree `2` are a p-DG algebra with the
differential `∂ x = x²`.
-/

noncomputable section

open MvPolynomial

namespace Published3.PDG

/-- The polynomials in one variable `x` of degree `2`, with `∂ x = x²`, in characteristic `p`. -/
def polynomialAlg (k : Type) [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p] : PDG.Alg k p 2 where
  carrier := MvPolynomial (Fin 1) k
  grading := PDG.Fixture.polyGrading k
  d := PDG.Fixture.polyDif k
  isPDGAlgebra := PDG.Fixture.isPDGAlgebra_polyDif k p

/-- The monomial `x ^ e` in the p-DG algebra of polynomials. -/
def xPow (k : Type) [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) :
    (polynomialAlg k p).carrier :=
  monomial (Finsupp.single 0 e) 1

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- The differential of `x ^ e` is `e x ^ (e + 1)`. -/
theorem d_xPow (e : ℕ) : (polynomialAlg k p).d (xPow k p e) = e • xPow k p (e + 1) := by
  refine (PDG.Fixture.polyDif_monomial k e 1).trans ?_
  show monomial (Finsupp.single 0 (e + 1)) ((e : k) * 1) =
    e • (monomial (Finsupp.single 0 (e + 1)) (1 : k))
  rw [← map_nsmul, nsmul_eq_mul]

/-- Exponents add. -/
theorem xPow_mul_xPow (a b : ℕ) : xPow k p a * xPow k p b = xPow k p (a + b) := by
  refine (monomial_mul (σ := Fin 1) (R := k)).trans ?_
  rw [← Finsupp.single_add, one_mul]
  rfl

/-- A multiple of `x ^ e` is zero only if the factor is divisible by `p`. -/
theorem nsmul_xPow_eq_zero_iff {n e : ℕ} : n • xPow k p e = 0 ↔ p ∣ n := by
  rw [← CharP.cast_eq_zero_iff k p n]
  show n • monomial (Finsupp.single 0 e) (1 : k) = 0 ↔ _
  rw [← map_nsmul, monomial_eq_zero, nsmul_eq_mul, mul_one]

end Published3.PDG
