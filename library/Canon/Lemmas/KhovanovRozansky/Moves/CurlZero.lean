/-
The first Reidemeister move for `n = 0`.
-/
import Canon.Lemmas.KhovanovRozansky.Wiring
import Canon.Lemmas.MatrixFactorization.UnitDerivative

/-!
# The first Reidemeister move for `n = 0`

For `n = 0` the potential `x₁ - x₀` of a boundary with two marks is linear: its partial
derivative with respect to `x₁` is the constant `1`.  Every graded factorization of such a
potential is contractible, and any two complexes of graded factorizations of it are equivalent
(`MatrixFactorization.complexEquiv_of_pderiv_eq_C`).  In particular the complex of a curl is
equivalent to the shifted complex of an arc
(`KhovanovRozansky.complexEquiv_wiringComplex_curl_core_zero`), whatever the two complexes are.
-/

open MatrixFactorization

namespace KhovanovRozansky

/-- **Move I for `n = 0`.** -/
theorem complexEquiv_wiringComplex_curl_core_zero (s : Bool) {ι : Type} (f : Fin 2 → ι)
    (_hf : Function.Injective f) {t : ι} (_ht : ∀ x, x ∉ Set.range f ↔ x = t) :
    ComplexEquiv
      (wiringComplex 0 [PieceCode.crossing s t (f 1) (f 0) t] f
        ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (0 + 1) - MvPolynomial.X 0 ^ (0 + 1)))
      (shiftIter 1 (wiringComplex 0 [PieceCode.arc (0 : Fin 2) 1] id
        ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (0 + 1) - MvPolynomial.X 0 ^ (0 + 1)))) :=
  complexEquiv_of_pderiv_eq_C 1 one_ne_zero (by simp) _ _

end KhovanovRozansky
