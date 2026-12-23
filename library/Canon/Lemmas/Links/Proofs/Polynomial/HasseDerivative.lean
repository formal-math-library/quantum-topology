import Canon.Lemmas.NumberTheory.Roth.Defs
import Canon.Published.Polynomial.HasseDerivative

/-!
# The two Hasse derivatives in several variables

Roth's lemma is proved with the Hasse derivatives `MvPolynomial.hasseDeriv I` of polynomials in
several variables.  They are the Hasse derivatives `Published.Polynomial.mvHasseDeriv I`.
-/

namespace Published.Links.Polynomial

/-- For every commutative semiring `R`, every set `σ` of variables and every multi-index `I`, the
operator `MvPolynomial.hasseDeriv I` on polynomials equals the Hasse derivative
`Published.Polynomial.mvHasseDeriv I`. -/
theorem hasseDeriv_eq_mvHasseDeriv {σ R : Type*} [CommSemiring R] (I : σ →₀ ℕ) :
    (MvPolynomial.hasseDeriv I : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) =
      Published.Polynomial.mvHasseDeriv I :=
  rfl

end Published.Links.Polynomial
