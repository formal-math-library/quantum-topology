import Canon.Lemmas.Analysis.Complex.QuasiPolynomial
import Canon.Published.ComplexAnalysis.ExponentialPolynomial

/-!
# Exponential polynomials and quasipolynomials

An element of the monoid algebra of the frequencies over the polynomials gives a function on the
complex plane, a sum of polynomials times exponentials. This function is defined twice, and the two
homomorphisms of algebras are equal.
-/

namespace Published.Links.ExponentialPolynomial

/-- **The functions agree.** The homomorphism `Complex.QuasiPolynomial.eval`, which evaluates a
quasipolynomial, is `Published.ComplexAnalysis.exponentialPolynomial`. -/
theorem eval_eq : Complex.QuasiPolynomial.eval = ComplexAnalysis.exponentialPolynomial :=
  rfl

end Published.Links.ExponentialPolynomial
