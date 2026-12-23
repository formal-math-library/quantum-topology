import Canon.Lemmas.Links3.Proofs.CharacterVariety.APolynomial
import Canon.Published3.Knot.GroupAPolynomial

/-!
# The A-polynomial of a group with two elements

The proofs write an A-polynomial of a group with two elements `μ` and `ℓ` as a polynomial in `L`
over the polynomials in `M` with complex coefficients, the official definition as a polynomial in
two variables with integer coefficients.  The two agree whenever the pairs of eigenvalues are not
dense in the plane.  If they are dense, the official A-polynomials are `1` and `-1`, and the proofs
have none.
-/

open APolynomial MvPolynomial
open scoped Polynomial

namespace Published3.Links

variable {G : Type*} [Group G] {μ ℓ : G}

/-- **The A-polynomial of a group with two elements.** If the pairs of eigenvalues are not dense in
the plane, the A-polynomials in the sense of the proofs are the official ones, read as polynomials
in the first variable. -/
theorem isAPolynomialOf_iff_isGroupAPolynomial (h : deformationVariety G ℓ μ ≠ Set.univ)
    {B : ℂ[X][X]} : Canon.CharacterVariety.IsAPolynomialOf μ ℓ B ↔
      ∃ A : MvPolynomial (Fin 2) ℤ, IsGroupAPolynomial G ℓ μ A ∧
        toIterated (map (Int.castRingHom ℂ) A) = B :=
  APolynomials.isAPolynomialOf_iff.trans (and_iff_right h)

/-- If the pairs of eigenvalues are dense in the plane, there is no A-polynomial in the sense of the
proofs. -/
theorem not_isAPolynomialOf (h : deformationVariety G ℓ μ = Set.univ) (B : ℂ[X][X]) :
    ¬ Canon.CharacterVariety.IsAPolynomialOf μ ℓ B :=
  fun hB => (APolynomials.isAPolynomialOf_iff.1 hB).1 h

end Published3.Links
