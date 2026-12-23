/-
The terms of MacMahon's master theorem in the two parts of the library.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.WKnot.MasterTheorem
import Canon.Published2.MacMahon

/-!
# The coefficients of MacMahon's master theorem

The term of the master sum of a square matrix in the proofs is the official coefficient of
MacMahon's master theorem; the exponents are a function there and a finitely supported function
here.

## Main results

* `Published2.Links.MacMahon.masterTerm_eq_coefficient`: the two agree for every matrix over a
  commutative ring and all exponents.
-/

namespace Published2.Links.MacMahon

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- **The coefficients of MacMahon's master theorem agree.**  The term of the proofs for a square
matrix `M` over a commutative ring and exponents `e` is the official coefficient for `M` and the
same exponents. -/
theorem masterTerm_eq_coefficient (M : Matrix ι ι R) (e : ι →₀ ℕ) :
    Canon.FiniteType.WKnot.masterTerm M e = Published2.MacMahon.coefficient M e :=
  congrArg (fun f => MvPolynomial.coeff f (∏ i, Canon.FiniteType.WKnot.rowForm M i ^ e i))
    (Finsupp.equivFunOnFinite.symm_apply_apply e)

end Published2.Links.MacMahon
