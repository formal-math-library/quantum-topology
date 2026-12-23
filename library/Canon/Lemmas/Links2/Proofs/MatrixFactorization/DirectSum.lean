/-
The projections of a direct sum of graded factorizations.
-/
import Canon.Lemmas.MatrixFactorization.Splitting
import Canon.Published2.FactorizationSum.Projection

/-!
# The projections of a direct sum of graded factorizations

The proofs define the projection of a direct sum onto a summand by its restrictions to the summands:
the identity on one of them and zero on the others.  This is the official projection, which takes a
component of an element of the direct sum.

## Main results

* `Published2.Links.MatrixFactorization.directSumπ_eq_projection`: the projections are equal.
-/

open CategoryTheory MatrixFactorization GradedFactorization

namespace Published2.Links.MatrixFactorization

/-- **The projections of a direct sum agree**: for every family of graded factorizations of one
potential and every summand the projection of the proofs is the official one. -/
theorem directSumπ_eq_projection {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {J : Type}
    [DecidableEq J] (F : J → GradedFactorization ι n w) (j : J) :
    directSumπ F j = FactorizationSum.projection F j := by
  refine directSum_hom_ext F fun k => Subtype.ext (LinearMap.ext fun x => ?_)
  rcases eq_or_ne k j with rfl | h
  · rw [directSumι_π_self]
    exact (DFinsupp.single_eq_same (β := fun j => (F j).carrier)).symm
  · rw [directSumι_π_of_ne F h]
    exact (DFinsupp.single_eq_of_ne (β := fun j => (F j).carrier) h.symm).symm

end Published2.Links.MatrixFactorization
