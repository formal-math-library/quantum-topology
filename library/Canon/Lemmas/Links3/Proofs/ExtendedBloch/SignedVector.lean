import Canon.Lemmas.ExtendedBloch.CuspVectors
import Canon.Lemmas.Links3.Proofs.ExtendedBloch.DecoratedSimplex

/-!
# The vector up to sign of a matrix

The proofs on the extended Bloch group attach to every matrix of determinant one a nonzero vector of
the plane up to sign, its first column. The official decorated simplices have the same vectors.

## Main results

* `Published3.Links.IdealDecoration.vectorEquiv_cusp`: the vector of a matrix is the official one.
-/

open scoped MatrixGroups

namespace Published3.Links.IdealDecoration

/-- **Vector of a matrix.** The vector up to sign that the proofs attach to a matrix is the official
one. -/
theorem vectorEquiv_cusp (g : SL(2, ℂ)) :
    vectorEquiv (DecoratedSimplex.SignedVec.cusp g) = Published3.SignedVector.ofMatrix g := by
  rw [DecoratedSimplex.SignedVec.cusp, DecoratedSimplex.smul_mk]
  refine congrArg (Quotient.mk Published3.signSetoid) (Subtype.ext (funext fun i => ?_))
  fin_cases i <;> simp [DecoratedSimplex.act] <;> rfl

end Published3.Links.IdealDecoration
