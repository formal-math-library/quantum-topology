import Canon.Lemmas.FloerLinks.GrigsbyNi.Coefficients
import Canon.Published2.AnnularKhovanov.Matrix

/-!
# The rows of the sutured annular differential

The proof that sutured annular homology of rank one over the field with two elements has rank one
over the rational numbers uses the rows of one annular degree of the integral differential.

* `Published2.Links.AnnularRows.annularRows_apply`: these rows are the rows of the official matrix,
  filled up with zeros.
-/

open Diagram KhovanovB FloerLinks.GrigsbyNi Published2.AnnularKhovanov

namespace Published2.Links.AnnularRows

/-- **The rows of annular degree `k`** of the proof are the rows of the official matrix of this
degree, with the entry `0` at the generators of other degrees, for every annular diagram. -/
theorem annularRows_apply (A : AnnularPD) (k : ℤ)
    (x : {x : EnhancedState A.toPD // kDegree A x = k}) (y : EnhancedState A.toPD) :
    annularRows A k x y = if h : kDegree A y = k then annularMatrix A k x ⟨y, h⟩ else 0 := by
  have h (z : EnhancedState A.toPD) : annularDifferential ℤ A (Pi.single x.1 1) z =
      annularRows A k x z := by
    change Matrix.vecMul (Pi.single x.1 1) _ z = _
    rw [Matrix.single_one_vecMul]
    simp [annularRows]
  split_ifs with hy
  · exact (h y).symm
  · exact if_neg fun hxy => hy (by rw [hxy, x.2, add_zero])

end Published2.Links.AnnularRows
