import Canon.FockGoncharov.DonaldsonThomas.Proofs.ExchangeRun
import Canon.Published2.ClusterEnsemble.Projection

/-!
# The coordinates of a seed with principal coefficients

From the values of the cluster variables and of the coefficients of a seed with the extended
exchange matrix `B` the proofs compute the values of the coordinates of the seed, monomials with the
columns of `-B` as exponents.  They are the coordinates of the official projection of a cluster
ensemble from the `A`-space to the `X`-space, with the transpose of `-B` as its matrix.

## Main result

* `Published2.Links.FockGoncharov.coordinateValues_eq_projection`
-/

namespace Published2.Links.FockGoncharov

open GarsideBaxter.DonaldsonThomas

/-- **Coordinates of a seed.**  For every extended exchange matrix `B` and all real values of the
cluster variables and coefficients, the coordinates of the proofs are those of the official
projection with the matrix that has the entry `-B a i` in the row `i` and the column `a`. -/
theorem coordinateValues_eq_projection {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix (I ⊕ I) (principalIndices I) ℤ) (x : I ⊕ I → ℝ) :
    coordinateValues B x = ClusterEnsemble.projection (-B.submatrix id inlIndex).transpose x :=
  rfl

end Published2.Links.FockGoncharov
