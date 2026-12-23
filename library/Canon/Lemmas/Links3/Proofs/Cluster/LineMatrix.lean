import Canon.Lemmas.Cluster.LineDiagram
import Canon.Published3.Cluster.RankTwoMatrix

/-!
# The exchange matrix of type `A₂`

`Cluster.lineB` is the matrix `(0, -1; 1, 0)` whose columns belong to the exchangeable indices, here
both indices.  It is the exchange matrix `Published3.Cluster.rankTwoMatrix 1 1 m` at the odd
vertices `m` of the exchange tree of the cluster algebra of type `A₂`.

## Main result

* `Published3.Links.lineB_eq_rankTwoMatrix`: the two matrices agree.
-/

namespace Published3.Links

/-- The matrix of the line is the exchange matrix of type `A₂` at every odd vertex of the exchange
tree. -/
theorem lineB_eq_rankTwoMatrix {m : ℤ} (hm : Odd m) :
    Cluster.lineB = (Published3.Cluster.rankTwoMatrix 1 1 m).submatrix id Subtype.val := by
  ext i ⟨j, hj⟩
  simp only [Cluster.lineB, Published3.Cluster.rankTwoMatrix, Int.negOnePow_odd m hm]
  fin_cases i <;> fin_cases j <;> simp

end Published3.Links
