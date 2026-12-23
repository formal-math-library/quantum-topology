import Canon.Lemmas.Cluster.SemifieldSeed.RankTwo
import Canon.Published.Cluster.HatY

/-!
# The hatted variables of a seed

The library has two names for the element `ŷ_j = y_j ∏ x_i ^ b_ij` of a seed with coefficients in a
semifield, `Cluster.SemifieldSeed.hatY` and `Published.Cluster.hatY`. They are equal.
-/

namespace Published.Links.HatY

open ClusterAlgebra _root_.Cluster

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι]

/-- **The hatted variables agree**: `Cluster.SemifieldSeed.hatY` is `Published.Cluster.hatY`, for
every seed and every label. -/
theorem hatY_eq (S : SemifieldSeed P F ι) (j : ι) : S.hatY j = Cluster.hatY S j :=
  rfl

end Published.Links.HatY
