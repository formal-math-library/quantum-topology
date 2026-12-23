import Canon.Lemmas.Cluster.SemifieldSeed.RankTwoCoeff
import Canon.Published.Cluster.YSeed

/-!
# Mutation of coefficients and exchange matrices

A labelled Y-seed `Published.Cluster.YSeed` is a tuple of coefficients in a semifield together with
a skew-symmetrizable matrix. `Cluster.coeffStep` mutates a tuple of coefficients together with any
integer matrix. On the pairs that are labelled Y-seeds it is the mutation
`Published.Cluster.YSeed.mutate`.

## Main definitions

* `Published.Links.CoefficientStep.toPair`: the coefficients and the matrix of a labelled Y-seed.

## Main results

* `Published.Links.CoefficientStep.coeffStep_toPair`: the two mutations agree.
* `Published.Links.CoefficientStep.existsUnique_toPair_iff`: the pairs that are labelled Y-seeds.
-/

namespace Published.Links.CoefficientStep

open ClusterAlgebra

variable {P ι : Type*} [CoefficientSemifield P]

/-- The coefficients and the exchange matrix of a labelled Y-seed. -/
def toPair (Y : Cluster.YSeed P ι) : (ι → P) × Matrix ι ι ℤ := (Y.y, Y.B)

/-- The pairs with a skew-symmetrizable matrix are labelled Y-seeds, each of them one. -/
theorem existsUnique_toPair_iff (p : (ι → P) × Matrix ι ι ℤ) :
    (∃! Y : Cluster.YSeed P ι, toPair Y = p) ↔ p.2.IsSkewSymmetrizable := by
  constructor
  · rintro ⟨Y, rfl, -⟩
    exact Y.skewSymmetrizable
  · exact fun h => ⟨⟨p.1, p.2, h⟩, rfl, fun Y hY =>
      Cluster.YSeed.ext (congrArg Prod.fst hY) (congrArg Prod.snd hY)⟩

/-- **One mutation of coefficients.** The mutation `Cluster.coeffStep` of the coefficients and the
exchange matrix of a labelled Y-seed gives those of the mutation `Published.Cluster.YSeed.mutate`,
in every direction. -/
theorem coeffStep_toPair [DecidableEq ι] (Y : Cluster.YSeed P ι) (k : ι) :
    _root_.Cluster.coeffStep (toPair Y) k = toPair (Y.mutate k) :=
  rfl

end Published.Links.CoefficientStep
