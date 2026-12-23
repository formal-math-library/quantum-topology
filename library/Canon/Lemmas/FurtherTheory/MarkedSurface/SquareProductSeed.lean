/-
The seed of two variables with zero exchange matrix, over the trivial semifield.
-/
import Canon.Lemmas.Cluster.SemifieldSeed.PentagonExample

/-!
# The seed of type `A₁ × A₁`

The seed `(x₀, x₁)` with zero matrix and coefficients one, that of the once-punctured digon cut
into a self-folded triangle and another triangle.

## Main results

* `FurtherTheory.MarkedSurface.productSeed`: the seed.
* `FurtherTheory.MarkedSurface.productSeed_mutate`: a mutation replaces a variable by two over it.
-/

noncomputable section

namespace FurtherTheory.MarkedSurface

open ClusterAlgebra Cluster Cluster.SemifieldSeed

attribute [local instance] RankOneExample.isDomain

/-- The seed with the variables of the pentagon seed and zero exchange matrix. -/
def productSeed : SemifieldSeed PentagonSeedExample.P PentagonSeedExample.F (Fin 2) where
  x := PentagonSeedExample.seed.x
  y := 1
  B := 0
  algebraicIndependent := PentagonSeedExample.seed.algebraicIndependent
  generates := PentagonSeedExample.seed.generates
  skewSymmetrizable := ⟨1, fun _ => one_pos, fun _ _ => by simp⟩

/-- A mutation of the seed with zero matrix replaces the variable by two over it. -/
theorem productSeed_mutate (k : Fin 2) :
    (productSeed.mutate k).x k = 2 / productSeed.x k := by
  simp [mutate, exchangeVariable, productSeed, PentagonSeedExample.coeff_eq_one,
    one_add_one_eq_two]

end FurtherTheory.MarkedSurface

end
