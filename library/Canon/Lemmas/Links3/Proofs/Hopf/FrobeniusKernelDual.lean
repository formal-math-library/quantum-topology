import Canon.Hopf.DualHopfAlgCat
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.Distribution

/-!
# The distribution algebras of the Frobenius kernels are dual Hopf algebras

The distribution algebra of a Frobenius kernel of the general linear group
(`GarsideBaxter.FiniteGeneration.GeneralLinear.Distribution`) is the dual of the coordinate algebra.
As a Hopf algebra it is the official `Hopf.dualHopfAlgebra` of the coordinate algebra.

## Main results

* `Published3.Links.of_distribution_eq_dualHopfAlgebra`
-/

universe u

open GarsideBaxter.FiniteGeneration.GeneralLinear

namespace Published3.Links

/-- **The distribution algebra** of the `r`-th Frobenius kernel of the general linear group is the
dual Hopf algebra of its coordinate algebra. -/
theorem of_distribution_eq_dualHopfAlgebra (k : Type u) [Field k] (ι : Type) [Fintype ι]
    [DecidableEq ι] (p r : ℕ) [Fact p.Prime] [CharP k p] :
    HopfAlgCat.of k (Distribution k ι p r) = Hopf.dualHopfAlgebra k (Coordinate k ι p r) :=
  rfl

end Published3.Links
