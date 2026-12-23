import Canon.Lemmas.Links3.WittenVolume.ExpSeries
import Canon.Lemmas.WittenVolume.TupleChart
import Canon.Published3.CompactGroup.ExponentialDensity

/-!
# Haar measure in exponential coordinates

For the Lie algebra of a compact group in a normed algebra, the density of the Haar measure used in
the proofs of the volume formulas is the absolute value of the determinant of the derivative of the
exponential. It is the density `Published3.haarExpDensity` of the abstract Lie algebra.

## Main statement

* `Published3.Links.CompactGroup.coordDensity_eq`: the two densities agree.
-/

namespace Published3.Links.CompactGroup

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The density read from the derivative of the exponential in a normed algebra is the one read
from the bracket of the Lie algebra. -/
theorem coordDensity_eq {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    {𝔤 : LieSubalgebra ℝ 𝔸} {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ 𝔤)
    (x : ι → ℝ) :
    WittenVolume.coordDensity (𝔤 := 𝔤.toSubmodule) b x = haarExpDensity b x := by
  rw [haarExpDensity, ExpSeries.abs_det_tsum_eq_expDensity b, WittenVolume.coordDensity]
  congr 1
  exact b.equivFun_symm_apply x

end Published3.Links.CompactGroup
