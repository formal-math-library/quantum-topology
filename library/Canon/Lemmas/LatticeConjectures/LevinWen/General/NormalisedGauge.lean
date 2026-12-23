/-
The bond gauge of a fusion theory has the properties that the disc argument uses.
-/
import Canon.Lemmas.LatticeConjectures.LevinWen.General.BondCuts
import Canon.Lemmas.LatticeConjectures.LevinWen.General.BondGauge
import Canon.Lemmas.LatticeConjectures.LevinWen.General.CoreMul

/-!
# The bond gauge is a normalised bond gauge

## Main results

* `LatticeConjectures.LevinWenNet.isBondGauge_bondGauge`: the bond gauge of the F-symbols turns
  two strings at a vertex into single ones and is unitary.
* `LatticeConjectures.LevinWenNet.isNormalisedGauge_bondGauge`: it has the values at vacuum
  strings and at cut edges as well.
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The bond gauge of the F-symbols is a bond gauge. -/
theorem isBondGauge_bondGauge : IsBondGauge T (bondGauge T) where
  core_mul := vertexCore_mul_vertexCore
  orthonormal iL iR iL' iR' m m' hm _ := bondGauge_orthonormal T iL iR iL' iR' m m' hm

/-- The bond gauge of the F-symbols is normalised at vacuum strings and at cut edges. -/
theorem isNormalisedGauge_bondGauge : IsNormalisedGauge T (bondGauge T) where
  toIsBondGauge := isBondGauge_bondGauge T
  mul_unit := bondGauge_mul_unit T
  unit_mul := bondGauge_unit_mul T
  left_cut := bondGauge_left_cut
  right_cut := bondGauge_right_cut

end LatticeConjectures.LevinWenNet
