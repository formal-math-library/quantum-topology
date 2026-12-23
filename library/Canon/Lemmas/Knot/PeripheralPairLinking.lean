/-
Peripheral pairs of knots by linking numbers.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Manifold3.SlamDunk.Basic

/-!
# Peripheral pairs by linking numbers

A tube around a knot `K` in the 3-sphere has a meridian and a parallel.  They give a peripheral pair
of `K` if the meridian has linking number one with `K` and the parallel has linking number zero.

## Main results

* `Knot.isPeripheralPair_iff_linkingNumber`: these are all peripheral pairs.
-/

open Metric
open scoped Manifold

namespace Knot

/-- **Peripheral pairs by linking numbers.**  Two elements of the group of a knot are a meridian and
its longitude exactly if one path carries to them the meridian and the parallel of a tube which have
the linking numbers one and zero with the knot. -/
theorem isPeripheralPair_iff_linkingNumber
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {x : K.complement}
    (μ ℓ : FundamentalGroup K.complement x) :
    IsPeripheralPair K μ ℓ ↔ ∃ T : Tube K, (T.corePair 0).sphereLinkingNumber 0 1 = 0 ∧
      (T.meridianPair 0).sphereLinkingNumber 0 1 = 1 ∧ ∃ γ : Path (T.basePoint 0) x,
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.meridianClass 0) = μ ∧
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.parallelClass 0) = ℓ := by
  simp only [IsPeripheralPair, Tube.isZeroFramed_iff_sphereLinkingNumber_corePair,
    Tube.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair, Fin.forall_fin_one]

end Knot
