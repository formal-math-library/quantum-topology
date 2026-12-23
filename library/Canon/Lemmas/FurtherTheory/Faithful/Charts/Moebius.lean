/-
Transformations of the half-plane near a point.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Action

/-!
# Transformations of the half-plane near a point

The transformation of a real matrix is analytic on the half-plane, with derivative different from
zero, and carries punctured neighbourhoods to punctured neighbourhoods.

## Main results

* `FurtherTheory.Faithful.analyticAt_moebius`
* `FurtherTheory.Faithful.tendsto_moebius_nhdsNE`
-/

open Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped MatrixGroups

namespace FurtherTheory.Faithful

/-- Transformations of the half-plane are analytic with derivative different from zero. -/
theorem analyticAt_moebius (a : SL(2, ℝ)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    AnalyticAt ℂ (moebius a) z ∧ deriv (moebius a) z ≠ 0 := by
  refine ⟨(differentiableOn_halfPlane_moebius a).analyticOnNhd isOpen_upperHalfPlaneSet z hz, ?_⟩
  rw [(hasDerivAt_moebius a hz).deriv]
  exact inv_ne_zero (pow_ne_zero 2 (denom_moebius_ne_zero a hz))

/-- Transformations carry punctured neighbourhoods to punctured neighbourhoods. -/
theorem tendsto_moebius_nhdsNE (a : SL(2, ℝ)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    Tendsto (moebius a) (𝓝[≠] z) (𝓝[≠] (moebius a z)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(analyticAt_moebius a hz).1.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)]
    with w hw hwU he
  exact hw (injOn_moebius a hwU hz he)

end FurtherTheory.Faithful
