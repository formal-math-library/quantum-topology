/-
Families of discs in four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Families of discs

A connection with little curvature on a family of parallel discs has a holonomy close to 1 around
the boundary of one of them.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.IsDiscFamily T k q`: families of discs.
* `FurtherProofs.InstantonKnot.rim q w`: the boundaries of the discs.
-/

open scoped Manifold ContDiff Real
open Set Metric Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The discs `{z | ‖z‖ ≤ 1} × {w}`, `‖w‖ ≤ 1`, are mapped to the domain of the gauge `k`, so that
the map of all of them is an immersion. -/
structure MetricFrame.IsDiscFamily (T : MetricFrame I M 4) (k : T.Index) (q : ℂ × ℂ → M) :
    Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℂ × ℂ) I ∞ q
  mapsTo : MapsTo q (closedBall 0 1) (T.source k)
  injective {p : ℂ × ℂ} : p ∈ closedBall 0 1 → Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) I q p)

/-- The boundary of a disc of a family. -/
def rim (q : ℂ × ℂ → M) (w : ℂ) (t : ℝ) : M := q (circleMap 0 1 (2 * π * t), w)

end FurtherProofs.InstantonKnot
