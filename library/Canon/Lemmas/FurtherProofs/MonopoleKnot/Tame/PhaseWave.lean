/-
Gauge invariant functions of pairs made from a phase atlas.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ParameterCurve
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseAtlas

/-!
# Waves

A gauge transformation changes the integrals of a phase atlas by a common phase of the spinors.  So
the mean over this phase of the cosine of such an integral is gauge invariant.

## Main definition

* `FurtherProofs.MonopoleKnot.PhaseAtlas.wave`: the means, for the test functions of a curve.
-/

open scoped Manifold ContDiff Real
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The mean of the cosines of the sum of all integrals, shifted by `p.2`, over the phases of the
spinors, for the test functions `V.curve p.1`. -/
def PhaseAtlas.wave (P : PhaseAtlas e) (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (V : DenseCurve Y P.Test) (p : ℝ × ℝ)
    (x : MonopoleFloer.Field Y) : ℝ :=
  ∫ α in Icc (-π) π,
    Real.cos (P.total he u (V.curve p.1) (Complex.exp (α * Complex.I)) x + p.2)

end FurtherProofs.MonopoleKnot
