/-
The averages of a slice term on all slices of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceMajorant
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume

/-!
# Averages on the slices

## Main definitions

* `FurtherProofs.Orbifold.SliceTerm.cylinderMajorant S`: the averages on the slices.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs

namespace Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [SecondCountableTopology N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- **The averages of a slice term on all slices of the cylinder.** -/
def cylinderMajorant (S : SliceTerm F) : PropertyP.Majorant T.cylinder.volume :=
  { S.majorant.prod (volume : Measure ℝ) fun _ => S.measurable_majorant with
    eLpNorm_le := fun hf hp => by
      rw [T.volume_cylinder]
      exact (S.majorant.prod (volume : Measure ℝ) fun _ => S.measurable_majorant).eLpNorm_le hf hp }

end Orbifold.SliceTerm

end FurtherProofs
