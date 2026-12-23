/-
Connections on a four-manifold, replaced by a given solution far out on an end, over an orbifold.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HeldGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol

/-!
# Cutting at a quiet place of an end over orbifolds
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold AffineMap
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]

variable [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The connections between two connections. -/
theorem QuaternionBundle.IsConnection.lineMap {A B : M → FormSpace} {φ : M → ℝ}
    (hA : F.IsConnection A) (hB : F.IsConnection B) (hφ : IsSmoothFunction I φ) :
    F.IsConnection fun y => AffineMap.lineMap (A y) (B y) (φ y) := by
  convert hA.add ((hB.sub hA).smul hφ) using 2 with y
  rw [lineMap_apply_module', add_comm]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

variable [T2Space M]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {e : T.End J}
  {F' : QuaternionBundle e.frame} {s : M → ℝ} {c d : ℝ}

end FurtherProofs.Orbifold
