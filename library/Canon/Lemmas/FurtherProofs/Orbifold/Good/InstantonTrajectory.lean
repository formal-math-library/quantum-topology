/-
Instantons are trajectories in a temporal gauge.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.OfSolution

/-!
# Instantons and trajectories

The instantons of a regular perturbation of the Chern-Simons function converge to critical
connections at both ends.  In a temporal gauge they are trajectories between them.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsSolutionOn.sliceEnergy_gaugeTransform`: the energy.
* `FurtherProofs.Orbifold.SliceTerm.IsInstanton.exists_isTrajectory`: the trajectories.
-/

open scoped Manifold ContDiff Quaternion
open Manifold Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (pathForm)

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F} {A : ℝ × N → FormSpace}

omit [CompactSpace N] [ConnectedSpace N] in
/-- **The energy of a solution** in a slice does not depend on the gauge. -/
theorem IsSolutionOn.sliceEnergy_gaugeTransform {s : Set ℝ} {u : ℝ × N → ℍ[ℝ]}
    (hA : S.IsSolutionOn s A) (hu : u ∈ F.cylinder.gaugeGroup) {t : ℝ} (ht : t ∈ s) :
    F.sliceEnergy (F.cylinder.gaugeTransform u A) t = F.sliceEnergy A t := by
  rw [(hA.gaugeTransform hu).sliceEnergy_eq ht, hA.sliceEnergy_eq ht, timeSlice_gaugeTransform hu.1]
  simp only [S.norm_gradient_gaugeTransform (hA.isConnection.isConnectionPath_timeSlice.isConnection
    t) (QuaternionBundle.slice_mem_gaugeGroup hu t)]

/-- **Instantons are trajectories** up to a gauge transformation. -/
theorem IsInstanton.exists_isTrajectory [IsNearlyDouble I N] (hE : finrank ℝ E = 3)
    (hS : S.IsRegular) (hA : S.IsInstanton A) : ∃ X Y a, S.IsTrajectory X Y a ∧
      F.cylinder.IsGaugeEquivalent A (pathForm a) := by
  obtain rfl := BorelSpace.measurable_eq (α := N)
  let : MeasurableSpace N := borel N
  let M : SliceDatum I := ⟨N, T, F, S⟩
  have : ConnectedSpace M.Slice := ‹ConnectedSpace N›
  obtain ⟨s, s', hx⟩ := IsInstanton.exists_mem_withLimits (N := M) hS hA
  obtain ⟨X, rfl⟩ := Quotient.exists_rep s
  obtain ⟨Y, a, -, ha, h⟩ := SliceDatum.exists_isTrajectory (N := M) hE hS hA.toIsSolutionOn X hx
  exact ⟨X.1, Y.1, a, ha, h⟩

end FurtherProofs.Orbifold.SliceTerm
