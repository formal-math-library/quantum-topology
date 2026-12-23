/-
The linearised equation along trajectories when all instantons are regular.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Trajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OntoAlong
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Regular

/-!
# Regular trajectories

If all instantons of a perturbation are regular, then the linearised gradient flow is onto along all
trajectories, on the smooth paths which decay exponentially.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.isOntoAlong`.
-/

open scoped Manifold Quaternion
open Module MeasureTheory

namespace FurtherProofs.Orbifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [IsNearlyDouble I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  [ConnectedSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}

/-- **Trajectories which are regular instantons** are regular trajectories. -/
theorem SliceTerm.IsTrajectory.isOntoAlong {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : S.IsTrajectory X Y a) (hE : finrank ℝ E = 3)
    (hS : S.IsRegular) (hr : ∀ A, S.IsInstanton A → S.IsRegularWith ∅ A) :
    S.IsOntoAlong h.isFlowLine.isConnectionPath := by
  obtain ⟨C, hC⟩ := T.exists_isSobolevPiece_cylinder
  have hb := h.exists_norm_le hE
  exact (h.isOntoAlong_iff_surjective hE hS hb (F.cylinder.imaginaryForms.isEmbedded hC)).2
    (h.isInstanton.surjective_sliceDeriv hS hb _ (hr _ h.isInstanton))

end FurtherProofs.Orbifold
