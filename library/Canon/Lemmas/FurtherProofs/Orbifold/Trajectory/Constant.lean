/-
Constant trajectories of perturbed Chern-Simons functions over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Operator

/-!
# Constant trajectories

A critical connection over a closed three-orbifold is a trajectory which does not depend on the
time.  If it is non-degenerate, then the linearised equation along it is an isomorphism.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsCritical.isTrajectory`: constant trajectories.
* `FurtherProofs.Orbifold.SliceDatum.index_operator_constant`: the linearised equation.
-/

open scoped Manifold Quaternion
open FurtherProofs.InstantonKnot (pathForm pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

/-- **A critical connection** is a constant trajectory. -/
theorem SliceTerm.IsCritical.isTrajectory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : Type*} [TopologicalSpace N]
    [OrbifoldSpace J N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame J N 3}
    {F : QuaternionBundle T} {S : SliceTerm F} {Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : S.IsCritical Y) : S.IsTrajectory Y Y fun _ => Y where
  isFlowLine := ⟨h.1.path, fun t _ x => by
    rw [(S.isCritical_iff.1 h).2, neg_zero]
    exact hasDerivAt_const t _⟩
  exists_velocity_le := ⟨1, one_pos, 0, fun t x => by simp [pathVelocity]⟩
  tendsto_atBot _ := tendsto_const_nhds
  tendsto_atTop _ := tendsto_const_nhds

/-- **The index** of the linearised equation along a constant trajectory. -/
theorem SliceDatum.index_operator_constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J}
    {Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hN : N.term.IsRegular)
    (hY : N.term.IsCritical Y) : (N.operator (pathForm fun _ => Y)).toLinearMap.index = 0 := by
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  have hf := isField_constant hY.1
  obtain ⟨e, he⟩ := isInvertible_sliceDeriv hY.1 (hN Y hY) hf.1 hf.2 (fun _ => rfl) hC
  rw [operator_eq hf hC, ← he]
  exact e.toLinearEquiv.index_eq_zero

end FurtherProofs.Orbifold
