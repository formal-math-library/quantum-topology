/-
The trajectory between two classes of the perturbed flat torus has a sign.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.TrajectorySign
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.Trajectory
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectoryOrbits

/-!
# A point of a moduli space with a sign

The trajectory of index one between the two constant critical points of the perturbed flat torus is
regular and its ends are non-degenerate.  So it has a sign for framings of the two, and so has its
orbit: the signed count of trajectories has a term to count.

## Main results

* `GaugeAnalysis.TorusTrajectory.exists_isOrbitSign`: orientation data, two classes, an orbit, a sign.
* `GaugeAnalysis.TorusTrajectory.exists_isOrbitSign_nondegenerate`: with non-degenerate ends.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter
open Manifold (FlatTorus)
open InstantonFloer.Closed FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open FurtherNotions.InstantonFloer (mem_trajectoryOrbits_iff)

noncomputable section

namespace GaugeAnalysis.TorusTrajectory

/-- Conjugation by the gauge transformation `1` does nothing. -/
theorem gaugeConj_one_eq_id : gaugeConj (1 : FlatTorus 3 → ℍ[ℝ]) = id := by
  funext u t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;> simp [gaugeConj]

/-- **An orbit between non-degenerate points with a sign.**  On the perturbed flat torus a moving
trajectory of index one runs between two classes of non-degenerate points, its orbit is a point of
their moduli space and the sign of this point is `1` or `-1`. -/
theorem exists_isOrbitSign_nondegenerate :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (a b : IrreducibleCriticalClass P.toPerturbationFamily π) (A : ℝ → Form (FlatTorus 3))
      (σ : ℤ), a ≠ b ∧ IsNondegenerate P.toPerturbationFamily π (d.rep a) ∧
        IsNondegenerate P.toPerturbationFamily π (d.rep b) ∧ velocity A ≠ 0 ∧
        velocity A ∈ orientationSections torusModel ∧
        linearizedOperator P.toPerturbationFamily π A (velocity A) = 0 ∧ IsUnit σ ∧
        translationOrbit A ∈ trajectoryOrbits d a b ∧
        IsTrajectorySign P.toPerturbationFamily π (d.framing a) (d.framing b) A σ ∧
        IsOrbitSign d a b (translationOrbit A) σ := by
  obtain ⟨P, π, h⟩ := exists_isAxisPerturbation
  set B0 := diagPoint h (t := 1 / 16) (.inl rfl)
  set B1 := diagPoint h (t := 1 / 8) (.inr rfl)
  have hab := mk_diagPoint_ne h
  obtain ⟨d, hda, hdb⟩ := exists_orientationData_pair B0 B1 hab
  set a := IrreducibleCriticalClass.mk B0
  set b := IrreducibleCriticalClass.mk B1
  have hflow : IsFlowLine P.toPerturbationFamily π (d.rep a) (d.rep b) diagPath := by
    rw [hda, hdb]
    exact isFlowLine_diagPath h
  have hnda : IsNondegenerate P.toPerturbationFamily π (d.rep a) :=
    hda.symm ▸ isNondegenerate_diagForm h (.inl rfl)
  have hndb : IsNondegenerate P.toPerturbationFamily π (d.rep b) :=
    hdb.symm ▸ isNondegenerate_diagForm h (.inr rfl)
  obtain ⟨σ, hσ⟩ := exists_forall_isTrajectorySign (isEndFraming_framing d a)
    (isEndFraming_framing d b) hnda hndb hflow (isRegular_diagPath h) (hasIndexOne_diagPath h)
  have h0 : IsTrajectorySign P.toPerturbationFamily π (d.framing a) (d.framing b) diagPath σ := by
    simpa using hσ 0
  have hp : (diagPath, (1 : FlatTorus 3 → ℍ[ℝ])) ∈ indexOneTrajectories d a b := by
    refine ⟨one_mem_gaugeGroup, ?_, hasIndexOne_diagPath h⟩
    show IsFlowLine _ π _ (gaugeTransform torusModel 1 (d.rep b)) diagPath
    rwa [show gaugeTransform torusModel (1 : FlatTorus 3 → ℍ[ℝ]) (d.rep b) = d.rep b from
      funext fun c => funext fun x => by
        simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const, Pi.one_def]]
  have hv : velocity diagPath ∈ orientationSubmodule torusModel := by
    refine sectionsSubmodule_le_orientationSubmodule ?_
    rw [← SetLike.mem_coe, coe_sectionsSubmodule]
    exact velocity_mem_sections hflow
  rw [← SetLike.mem_coe, coe_orientationSubmodule] at hv
  refine ⟨P, π, d, a, b, diagPath, σ, hab, hnda, hndb, velocity_diagPath_ne_zero, hv,
    linearizedOperator_velocity hflow, h0.1,
    mem_trajectoryOrbits_iff.2 ⟨(diagPath, 1), hp, rfl⟩, h0,
    isOrbitSign_of_forall_translate hp fun τ => ?_⟩
  rw [inv_one, gaugeConj_one_eq_id]
  exact hσ τ

/-- **An orbit with a sign.**  On the perturbed flat torus a moving trajectory of index one runs
between two classes, its orbit is a point of their moduli space and the sign of this point is `1`
or `-1`. -/
theorem exists_isOrbitSign :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (a b : IrreducibleCriticalClass P.toPerturbationFamily π) (A : ℝ → Form (FlatTorus 3))
      (σ : ℤ), a ≠ b ∧ velocity A ≠ 0 ∧ velocity A ∈ orientationSections torusModel ∧
        linearizedOperator P.toPerturbationFamily π A (velocity A) = 0 ∧ IsUnit σ ∧
        translationOrbit A ∈ trajectoryOrbits d a b ∧
        IsTrajectorySign P.toPerturbationFamily π (d.framing a) (d.framing b) A σ ∧
        IsOrbitSign d a b (translationOrbit A) σ := by
  obtain ⟨P, π, d, a, b, A, σ, hab, -, -, h⟩ := exists_isOrbitSign_nondegenerate
  exact ⟨P, π, d, a, b, A, σ, hab, h⟩

end GaugeAnalysis.TorusTrajectory

end
