/-
Solutions near a solution over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.SliceEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LineSolution
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NearSolution
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Basic

/-!
# Solutions near a solution

Trajectories of the perturbed Chern-Simons function solve the perturbed equation of
anti-self-duality on the cylinder.  The solutions near a solution `A` which are in the slice through
`A` are the sums of `A` and the forms which satisfy the equation near `A`.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.IsTrajectory.isSolutionOn`: trajectories are solutions.
* `FurtherProofs.InstantonKnot.SliceTerm.IsSolutionOn.isNearSolution_iff`: solutions near a
  solution.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F}

/-- **Trajectories are solutions** on the cylinder. -/
theorem IsTrajectory.isSolutionOn {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : S.IsTrajectory X Y A) :
    S.IsSolutionOn univ (pathForm A) :=
  ⟨hA.isFlowLine.isConnectionPath.isConnection_pathForm, fun _ ht y i =>
    hA.isFlowLine.selfDualCurvature_add_eq_zero ht y i⟩

variable {A a : ℝ × N → FormSpace}

/-- **Solutions near a solution** are the sums with forms that satisfy the equation near it. -/
theorem IsSolutionOn.isNearSolution_iff (hA : S.IsSolutionOn univ A) :
    S.IsNearSolution A a ↔ F.cylinder.IsConnection a ∧
      (∀ p, F.cylinder.deformation A a p 0 = 0) ∧ S.IsSolutionOn univ (A + a) := by
  have h0 (p : ℝ × N) : formBracket (a p) (a p) 0 = 0 := by
    simp [PropertyP.formBracket_apply_zero, Ring.lie_def]
  have h1 (ha : F.cylinder.IsConnection a) (p : ℝ × N) (i : Fin 3) :
      F.cylinder.selfDualCurvature (A + a) i p + S.toFun (timeSlice (A + a) p.1) p.2 i =
        (F.cylinder.deformation A a p + (1 / 2 : ℝ) • formBracket (a p) (a p) +
          headForm 3 ℍ[ℝ] (S.toFun (timeSlice (A + a) p.1) p.2 -
            S.toFun (timeSlice A p.1) p.2)) i.succ := by
    have h2 := F.cylinder.selfDualCurvature_add (hA.isConnection.1.isDiffAt p) (ha.1.isDiffAt p) i
    have h3 := hA.selfDualCurvature_add p.1 (mem_univ _) p.2 i
    refine (congrArg (· + _) (h2.trans (congrArg (· + _ + _)
      (eq_neg_of_add_eq_zero_left h3)))).trans ?_
    show _ = F.cylinder.deformation A a p i.succ + (1 / 2 : ℝ) • formBracket (a p) (a p) i.succ +
      (S.toFun (timeSlice (A + a) p.1) p.2 i - S.toFun (timeSlice A p.1) p.2 i)
    abel
  refine ⟨fun h => ⟨h.isConnection, fun p => ?_, hA.isConnection.add h.isConnection,
    fun t _ y i => ?_⟩, fun ⟨ha, h, hB⟩ => ⟨ha, fun p => PiLp.ext (Fin.cases ?_ fun i => ?_)⟩⟩
  · have h2 : F.cylinder.deformation A a p 0 + (1 / 2 : ℝ) • formBracket (a p) (a p) 0 + 0 = 0 :=
      congrArg (fun b : FormSpace => b 0) (h.equation p)
    rwa [h0, smul_zero, add_zero, add_zero] at h2
  · rw [h1 h.isConnection (t, y) i, h.equation]
    rfl
  · show F.cylinder.deformation A a p 0 + (1 / 2 : ℝ) • formBracket (a p) (a p) 0 + 0 = 0
    rw [h, h0, smul_zero, add_zero, add_zero]
  · rw [← h1 ha]
    exact hB.selfDualCurvature_add p.1 (mem_univ _) p.2 i

end FurtherProofs.InstantonKnot.SliceTerm
