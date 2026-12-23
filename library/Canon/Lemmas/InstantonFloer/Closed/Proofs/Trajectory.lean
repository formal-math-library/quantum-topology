/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ConstantData
import Canon.Lemmas.InstantonFloer.Closed.Proofs.Continuation

/-!
# Trajectories as solutions of finite energy

A trajectory of the perturbed Chern–Simons functional approaches its ends exponentially by
definition.  Where all critical points are non-degenerate, this is no condition on a solution of the
flow equation whose energy is finite.

## Main results

* `InstantonFloer.Closed.exists_isFlowLine_iff`: the trajectories are the solutions of finite
  energy.
-/

open scoped Manifold ContDiff Quaternion
open FarTopology.InstantonClosed MeasureTheory Set

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- **The trajectories are the solutions of finite energy**: where all critical points are
non-degenerate, a path of connections is a trajectory between two of them exactly if it is smooth,
solves the flow equation `∂A/∂t = *F_A + grad π A` and the integral of `|∂A/∂t|²` over `M × ℝ` is
finite. -/
theorem exists_isFlowLine_iff (hP : ∀ α ∈ criticalSet P π, IsNondegenerate P π α)
    {A : ℝ → Form M} :
    (∃ α ∈ criticalSet P π, ∃ β ∈ criticalSet P π, IsFlowLine P π α β A) ↔
      (∀ t, IsConnection (A t)) ∧
        (∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2) ∧
          (∀ t a x, deriv (fun s => A s a x) t = vectorField P π (A t) a x) ∧
            Integrable fun t => ∫ x, ∑ a, ‖deriv (fun s => A s a x) t‖ ^ 2
              ∂Manifold.frameVolume e.toFun := by
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  have h := Homotopy.exists_isFlowLine_iff H hP hP (A := A)
  simp only [isFlowLine_constantData_iff hf hc, frameVelocity_constantData hf, matForm_zero,
    gradient_constantData hf hc, hf, zero_add] at h
  rw [h]
  refine and_congr_right fun hA' => and_congr_right fun hA => and_congr_right fun hflow => ?_
  refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun h => ⟨h.integrableOn, h.integrableOn⟩⟩
  have hE : (fun t => ∫ x, ∑ a, ‖deriv (fun s => A s a x) t‖ ^ 2 ∂Manifold.frameVolume e.toFun) =
      fun t => l2Inner e (formVelocity A t) (formVelocity A t) :=
    funext fun t => integral_velocityDensity_eq_l2Inner _
  rw [hE] at h₁ h₂ ⊢
  have h := (h₁.union ((continuous_energy e hA).integrableOn_Icc (a := 0) (b := 1))).union h₂
  rwa [Iic_union_Icc_eq_Iic zero_le_one, Iic_union_Ici_of_le le_rfl, integrableOn_univ] at h

end InstantonFloer.Closed
