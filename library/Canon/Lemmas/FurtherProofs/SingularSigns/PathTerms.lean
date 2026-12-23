/-
Trajectories of singular connections over the orbifold of a link with an arc, and the terms of the
Hessians along them.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TrajectoryTerms
import Canon.Lemmas.FurtherProofs.SingularForms.FlowLines

/-!
# The terms along a trajectory of singular connections

A trajectory of singular connections is one over the orbifold.  So the parts of order zero of the
extended Hessians along it are continuous, with limits at the ends.

## Main results

* `FurtherProofs.Orbifold.IsSphere.isTrajectory_toForm`: **trajectories.**
* `FurtherProofs.Orbifold.IsSphere.exists_limitTerm_path`: the terms along a trajectory.
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction
open Filter UniformSpace SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

variable {N : Type*} [TopologicalSpace N] [OrbifoldSpace (𝓡 3) N] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N)]
  {T : MetricFrame (𝓡 3) N 3} {F : QuaternionBundle T} {S : SliceTerm F} {V : Set ℍ[ℝ]} {G R : Gram}
  {A₀ α β : Form} {r : N → ℍ[ℝ]} {f : Form → ℝ} {A : ℝ → Form}

omit [T2Space N] [CompactSpace N] in
/-- **Trajectories** of singular connections are trajectories over the orbifold. -/
theorem isTrajectory_toForm (h : IsSphere V G A₀ R F r) (hf : IsTermOf V R r G A₀ f S)
    (hα : α ∈ configurationSpace V G A₀) (hβ : β ∈ configurationSpace V G A₀)
    (hA : IsFlowLine V G A₀ f α β A) :
    S.IsTrajectory (toForm V R r F (α - A₀)) (toForm V R r F (β - A₀))
      fun t => toForm V R r F (A t - A₀) := by
  obtain ⟨h1, h2, h3⟩ := h.isFlowLine_toForm hf hα hβ hA
  exact ⟨h1, h2, fun x => (h3 x).1, fun x => (h3 x).2⟩

/-- **The terms along a trajectory** are continuous, with limits at the ends. -/
theorem exists_limitTerm_path (h : IsSphere V G A₀ R F r) (hf : IsTermOf V R r G A₀ f S)
    (hα : α ∈ configurationSpace V G A₀) (hβ : β ∈ configurationSpace V G A₀)
    (hA : IsFlowLine V G A₀ f α β A) (hc : F.IsConnectionPath fun t => toForm V R r F (A t - A₀))
    (hα' : F.IsConnection (toForm V R r F (α - A₀)))
    (hβ' : F.IsConnection (toForm V R r F (β - A₀))) :
    ∃ b : ℝ →ᵇ Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs),
      (∀ t, b t = S.limitTerm (hc.isConnection t)) ∧
        Tendsto b atBot (𝓝 (S.limitTerm hα')) ∧ Tendsto b atTop (𝓝 (S.limitTerm hβ')) :=
  (h.isTrajectory_toForm hf hα hβ hA).exists_limitTerm finrank_euclideanSpace_fin
    hc.isConnection hα' hβ'

end FurtherProofs.Orbifold.IsSphere
