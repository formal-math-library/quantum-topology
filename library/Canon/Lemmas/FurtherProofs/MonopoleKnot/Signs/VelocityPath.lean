/-
The velocity of a trajectory over a flow line of pairs.
-/
import Canon.Lemmas.MonopoleFloer.Signs.Velocity
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MixedTerm

/-!
# The velocity of a trajectory over a flow line

Borders orient a trajectory of index one by its velocity.  The velocity lies over that of the pairs
below the trajectory, and it decays.

## Main results

* `FurtherProofs.MonopoleKnot.spread_velocity`: the two velocities.
* `FurtherProofs.MonopoleKnot.IsFlowLine.velocity_mem`: the velocity decays.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- **The velocity lies over that of the pairs** below the trajectory. -/
theorem spread_velocity (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {γ : ℝ → BlownUp Y} (hγ : IsSmoothTangentPath (coordinates γ))
    (hc : ∀ t, IsConfiguration e (γ t)) (t : ℝ) :
    spread e (γ t) (velocity γ t) = (0, timeDeriv 1 (fun t => (γ t).blowDown) t) := by
  rw [timeDeriv_blowDown hγ]
  exact congrArg (fun v => (0, pushTangent (γ t) v))
    (toTangent_of_isTangent he (hc t) (isTangent_tangentTimeDeriv he hγ hc t))

/-- **The velocity of a trajectory decays.** -/
theorem IsFlowLine.velocity_mem {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}
    (hx : IsMonopole he u q x ∧ IsNondegenerate he u q (blowUp e x))
    (hy : IsMonopole he u q y ∧ IsNondegenerate he u q (blowUp e y))
    (hz : IsFlowLine he u q x y z) : velocity (fun t => blowUp e (z t)) ∈ weightedPaths Y := by
  have hs := isSmoothField_slice hz.smooth
  exact velocity_mem_weightedPaths hu hu0 hq (isTrajectory_blowUp hu hu0 hq hz hx.1 hy.1
    ⟨hx.1.isCriticalPoint, rfl⟩ ⟨hy.1.isCriticalPoint, rfl⟩) hx.2 hy.2
    (tendsToPoint_blowUp he hs hx.1.smooth hx.1.spinor_ne_zero hz.tendsto_atBot)
    (tendsToPoint_blowUp he hs hy.1.smooth hy.1.spinor_ne_zero hz.tendsto_atTop)

end FurtherProofs.MonopoleKnot
