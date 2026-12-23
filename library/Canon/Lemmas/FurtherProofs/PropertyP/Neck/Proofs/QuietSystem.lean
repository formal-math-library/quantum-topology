/-
The quiet system of the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Proofs.CriticalSystem
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.CylinderQuiet

/-!
# The quiet system of the neck of genus two

The critical connections of the perturbation on the neck of genus two are flat and regular, so
solutions on a part of the cylinder over the neck which have little energy are close to one of them.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.exists_isQuietSystem`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N] {e : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N} {κ : Fin 2 → ℝ → ℝ → ℝ}

/-- **The quiet system** of the neck of genus two. -/
theorem IsFramedNeck.exists_isQuietSystem (hN : IsFramedNeck (𝓡 3) e pairTwist d d' up low)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hκ : IsLoopProfile κ)
    (hκ' : IsSmallProfile κ) :
    ∃ m ≤ 8, ∃ x : Fin m → Fin 3 → N → ℍ[ℝ], (hN.term he hκ).IsQuietSystem x := by
  obtain ⟨o, e, rfl⟩ := exists_orientedFrame he
  have := hN.preconnectedSpace
  have : ConnectedSpace N := { toNonempty := ⟨up 0⟩ }
  obtain ⟨P, π, hP, m, hm, x, hx, h⟩ := hN.exists_isRegularSystem (hκ := hκ) hκ'
  refine ⟨m, hm, x, SliceTerm.isQuietSystem hP hN.isTwist hx (fun k => ?_)
    (fun k => hN.isRegular (fun _ _ => mul_comm _ _) hκ' (hx k)) fun A hA => ?_⟩
  · funext i y
    have h1 := (hx k).2 i y
    rwa [hN.curvature_eq_zero hκ' (hx k), zero_add] at h1
  · exact h.exists_gaugeTransform_eq A hA.1 ((SliceTerm.vectorField_eq_zero_iff hP hA.1).2 hA)

end FurtherProofs.PropertyP
