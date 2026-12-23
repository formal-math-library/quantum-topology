/-
The perturbation zero of the Seiberg-Witten equations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CosineTame

/-!
# The perturbation zero is tame

## Main result

* `FurtherProofs.MonopoleKnot.FramedSlice.isTame_zero`
* `FurtherProofs.MonopoleKnot.isTame_zero_of_frame`: the same for a frame of a manifold.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

namespace FurtherProofs.MonopoleKnot.FramedSlice

open SeibergWitten

variable {Y : FramedSlice}

/-- The perturbation zero is tame, as the gradient of an integral over the empty set. -/
theorem isTame_zero {v : (y : Y.Slice) → TangentSpace (𝓡 3) y}
    (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y.Slice)) (h0 : ∀ y, v y ≠ 0) :
    letI : MeasurableSpace Y.Slice := borel Y.Slice
    haveI : BorelSpace Y.Slice := ⟨rfl⟩
    IsTame Y.isLocalFrameOn v 0 := by
  borelize Y.Slice
  have h1 := (IsPhaseFunction.const (e := Y.frame) (L := ℝ) (r := 0) contDiff_const).isTame
    (m := volume) Y.isLocalFrameOn ⟨hv, h0⟩ isCompact_empty fun _ _ _ _ => rfl
  rwa [show cosineGradient volume ∅ _ _ = 0 from funext fun x =>
    Prod.ext (funext fun y => setIntegral_empty) (funext fun y => setIntegral_empty)] at h1

end FurtherProofs.MonopoleKnot.FramedSlice

/-- The perturbation zero is tame, for every global frame. -/
theorem FurtherProofs.MonopoleKnot.isTame_zero_of_frame {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) : IsTame he u 0 := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  exact FramedSlice.isTame_zero (Y := ⟨Y, e, he⟩) hu hu0
