import Canon.Lemmas.Links2.Proofs.Spin.Hypersurface
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Slices

/-!
# Spin structures on slices of a flow

The proofs restrict a spin structure of a 4-manifold to a slice of a flow by completing the frames
of the slice with the reversed vectors of the flow. This is the official restriction of a spin
structure to a hypersurface.

## Main result

* `Published2.Links.ManifoldSpin.restrictSpin_eq_iff`
-/

open scoped Manifold ContDiff
open Manifold Module OrientedFrameBundle

noncomputable section

namespace Published2.Links.ManifoldSpin

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] [ConnectedSpace X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [ConnectedSpace Y]
  {o' : Canon.ManifoldOrientation (𝓡 4) X} {o : Canon.ManifoldOrientation (𝓡 3) Y}
  {v : X → EuclideanSpace ℝ (Fin 4)} {κ : Y → X}

/-- **Restrictions of spin structures to slices.** The restriction of a spin structure of a
connected 4-manifold to a connected slice of a smooth vector field is the official restriction. -/
theorem restrictSpin_eq_iff (h : Canon.IsFlowSlice o' v o κ)
    (hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X))
    {p₀ : OrientedFrameBundle (Manifold.Orientation.ofOther o)}
    {q₀ : OrientedFrameBundle (Manifold.Orientation.ofOther o')}
    (σ : SpinStructureB _ p₀) (τ : SpinStructureB _ q₀) :
    h.restrictSpin hv (spinEquiv q₀ finrank_euclideanSpace_fin τ) =
        spinEquiv p₀ finrank_euclideanSpace_fin σ ↔
      Published2.SpinHypersurface.IsRestriction σ κ τ := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  let a : OrientedFrameBundle (Manifold.Orientation.ofOther o) ≃ₜ Canon.PositiveFrames o 3 :=
    otherHomeomorph h3
  let b : OrientedFrameBundle (Manifold.Orientation.ofOther o') ≃ₜ Canon.PositiveFrames o' 4 :=
    otherHomeomorph h4
  let F : C(OrientedFrameBundle (Manifold.Orientation.ofOther o),
      OrientedFrameBundle (Manifold.Orientation.ofOther o')) :=
    ContinuousMap.comp (b.symm : C(_, _)) ((h.frames hv).comp (a : C(_, _)))
  have hF : Published2.SpinHypersurface.IsFrameCompletion κ (Fin.last _) F := by
    refine ⟨by simp, fun p => ⟨?_, fun i => ?_⟩⟩
    · have h0 : (((h.frames hv) (a p)).1 0).proj = κ ((a p).1 0).proj :=
        congrArg Bundle.TotalSpace.proj (Canon.sliceTuple_castSucc (v := v) (a p).1 0)
      refine h0.trans (congrArg κ ?_)
      exact congrArg Bundle.TotalSpace.proj (p.totalSpaceMk_vec _).symm
    · rw [Fin.succAbove_last]
      exact Canon.sliceTuple_castSucc (v := v) (a p).1 (Fin.cast h3 i)
  refine Canon.ManifoldSpinStructure.ext_iff.trans ?_
  exact (monodromy_comp_eq_iff h3 h4 (F := F) (fun p => b.apply_symm_apply _) σ τ).trans
    ⟨fun h => ⟨Fin.last _, F, hF, h⟩, fun h γ g g' hg hg' => h.apply_eq hF hg hg'⟩

end Published2.Links.ManifoldSpin

end
