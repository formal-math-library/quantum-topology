import Canon.Lemmas.Links2.Proofs.Spin.Hypersurface

/-!
# Spin structures that extend over a bordism

The proofs restrict a spin structure of a 4-dimensional bordism to the incoming boundary by
completing the frames of the boundary with the inward normal of the collar.  This is the official
restriction of a spin structure to a hypersurface.

## Main result

* `Published2.Links.ManifoldSpin.isSpinExtension_iff`
-/

open scoped Manifold ContDiff
open Manifold Module OrientedFrameBundle

namespace Published2.Links.ManifoldSpin

variable {M N : Canon.ClosedOrientedManifold 3} {W : Canon.Bordism M N}

/-- The collar carries a tangent vector of the incoming boundary by its differential. -/
theorem tangentMap_inCollar (v : TangentBundle (𝓡 3) M.carrier) :
    tangentMap (𝓡 3) (Canon.collarModel 3) (fun x => W.inCollar (x, 0)) v =
      W.collarTangent v 0 := by
  have hg : MDifferentiable (𝓡 3) (Canon.collarModel 3)
      (fun x : M.carrier => (x, (0 : EuclideanHalfSpace 1))) :=
    mdifferentiable_id.prodMk mdifferentiable_const
  refine (tangentMap_comp_at v ((W.isLocalDiffeomorph_inCollar.contMDiff).mdifferentiable
    (by simp) _) (hg _)).trans
      (congrArg (tangentMap (Canon.collarModel 3) (Canon.collarModel 3) W.inCollar) ?_)
  refine tangentMap_prod_left.trans ?_
  exact Bundle.TotalSpace.ext rfl
    (heq_of_eq (congrArg (Prod.mk _) (zero_smul ℝ Canon.Bordism.halfLineUnit).symm))

/-- **Spin structures on bordisms.**  Let a bordism and its incoming boundary be connected.  A spin
structure of the bordism extends one of the boundary in the sense of the proofs exactly when the
second is the official restriction of the first. -/
theorem isSpinExtension_iff [ConnectedSpace M.carrier] [ConnectedSpace W.carrier]
    {p₀ : OrientedFrameBundle (Manifold.Orientation.ofOther M.orientation)}
    {q₀ : OrientedFrameBundle (Manifold.Orientation.ofOther W.orientation)}
    (σ : SpinStructureB _ p₀) (τ : SpinStructureB _ q₀) :
    W.IsSpinExtension (spinEquiv q₀ finrank_filling τ) (spinEquiv p₀ finrank_euclideanSpace_fin σ) ↔
      Published2.SpinHypersurface.IsRestriction σ (fun x => W.inCollar (x, 0)) τ := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let a : OrientedFrameBundle (Manifold.Orientation.ofOther M.orientation) ≃ₜ
    Canon.PositiveFrames M.orientation 3 := otherHomeomorph h3
  let b : OrientedFrameBundle (Manifold.Orientation.ofOther W.orientation) ≃ₜ
    Canon.PositiveFrames W.orientation 4 := otherHomeomorph finrank_filling
  let F : C(OrientedFrameBundle (Manifold.Orientation.ofOther M.orientation),
      OrientedFrameBundle (Manifold.Orientation.ofOther W.orientation)) :=
    ContinuousMap.comp (b.symm : C(_, _)) (W.boundaryFrame.comp (a : C(_, _)))
  have hΦ (e) (i : Fin 3) : (W.boundaryFrame e).1 i.castSucc =
      tangentMap (𝓡 3) (Canon.collarModel 3) (fun x => W.inCollar (x, 0)) (e.1 i) := by
    change W.boundaryTuple e.1 i.castSucc = _
    rw [Canon.Bordism.boundaryTuple, Fin.snoc_castSucc, tangentMap_inCollar]
  have hF : Published2.SpinHypersurface.IsFrameCompletion (fun x => W.inCollar (x, 0)) (Fin.last _)
      F := by
    refine ⟨by simp, fun p => ⟨?_, fun i => ?_⟩⟩
    · refine (congrArg Bundle.TotalSpace.proj (hΦ (a p) 0)).trans
        (congrArg (fun x => W.inCollar (x, 0)) ?_)
      exact congrArg Bundle.TotalSpace.proj (p.totalSpaceMk_vec _).symm
    · rw [Fin.succAbove_last]
      exact hΦ (a p) (Fin.cast h3 i)
  exact (monodromy_comp_eq_iff h3 finrank_filling (F := F) (fun p => b.apply_symm_apply _)
    σ τ).trans ⟨fun h => ⟨Fin.last _, F, hF, h⟩, fun h γ g g' hg hg' => h.apply_eq hF hg hg'⟩

end Published2.Links.ManifoldSpin
