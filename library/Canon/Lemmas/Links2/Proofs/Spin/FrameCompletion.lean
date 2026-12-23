/-
Completions of the frames of a level by a normal vector.
-/
import Canon.Lemmas.Links2.Proofs.Spin.Hypersurface

/-!
# Completions of the frames of a level

In the proofs a field of vectors along a closed 3-manifold in a filling completes the positive
frames of the 3-manifold to positive frames of the filling, when it is put in the last place.  This
is the official completion of the frames with the vectors of the field in the last place.

## Main result

* `Published2.Links.ManifoldSpin.eq_completion_iff`
-/

open scoped Manifold
open Manifold Module OrientedFrameBundle

namespace Published2.Links.ManifoldSpin

variable {M N : Canon.ClosedOrientedManifold 3}
  {W : Canon.Bordism M (Canon.ClosedOrientedManifold.empty 3)} {ι : N.carrier → W.carrier}

/-- **Completions of frames.**  Let a continuous vector field `w` along a map `ι` of a closed
3-manifold to a filling complete the positive frames of the 3-manifold.  A map of the official frame
bundles is the completion by `w` of the proofs exactly when it is an official completion of the
frames with the vectors of `w` in the last place. -/
theorem eq_completion_iff {hι : Continuous (tangentMap (𝓡 3) (Canon.collarModel 3) ι)}
    {w : C(N.carrier, TangentBundle (Canon.collarModel 3) W.carrier)}
    {hpos : ∀ e : Canon.PositiveFrames N.orientation 3, Canon.IsPositiveTangentFrame W.orientation
      (Fin.snoc (fun i => tangentMap (𝓡 3) (Canon.collarModel 3) ι (e.1 i))
        (w (Canon.PositiveFrames.foot N.orientation 3 e)))}
    {F : C(OrientedFrameBundle (Manifold.Orientation.ofOther N.orientation),
      OrientedFrameBundle (Manifold.Orientation.ofOther W.orientation))} :
    (∀ p, otherHomeomorph finrank_filling (F p) =
        Canon.Bordism.completion hι w hpos (otherHomeomorph finrank_euclideanSpace_fin p)) ↔
      Published2.SpinHypersurface.IsFrameCompletion ι (Fin.last _) F ∧
        ∀ p, (F p).1.2 (Fin.cast finrank_filling.symm (Fin.last 3)) = w p.1.1 := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let a : OrientedFrameBundle (Manifold.Orientation.ofOther N.orientation) ≃ₜ
    Canon.PositiveFrames N.orientation 3 := otherHomeomorph h3
  have hfoot (p) : Canon.PositiveFrames.foot N.orientation 3 (a p) = p.1.1 :=
    (congrArg Bundle.TotalSpace.proj (p.totalSpaceMk_vec _)).symm
  constructor
  · intro h
    have hv (p) (i : Fin 4) : (F p).1.2 (Fin.cast finrank_filling.symm i) =
        (Canon.Bordism.completion hι w hpos (a p)).1 i :=
      congrArg (fun e => e.1 i) (h p)
    refine ⟨⟨by simp, fun p => ⟨?_, fun i => ?_⟩⟩, fun p => ?_⟩
    · have h0 := hv p (Fin.castSucc 0)
      rw [Canon.Bordism.completion_castSucc, ← (F p).totalSpaceMk_vec] at h0
      exact (congrArg Bundle.TotalSpace.proj h0).trans (congrArg ι (hfoot p))
    · rw [Fin.succAbove_last]
      exact (hv p (Fin.cast h3 i).castSucc).trans (Canon.Bordism.completion_castSucc _ _)
    · rw [hv, Canon.Bordism.completion_last, hfoot]
  · rintro ⟨⟨_, h⟩, hw⟩ p
    refine Subtype.ext (funext fun i => ?_)
    induction i using Fin.lastCases with
    | last =>
      exact (hw p).trans ((congrArg w (hfoot p).symm).trans
        (Canon.Bordism.completion_last (a p)).symm)
    | cast i =>
      have h1 := (h p).2 (Fin.cast h3.symm i)
      rw [Fin.succAbove_last] at h1
      exact h1.trans (Canon.Bordism.completion_castSucc (a p) i).symm

end Published2.Links.ManifoldSpin
