/-
Framed necks of genus two under diffeomorphisms.
-/
import Canon.Lemmas.Manifold.FrameDiffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.CoverSheet
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Layer
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SheetFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SheetMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverMap

/-!
# Framed necks under a diffeomorphism

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.pushFrame`: a diffeomorphism carries the sheets and the
  frame to those of a framed neck over its target.
-/

open scoped ContDiff Manifold Quaternion
open Set Function

namespace FurtherProofs.PropertyP

variable {E E' H H' : Type} {W W' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [TopologicalSpace W']
  [ChartedSpace H' W'] [IsManifold I' ∞ W'] {a : RootData (Fin 2) W} {b : RootData (Fin 2) W'}
  {f : Fin 3 → (x : W) → TangentSpace I x} {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → a.Cover}

/-- **A framed neck under a diffeomorphism** of the bases. -/
theorem IsFramedNeck.pushFrame (h : IsFramedNeck I (a.liftFrame f) pairTwist d d' up low)
    (Φ : W ≃ₘ^∞⟮I, I'⟯ W')
    (hb : ∀ i w, b.toFun i (Φ w) = (1 : Fin 2 → W → ℂ) i w ^ 2 * a.toFun i w) :
    IsFramedNeck I' (b.liftFrame (Manifold.pushFrame Φ f)) pairTwist d d'
      (RootData.coverMap hb ∘ up) (RootData.coverMap hb ∘ low) := by
  have hN := h.toIsGenusTwoNeck.comp (fun p => RootData.isLocalDiffeomorphAt_of_proj
      (RootData.continuous_coverMap hb Φ.continuous fun _ => continuous_const).continuousAt
      ((RootData.isLocalDiffeomorph_proj I ∞ p).comp I' W' (Φ.isLocalDiffeomorph _)))
    ⟨RootData.injective_coverMap hb Φ.injective, range_eq_univ.1 (by
      rw [RootData.range_coverMap, EquivLike.range_eq_univ Φ, preimage_univ])⟩
    (RootData.coverMap_smul hb)
  refine ⟨hN, h.toIsNeckTwist, b.isTwist _, fun i x hx => ?_⟩
  have hx' := widePlane_subset hx
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I up x :=
    (h.isSheet_up.isLocalDiffeomorphAt x hx').contMDiffAt.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I I a.proj (up x) :=
    (RootData.contMDiff_proj (n := ∞) _).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt I I' Φ (a.proj (up x)) := (Φ.contMDiff _).mdifferentiableAt (by simp)
  have h4 : f i (a.proj (up x)) = mfderiv I I a.proj (up x)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) I up x (sheetBasis i)) :=
    (RootData.mfderiv_proj_liftFrame i (up x)).symm.trans (congrArg _ (h.mfderiv_eq i x hx).symm)
  refine (RootData.liftFrame_eq_mfderiv hN.isSheet_up (B := Φ ∘ a.proj ∘ up) (fun _ _ => rfl) hx'
    ((Manifold.pushFrame_apply Φ f i (a.proj (up x))).trans ?_)).symm
  refine (congrArg _ h4).trans ((mfderiv_comp_apply x h3 (h2.comp x h1) _).trans ?_).symm
  exact congrArg _ (mfderiv_comp_apply x h2 h1 _)

end FurtherProofs.PropertyP
