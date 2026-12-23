/-
Data of monopole Floer homology and values of Chern classes along diffeomorphisms.
-/
import Canon.Lemmas.HeegaardFloer.ChernPairingPushforward
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Datum
import Canon.MonopoleFloer.SuturedHomology

/-!
# Diffeomorphisms of slices

A diffeomorphism carries spin-c structures along.  The data of a structure are data of its image,
and the first Chern classes have the same values.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isOver_refl`,
  `FurtherProofs.MonopoleKnot.SliceDatum.IsOver.trans`
* `FurtherProofs.MonopoleKnot.hasChernValue_comp_iff`
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y Y' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {s' : Manifold.VectorFieldClass (𝓡 3) Y'}

namespace SliceDatum

/-- The data of a slice are over this slice. -/
theorem isOver_refl (D : SliceDatum) {o : Manifold.Orientation (𝓡 3) D.Slice}
    (ho : ∀ y, ((D.isLocalFrameOn.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) D.field) :
    D.IsOver o (.mk D.field hu) (.refl (𝓡 3) D.Slice ∞) where
  orientation_eq y := by
    have h1 : (D.isLocalFrameOn.toBasisAt (mem_univ y)).map
        ((Diffeomorph.refl (𝓡 3) D.Slice ∞).mfderivToContinuousLinearEquiv (by simp)
          y).toLinearEquiv = D.isLocalFrameOn.toBasisAt (mem_univ y) :=
      Module.Basis.eq_of_apply_eq fun i =>
        congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y =>
          L (D.isLocalFrameOn.toBasisAt (mem_univ y) i)) mfderiv_id
    exact (congrArg (fun b => (Module.Basis.reindex b _).orientation) h1).trans (ho y)
  exists_field := ⟨_, hu, rfl, fun y =>
    (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y => L (D.field y))
      mfderiv_id).symm⟩

/-- Data of a structure are data of its image. -/
theorem IsOver.trans {D : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (h : D.IsOver o s f)
    {g : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'} (hg : o.Preserves o' g) (hs : IsCarriedBy g s s') :
    D.IsOver o' s' (f.trans g) := by
  have hfg (y : D.Slice) (w : TangentSpace (𝓡 3) y) : mfderiv (𝓡 3) (𝓡 3) (f.trans g) y w =
      mfderiv (𝓡 3) (𝓡 3) g (f y) (mfderiv (𝓡 3) (𝓡 3) f y w) :=
    mfderiv_comp_apply y (g.mdifferentiable (by simp) _) (f.mdifferentiable (by simp) y) w
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨A, hA, hA'⟩ := hg (f y)
    refine Eq.trans ?_ hA'
    rw [← h.orientation_eq]
    exact ((reindex_map_orientation_eq_iff finrank_euclideanSpace_fin finrank_euclideanSpace_fin
      _ _ ((D.isLocalFrameOn.toBasisAt (mem_univ y)).map
        ((f.trans g).mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv) A).2
      (one_pos.trans_eq ((congrArg _ (funext fun i => (hA _).trans (hfg y _).symm)).trans
        (Module.Basis.det_self _)).symm)).symm
  · obtain ⟨u, hu, rfl, hu'⟩ := h.exists_field
    exact ⟨_, isRelativeVectorField_pushField g hu, mk_pushField_eq_of_isCarriedBy g hs hu rfl,
      fun y => (pushField_diffeomorph_apply g u (f y)).trans
        ((congrArg _ (hu' y)).trans (hfg y _).symm)⟩

end SliceDatum

variable [T2Space Y] [CompactSpace Y] [T2Space Y'] [CompactSpace Y']

private theorem hasChernValue_comp_symm (f : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hf : o.Preserves o' f)
    (hs : IsCarriedBy f s s') {θ : Y → ℂ} {k : ℤ} (h : HasChernValue o s θ k) :
    HasChernValue o' s' (θ ∘ f.symm) k := by
  obtain ⟨e, he, u, hu, ho, hs', hus, hθ, h1, hk⟩ := h
  have hu' := isRelativeVectorField_pushField f hu
  have he' := isLocalFrameOn_pushFrame f he
  have hus' := contMDiffOn_pushField f.injective f.isLocalDiffeomorph isOpen_univ hus.contMDiffOn
  rw [image_univ, f.surjective.range_eq, contMDiffOn_univ] at hus'
  exact ⟨pushFrame f e, he', _, hu',
    orientation_pushFrame finrank_euclideanSpace_fin finrank_euclideanSpace_fin f hf he he' ho,
    mk_pushField_eq_of_isCarriedBy f hs hu hs', hus', hθ.comp f.symm.contMDiff, fun y => h1 _,
    hk.trans (congrArg (2 * ·) (SeibergWitten.degree_pushforward f hf he he'
      (pushField_diffeomorph_apply f u) hus hu.2.1 hus' hu'.2.1 hθ h1).symm)⟩

/-- Orientation preserving diffeomorphisms keep the values of the first Chern class. -/
theorem hasChernValue_comp_iff (f : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hf : o.Preserves o' f)
    (hs : IsCarriedBy f s s') {θ : Y' → ℂ} {k : ℤ} :
    HasChernValue o s (θ ∘ f) k ↔ HasChernValue o' s' θ k :=
  ⟨fun h => by simpa [Function.comp_def] using hasChernValue_comp_symm f hf hs h,
    hasChernValue_comp_symm f.symm hf.diffeomorph_symm (hs.symm f)⟩

end FurtherProofs.MonopoleKnot
