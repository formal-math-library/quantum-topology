/-
The boundary surface of a knot exterior in the coordinates of a tube.
-/
import Canon.Lemmas.GaugeAnalysis.KnotExterior.BoundaryTorus
import Canon.Lemmas.Manifold.HalfSpaceImageUnique
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.Manifold.OrientedBoundaryTransfer

/-!
# Coordinates on the boundary of a knot exterior

Let a manifold with boundary be embedded onto the exterior of a tube of a knot, and let a surface be
its oriented boundary.  The angles of the tube, the first round the knot and the second against it,
give a diffeomorphism of this surface with the torus that preserves orientation.

## Main results

* `GaugeAnalysis.KnotExterior.exists_diffeomorph_boundary`
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotExterior

open Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
  {oM : Orientation (𝓡 3) M} (hT : T.PreservesOrientation oM)
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W] [IsManifold (𝓡∂ 3) ∞ W]
  {oW : Orientation (𝓡∂ 3) W} {ι : W → M} (hι : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ ι) (hιe : IsEmbedding ι)
  (hιr : range ι = T.exterior) (hιo : oW.Preserves oM ι)
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {oS : Orientation (𝓡 2) S} {j : S → W}
  (hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j) (hjo : oS.IsBoundary j oW)

include hι hιe hιr hιo in
/-- A manifold embedded onto the exterior is diffeomorphic to it. -/
theorem exists_diffeomorph_shell :
    ∃ d : W ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ Shell T, oW.Preserves (shellOrientation T oM) d ∧
      ∀ x, (d x).val = ι x := by
  have : CompactSpace W := isCompact_univ_iff.1 (hιe.isInducing.isCompact_iff.2 (by
    rw [image_univ, hιr]
    exact T.isClosed_exterior.isCompact))
  let π : W → Shell T := fun w => (⟨ι w, hιr ▸ mem_range_self w⟩ : ↥T.exterior)
  have hπ : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ π := Shell.contMDiff_of_val hι
  have hv : MDifferentiable (𝓡∂ 3) (𝓡 3) (Shell.val : Shell T → M) :=
    Shell.contMDiff_val.mdifferentiable (by simp)
  have hd : ∀ x, Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) π x) := fun x => by
    obtain ⟨A, hA, -⟩ := hιo x
    have h := mfderiv_comp x (hv (π x)) (hπ.mdifferentiable (by simp) x)
    refine Injective.of_comp (f := mfderiv (𝓡∂ 3) (𝓡 3) (Shell.val : Shell T → M) (π x))
      fun v w hvw => A.injective ?_
    rw [hA, hA]
    exact (DFunLike.congr_fun h v).trans (hvw.trans (DFunLike.congr_fun h w).symm)
  have hr : range π = range (id : Shell T → Shell T) := by
    rw [range_id]
    exact range_eq_univ.2 fun y => by
      obtain ⟨w, hw⟩ := hιr.ge (y : ↥T.exterior).2
      exact ⟨w, Shell.isEmbedding_val.injective hw⟩
  obtain ⟨d, hd, hdx⟩ := HalfSpace.exists_diffeomorph_of_range_eq (j := π) (e := id)
    (oX := shellOrientation T oM) hπ
    (fun x y h => hιe.injective (congrArg Shell.val h)) hd
    (fun x => (preserves_val (π x)).of_comp_left (hιo x) (hv _) (hπ.mdifferentiable (by simp) x))
    contMDiff_id injective_id (fun x => by rw [mfderiv_id]; exact injective_id)
    (Orientation.preservesAt_id _) hr
  exact ⟨d, hd, fun x => congrArg Shell.val (hdx x)⟩

include hT hι hιe hιr hιo hj hjo in
/-- **Coordinates on the oriented boundary of a knot exterior.** -/
theorem exists_diffeomorph_boundary :
    ∃ e : S ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ Circle × Circle,
      oS.Preserves Surface.torusOrientation e ∧
        ∀ y, ι (j y) = T.phasePoint 0 (e y) := by
  obtain ⟨d, hdo, hdv⟩ := exists_diffeomorph_shell hι hιe hιr hιo
  have hb := isBoundary_torusInclusion hT
  have hr : range (ι ∘ j) = range (Shell.val ∘ torusInclusion T) := by
    rw [range_comp, range_comp, hjo.2.2.1, range_torusInclusion, ← d.image_boundary (by simp),
      image_image]
    exact image_congr fun x _ => (hdv x).symm
  have hd : ∀ y, Injective (mfderiv (𝓡 2) (𝓡 3) (ι ∘ j) y) := fun y => by
    obtain ⟨A, hA, -⟩ := hιo (j y)
    have h := mfderiv_comp y (hι.mdifferentiable (by simp) (j y)) (hj.mdifferentiable (by simp) y)
    exact fun v w hvw => hjo.2.2.2.1 y (A.injective (by
      rw [hA, hA]
      exact (DFunLike.congr_fun h v).symm.trans (hvw.trans (DFunLike.congr_fun h w))))
  have hv : MDifferentiable (𝓡∂ 3) (𝓡 3) (Shell.val : Shell T → M) :=
    Shell.contMDiff_val.mdifferentiable (by simp)
  have hd' : ∀ y, Injective (mfderiv (𝓡 2) (𝓡 3) (Shell.val ∘ torusInclusion T) y) := fun y => by
    have h := mfderiv_comp y (hv _) ((hb.1 y).mdifferentiableAt one_ne_zero)
    rw [h]
    exact (Shell.bijective_mfderiv_val _).1.comp (hb.2.2.2.1 y)
  obtain ⟨e, he⟩ := exists_diffeomorph_of_range_eq (hι.comp hj) (contMDiff_torusInclusion T)
    (hιe.comp hjo.2.1) (Shell.isEmbedding_val.comp (isEmbedding_torusInclusion T)) hd hd' hr
  refine ⟨e.trans FlatTorus.circleProd, fun y => ?_, fun y => (he y).symm⟩
  have he' : oS.PreservesAt (FlatTorus.orientation 2) e y :=
    hjo.preservesAt_of_comp_eventuallyEq hb (d.mdifferentiable (by simp) (j y)) (hdo (j y))
      (e.mdifferentiable (by simp) y) (.of_forall fun z => Shell.isEmbedding_val.injective
        ((hdv (j z)).trans (he z).symm))
  exact (FlatTorus.preserves_circleProd (e y)).comp he'
    (FlatTorus.circleProd.mdifferentiable (by simp) _) (e.mdifferentiable (by simp) y)

end GaugeAnalysis.KnotExterior

end
