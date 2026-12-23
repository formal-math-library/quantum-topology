/-
Stated tangles and their bands under diffeomorphisms of surfaces.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.Relation
import Canon.Other.Proofs.Lemmas.Skein.Stated.SkeinMap
import Canon.Published2.SurfaceTangle.Image

/-!
# Stated tangles and their bands under diffeomorphisms

A diffeomorphism of surfaces carries framed curves by its differential and bands as sets of
points.  Both agree: bands run along the framed curves of a stated tangle if and only if the image
bands run along the image curves.

## Main results

* `Published2.Links.StatedTangle.isBandsOf_map_iff`: the bands of `image ψ T` run along the curves
  of `map α ψ` if and only if those of `T` run along the curves of `α`.
* `Published2.Links.StatedTangle.represents_map_iff`: the same up to isotopy.
-/

noncomputable section

open Set Canon Canon.Skein Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace (EuclideanHalfSpace 2) F']
  (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F')

/-- The differential of the map of thickened surfaces. -/
def thickDeriv (z : F × ℝ) : Vec3 →L[ℝ] Vec3 :=
  mfderiv thickeningModel thickeningModel (thickMap ψ) z

theorem loopVel_thickMap {c : ℝ × ℝ → F × ℝ} (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ c)
    (p : ℝ × ℝ) : loopVel (thickMap ψ ∘ c) p = thickDeriv ψ (c p) (loopVel c p) ∧
      loopAcross (thickMap ψ ∘ c) p = thickDeriv ψ (c p) (loopAcross c p) := by
  unfold loopVel loopAcross
  rw [mfderiv_comp p ((contMDiff_thickMap ψ).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))]
  exact ⟨rfl, rfl⟩

theorem bandVel_thickMap {a : ℝ × ℝ → F × ℝ}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ a bandRect) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    bandVel (thickMap ψ ∘ a) p = thickDeriv ψ (a p) (bandVel a p) ∧
      bandAcross (thickMap ψ ∘ a) p = thickDeriv ψ (a p) (bandAcross a p) := by
  unfold bandVel bandAcross
  rw [mfderiv_comp_mfderivWithin p ((contMDiff_thickMap ψ).mdifferentiableAt (by simp))
    (ha.mdifferentiableOn (by simp) p hp) (TangleStack.uniqueMDiffOn_bandRect p hp)]
  exact ⟨rfl, rfl⟩

/-- A framed point which follows a band is carried to one which follows the image of the band. -/
theorem Follows.map {p : FramedPoint F} {z : F × ℝ} {u v : Vec3} (h : Follows p z u v) :
    Follows (framedMap ψ p) (thickMap ψ z) (thickDeriv ψ z u) (thickDeriv ψ z v) := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨rfl, fun x y e => h x y (injective_mfderiv_thickMap ψ p.proj ?_)⟩
  rw [← map_smul, ← map_smul, ← map_add] at e
  exact e

variable [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F']

/-- The images of the bands along the curves of a stated tangle run along the image curves. -/
theorem IsBandsOf.map {α : Canon.Skein.StatedTangle F} {T : StatedSurfaceTangle (𝓡∂ 2) F}
    (h : IsBandsOf α T) : IsBandsOf (α.map ψ) (SurfaceTangle.image ψ T) := by
  obtain ⟨c, a, hp, hT, hc, ha⟩ := h
  refine ⟨fun i => thickMap ψ ∘ c i, fun j => thickMap ψ ∘ a j, ?_, ?_, fun i t => ?_,
    fun j t ht => ?_⟩
  · have := hp.map_diffeomorph ψ
    rwa [ψ.image_boundary (by simp)] at this
  · show tangleImage ψ T.1 = _
    rw [hT, tangleImage_bandSystem]
    rfl
  · obtain ⟨e, e'⟩ := loopVel_thickMap ψ (hp.1.1.1 i) (t, 0)
    rw [e, e']
    exact (hc i t).map ψ
  · obtain ⟨e, e'⟩ := bandVel_thickMap ψ (hp.1.2.1 j) (p := (t, 0))
      ⟨ht, by norm_num, zero_le_one⟩
    rw [e, e']
    exact (ha j t ht).map ψ

variable {α : Canon.Skein.StatedTangle F} {T : StatedSurfaceTangle (𝓡∂ 2) F}

theorem image_symm_image : SurfaceTangle.image ψ.symm (SurfaceTangle.image ψ T) = T := by
  have h (X : Set (F × ℝ)) :
      (Prod.map ψ.symm id '' (Prod.map ψ id '' X : Set (F' × ℝ)) : Set (F × ℝ)) = X := by
    rw [image_image, show (fun p : F × ℝ => Prod.map ψ.symm id (Prod.map ψ id p)) = id from
      funext fun p => Prod.ext (ψ.symm_apply_apply p.1) rfl, image_id]
  exact Subtype.ext <| Prod.ext (h _) <| funext fun l => h _

/-- **Images of tangles agree.**  The bands of the image of `T` run along the framed curves of the
image of `α` exactly when the bands of `T` run along those of `α`. -/
theorem isBandsOf_map_iff : IsBandsOf (α.map ψ) (SurfaceTangle.image ψ T) ↔ IsBandsOf α T := by
  refine ⟨fun h => ?_, fun h => h.map ψ⟩
  have := h.map ψ.symm
  rwa [image_symm_image, show (α.map ψ).map ψ.symm = α from α.map_symm_map ψ.symm] at this

theorem Represents.map (h : Represents α T) :
    Represents (α.map ψ) (SurfaceTangle.image ψ T) := by
  obtain ⟨β, T', hβ, hT, h⟩ := h
  exact ⟨β.map ψ, SurfaceTangle.image ψ T', hβ.map ψ, hT.map ψ,
    h.image_diffeomorph ψ (ψ.image_boundary (by simp)) rfl rfl⟩

/-- **Images of tangles agree up to isotopy.**  The image of `T` represents the image of `α`
exactly when `T` represents `α`. -/
theorem represents_map_iff : Represents (α.map ψ) (SurfaceTangle.image ψ T) ↔ Represents α T := by
  refine ⟨fun h => ?_, fun h => h.map ψ⟩
  have := h.map ψ.symm
  rwa [image_symm_image, show (α.map ψ).map ψ.symm = α from α.map_symm_map ψ.symm] at this

end Published2.Links.StatedTangle
