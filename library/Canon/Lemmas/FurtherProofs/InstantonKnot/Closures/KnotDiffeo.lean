/-
Closures of the exteriors of isotopic knots.
-/
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.TubeCone
import Canon.Sutured.KnotClosure

/-!
# Closures of isotopic knots

A closure of the exterior of a knot of the 3-sphere, with a capped Seifert surface, is one for every
isotopic knot, the inclusion of the exterior being composed with a diffeomorphism of the sphere.

## Main definitions

* `InstantonKnot.mapClosure`: the closure of the image of a knot.
-/

open scoped Manifold ContDiff
open Set Sutured

noncomputable section

namespace FurtherProofs.InstantonKnot

open Metric (sphere)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {j : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
include hΦ

/-- The exterior of a knot is that of its image. -/
theorem isKnotExterior_mapDiffeo (h : γ.IsKnotExterior K j) :
    γ.IsKnotExterior (K.mapDiffeo Φ) (Φ ∘ j) := by
  obtain ⟨T, hj, hs, ho, hr, hn, ht, hm⟩ := h
  refine ⟨T.mapDiffeo Φ, Φ.toHomeomorph.isEmbedding.comp hj, Φ.contMDiff.comp hs, fun x =>
    Manifold.Orientation.PreservesAt.comp (f := j) (g := Φ) (hΦ (j x)) (ho x)
      (Φ.mdifferentiable (by simp) _) ((hs x).mdifferentiableAt (by simp)), ?_, hn, ht,
    fun i => ?_⟩
  · rw [range_comp, hr]
    exact (T.exterior_map _ Φ.contMDiff _ _ Φ.surjective).symm
  · obtain ⟨t, ht⟩ := hm i
    exact ⟨t, by rw [image_comp, ht, image_image]; rfl⟩

/-- The capped Seifert surface of a knot is that of its image. -/
theorem isSeifertCapping_mapDiffeo {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
    [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY}
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {θ : Y → ℂ}
    (h : C.IsSeifertCapping K j F θ) :
    C.IsSeifertCapping (K.mapDiffeo Φ) (Φ ∘ j) (Φ '' F) θ := by
  obtain ⟨T, a, ⟨hr, hT⟩, ⟨⟨hj, hF⟩, σ, hσ, hσp, hσF⟩, ha, ⟨hθ, hθ1, hθF, hθr⟩, ht⟩ := h
  refine ⟨T.mapDiffeo Φ, a, ⟨?_, hT.mapDiffeo hΦ⟩,
    ⟨⟨isKnotExterior_mapDiffeo hΦ hj, hF.image Φ le_rfl (K.carrier_mapDiffeo Φ)⟩, σ, hσ, hσp,
      fun t w hw => ?_⟩, ha,
    ⟨hθ, hθ1, ?_, hθr⟩, fun t c φ hφ hc => ht t c φ hφ fun s => Φ.injective (hc s)⟩
  · rw [range_comp, hr]
    exact (T.exterior_map _ Φ.contMDiff _ _ Φ.surjective).symm
  · exact (Φ.injective.mem_set_image).trans (hσF t w hw)
  · have h1 : Φ ⁻¹' (Φ '' F) = F := preimage_image_eq F Φ.injective
    rwa [preimage_comp, h1]

end

/-- The closure of the image of a knot under a diffeomorphism of the sphere. -/
def mapClosure (G : KnotClosure K)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ) :
    KnotClosure (K.mapDiffeo Φ) where
  M := G.M
  orientationM := G.orientationM
  sutures := G.sutures
  inclusion := Φ ∘ G.inclusion
  Y := G.Y
  orientation := G.orientation
  closure := G.closure
  seifertSurface := Φ '' G.seifertSurface
  cappedDual := G.cappedDual
  isKnotExterior := isKnotExterior_mapDiffeo hΦ G.isKnotExterior
  genus_pos := G.genus_pos
  hasNonseparatingCurve := G.hasNonseparatingCurve
  isSeifertCapping := isSeifertCapping_mapDiffeo hΦ G.isSeifertCapping

end FurtherProofs.InstantonKnot
