/-
Images of cubes of links in the 3-sphere under diffeomorphisms.
-/
import Canon.Lemmas.InstantonFloer.ArcLink
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleCube
import Canon.Lemmas.FurtherProofs.SingularModel.RingImage

/-!
# Images of cubes of links

A diffeomorphism of the 3-sphere which keeps the orientation carries the links of a cube to the
links of another cube.

## Main definitions

* `SingularInstanton.ArcLink.image`: the image of a link with an arc.
* `FurtherProofs.SingularCube.SaddleCube.image`: the image of a cube.
-/

open Metric Set SingularInstanton
open scoped Manifold ContDiff

noncomputable section

section

variable {n : ℕ} (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
  (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

namespace SingularInstanton.ArcLink

/-- The image of a link with an arc under a diffeomorphism. -/
def image : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n :=
  Γ.map Φ Φ.contMDiff Φ.injective fun x =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective

theorem carrier_image : (Γ.image Φ).link.carrier = Φ '' Γ.link.carrier :=
  Γ.link.carrier_mapDiffeo Φ

theorem image_arc_image (s : Set ℝ) : (Γ.image Φ).arc '' s = Φ '' (Γ.arc '' s) := by
  rw [image_image]
  rfl

end SingularInstanton.ArcLink

end

namespace FurtherProofs.SingularCube.SaddleCube

variable {N : ℕ} (X : SaddleCube N) (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)

/-- The image of a cube of links under a diffeomorphism of the 3-sphere. -/
def image : SaddleCube N where
  size := X.size
  link v := (X.link v).image Φ
  ball i := Φ ∘ X.ball i
  isOrientedBall i := (X.isOrientedBall i).comp Φ.contMDiff Φ.injective hΦ
  disjoint i j hij := by
    show Disjoint (Φ ∘ X.ball i '' closedBall 0 2) (Φ ∘ X.ball j '' closedBall 0 2)
    rw [image_comp, image_comp]
    exact (disjoint_image_iff Φ.injective).2 (X.disjoint hij)
  mem_iff v i q hq := by
    rw [ArcLink.carrier_image, ← X.mem_iff v i q hq]
    exact Φ.injective.mem_set_image
  carrier_diff v w := by
    have h : Function.Injective Φ := Φ.injective
    simp only [ArcLink.carrier_image, image_comp, ← image_iUnion]
    rw [← image_sdiff h, ← image_sdiff h, X.carrier_diff v w]
  image_arc v w := by rw [ArcLink.image_arc_image, ArcLink.image_arc_image, X.image_arc v w]
  disjoint_arc v i := by
    rw [ArcLink.image_arc_image, image_comp]
    exact (disjoint_image_iff Φ.injective).2 (X.disjoint_arc v i)
  exists_isRingTube := by
    obtain ⟨Ψ, τ, hτ, hi⟩ := X.exists_isRingTube
    obtain ⟨Ψ', h⟩ := hτ.exists_comp hΦ ((X.link 0).carrier_image Φ).symm
      ((X.link 0).image_arc_image Φ _).symm
    refine ⟨Ψ', _, h, fun i => ?_⟩
    rw [range_comp, image_comp]
    exact (disjoint_image_iff Φ.injective).2 (hi i)
  exists_isSingularModel v := by
    obtain ⟨A, hA⟩ := X.exists_isSingularModel v
    obtain ⟨Ψ, Θ, h, -⟩ := InstantonKnot.exists_isArcLinkEquiv (Φ := Φ)
      ((X.link v).carrier_image Φ).symm ((X.link v).image_arc_image Φ _).symm
    exact ⟨_, h.symm.isSingularModel_pullForm hA⟩

end FurtherProofs.SingularCube.SaddleCube
