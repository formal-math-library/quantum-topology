/-
The surface that is filled by balls consists of their boundary spheres.
-/
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Canon.Lemmas.Bordism.OutEndEmbedding
import Canon.Lemmas.Bordism.OutEndOrientation
import Canon.Lemmas.FurtherNotions.SurfaceGluing.BallUnique

/-!
# The surface filled by balls

A surface that is filled by round balls consists of the spheres through which their boundary is
read, and these maps preserve orientation.

## Main results

* `FurtherNotions.SurfaceGluing.IsBallReading.isSpheres_of_filling`
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Manifold
open DefectTQFT.FRS DefectTQFT DefectTQFT.ArcBall DefectTQFT.RoundSphere
open FurtherTheory.FRSGluing
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing.IsBallReading

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {H : DecoratedSurface C} {ι : Type} {sphere : ι → S2 → H.surface.carrier} {U U' : ι → C}
  {label : ι → Arrow C} {shape : unitSquare → ℝ × ℝ × ℝ}
  {B : DecoratedCobordism DecoratedSurface.empty H}
  {Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)}

/-- The spheres cover the surface, and their parametrisations preserve orientation. -/
theorem surjective_and_isOrientedAt (h : IsBallReading sphere U U' label shape B Ψ) :
    (∀ y, ∃ i u, sphere i u = y) ∧ ∀ i u,
      IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := H.surface) (sphere i) u := by
  have := h.finite
  obtain ⟨H', sphere', B', hs, -, Ψ', h'⟩ := exists_isBallReading (C := C) (fun _ : ι => 𝟙_ C)
    (fun _ => 𝟙_ C) fun _ => (λ_ (𝟙_ C)).inv
  obtain ⟨ψ, hψ, hψΨ⟩ := h.exists_diffeomorph h'
  obtain ⟨g, hg⟩ := Manifold.exists_diffeomorph_comp_eq B'.toBordismB.contMDiff_outEnd
    B'.toBordismB.isEmbedding_outEnd.injective B'.toBordismB.injective_mfderiv_outEnd
    B.toBordismB.contMDiff_outEnd B.toBordismB.isEmbedding_outEnd.injective
    B.toBordismB.injective_mfderiv_outEnd ψ
    ((congrArg (ψ '' ·) (boundary_eq_range_outEnd B'.toBordismB).symm).trans
      ((ψ.isLocalDiffeomorph.image_boundary (by simp) ψ.surjective).trans
        (boundary_eq_range_outEnd B.toBordismB)))
  have hgs : ∀ i u, g (sphere' i u) = sphere i u := fun i u => by
    refine B.toBordismB.isEmbedding_outEnd.injective (h.injective ?_)
    rw [hg, hψΨ, h'.outEnd, h.outEnd]
  have hgo := preserves_of_outEnd_comp_eq ψ hψ g fun y => (hg y).symm
  refine ⟨fun y => ?_, fun i u => ?_⟩
  · obtain ⟨i, u, hu⟩ := hs.surjective (g.symm y)
    exact ⟨i, u, by rw [← hgs, hu, g.apply_symm_apply]⟩
  · have hc : IsOrientedAt (M := H'.surface) (N := H.surface) g (sphere' i u) :=
      ⟨g.contMDiff _, hgo _⟩
    exact (hc.comp (hs.oriented i u)).congr (Filter.Eventually.of_forall (hgs i))

/-- **A surface filled by balls consists of their boundary spheres**, with the marked points at the
poles. -/
theorem isSpheres_of_filling (h : IsBallReading sphere U U' label shape B Ψ) :
    IsSpheres sphere U U' :=
  h.isSpheres h.surjective_and_isOrientedAt.2 h.surjective_and_isOrientedAt.1

end FurtherNotions.SurfaceGluing.IsBallReading

end
