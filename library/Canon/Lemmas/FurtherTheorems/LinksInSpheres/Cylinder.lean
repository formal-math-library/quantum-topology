/-
Cylinders over links in 3-spheres as link cobordisms.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.CylinderSurface
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Framing
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.UnitLaws

/-!
# Cylinders over links

The product of the segment and a link in a 3-sphere is a link cobordism.  Gluing it to an end of a
link cobordism changes nothing.

## Main results

* `FurtherTheorems.LinksInSpheres.Cobordism.cylinder`: the cylinder over a link.
* `FurtherTheorems.LinksInSpheres.Cobordism.isGluing_cylinder_left`: the cylinder at the incoming end.
* `FurtherTheorems.LinksInSpheres.Cobordism.isGluing_cylinder_right`: the cylinder at the outgoing end.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The product framing is a framing of the cylinder over a link. -/
theorem isFraming_cylinderSurface (X : LinkInSphere) :
    IsFraming (Exists.choose (existsUnique_cylinderSurface X))
      (productFraming (BordismB.cylinderDiffeomorph X.sphere) X.link) := by
  obtain ⟨ν⟩ := X.isSphere'
  exact (Exists.choose_spec (existsUnique_cylinderSurface X)).1.exists_surface ν

variable {X Y : LinkInSphere}

/-- The cylinder over a link in a 3-sphere: the product of the segment `[0, 1]` and the link, with
the framing of the link, in the product of the segment and the 3-sphere. -/
def Cobordism.cylinder (X : LinkInSphere) : Cobordism X X where
  space := BordismB.cylinder X.sphere
  isProduct' := X.isSphere'.map fun ν => (BordismB.cylinderDiffeomorph X.sphere).trans
    ((Diffeomorph.refl (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) ∞).prodCongr ν)
  surface := Exists.choose (existsUnique_cylinderSurface X)
  boundary_surface' := (Exists.choose_spec (existsUnique_cylinderSurface X)).1.2.1
  incoming' := (Exists.choose_spec (existsUnique_cylinderSurface X)).1.incoming
  outgoing' := (Exists.choose_spec (existsUnique_cylinderSurface X)).1.outgoing
  framing := productFraming (BordismB.cylinderDiffeomorph X.sphere) X.link
  isFraming' := ⟨isFraming_cylinderSurface X, isFramedInCollar_in.isFramedNearEnd,
    isFramedInCollar_out.isFramedNearEnd⟩

namespace OrientedCobordism

variable (C : OrientedCobordism X Y)

/-- An oriented link cobordism is glued from the cylinder at its incoming end and itself, with every
framing that is a product in a short collar. -/
theorem exists_isGluingBy_cylinder_left {δ : ℝ} (hδ : 0 < δ)
    (h : IsProductInCollar X.link (Manifold.shrunkCollar C.space.inCollar δ) 1 C.surface) :
    ∃ j₁ j₂, (Cobordism.cylinder X).IsGluingBy C C j₁ j₂ ∧
      ∀ A, IsFraming C.surface A →
        IsFramedInCollar X.link (Manifold.shrunkCollar C.space.inCollar δ) A →
        A = tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ '' (Cobordism.cylinder X).framing ∪
          tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ '' A := by
  obtain ⟨ν⟩ := X.isSphere'
  obtain ⟨j₁, j₂, hj, hc, hf, hN⟩ := exists_isGluing_cylinder_left C.space ν
    (Exists.choose_spec (existsUnique_cylinderSurface X)).1 (isFraming_cylinderSurface X) hδ h
  exact ⟨j₁, j₂, ⟨hj, hc, hf⟩, hN⟩

/-- An oriented link cobordism is glued from itself and the cylinder at its outgoing end, with every
framing that is a product in a short collar. -/
theorem exists_isGluingBy_cylinder_right {δ : ℝ} (hδ : 0 < δ)
    (h : IsProductInCollar Y.link (Manifold.shrunkCollar C.space.outCollar δ) (-1) C.surface) :
    ∃ j₁ j₂, C.IsGluingBy (Cobordism.cylinder Y).toOrientedCobordism C j₁ j₂ ∧
      ∀ A, IsFraming C.surface A →
        IsFramedInCollar Y.link (Manifold.shrunkCollar C.space.outCollar δ) A →
        A = tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ '' A ∪
          tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ '' (Cobordism.cylinder Y).framing := by
  obtain ⟨ν⟩ := Y.isSphere'
  obtain ⟨j₁, j₂, hj, hc, hf, hN⟩ := exists_isGluing_cylinder_right C.space ν
    (Exists.choose_spec (existsUnique_cylinderSurface Y)).1 (isFraming_cylinderSurface Y) hδ h
  exact ⟨j₁, j₂, ⟨hj, hc, hf⟩, hN⟩

/-- An oriented link cobordism is glued from the cylinder at its incoming end and itself. -/
theorem isGluingBy_cylinder_left :
    ∃ j₁ j₂, (Cobordism.cylinder X).IsGluingBy C C j₁ j₂ := by
  obtain ⟨δ, hδ, h⟩ := C.incoming'.exists_shrunkCollar
    (C.space.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (n := ∞) (by simp))
  obtain ⟨j₁, j₂, hj, -⟩ := C.exists_isGluingBy_cylinder_left hδ (h δ hδ le_rfl)
  exact ⟨j₁, j₂, hj⟩

/-- An oriented link cobordism is glued from itself and the cylinder at its outgoing end. -/
theorem isGluingBy_cylinder_right :
    ∃ j₁ j₂, C.IsGluingBy (Cobordism.cylinder Y).toOrientedCobordism C j₁ j₂ := by
  obtain ⟨δ, hδ, h⟩ := C.outgoing'.exists_shrunkCollar
    (C.space.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (n := ∞) (by simp))
  obtain ⟨j₁, j₂, hj, -⟩ := C.exists_isGluingBy_cylinder_right hδ (h δ hδ le_rfl)
  exact ⟨j₁, j₂, hj⟩

end OrientedCobordism

namespace Cobordism

variable (C : Cobordism X Y)

/-- A link cobordism is glued from the cylinder at its incoming end and itself. -/
theorem isGluing_cylinder_left : IsGluing (cylinder X) C C := by
  obtain ⟨δ, hδ, h, hA⟩ := exists_shrunkCollar C.incoming' C.isFraming'.2.1
    (C.space.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (n := ∞) (by simp))
  obtain ⟨j₁, j₂, hj, hN⟩ := C.exists_isGluingBy_cylinder_left hδ h
  exact ⟨j₁, j₂, hj, hN _ C.isFraming'.1 hA⟩

/-- A link cobordism is glued from itself and the cylinder at its outgoing end. -/
theorem isGluing_cylinder_right : IsGluing C (cylinder Y) C := by
  obtain ⟨δ, hδ, h, hA⟩ := exists_shrunkCollar C.outgoing' C.isFraming'.2.2
    (C.space.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (n := ∞) (by simp))
  obtain ⟨j₁, j₂, hj, hN⟩ := C.exists_isGluingBy_cylinder_right hδ h
  exact ⟨j₁, j₂, hj, hN _ C.isFraming'.1 hA⟩

end Cobordism

end FurtherTheorems.LinksInSpheres

end
