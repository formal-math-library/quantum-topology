/-
Theories on extended surfaces, read on decorated surfaces and cobordisms.
-/
import Canon.Bordism.ExtendedTQFT
import Canon.DGGPR.GraphFunctor
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.CGP.CylinderUnique
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Forgetting marks and ribbons

* `FurtherTheory.isGraphFunctor_forget`: a theory on extended surfaces, read on decorated surfaces
  and cobordisms by forgetting marked points and ribbon graphs, is a symmetric monoidal functor.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe v u

namespace FurtherTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : ExtendedSurface → Type} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  (Z : ExtendedTQFTB V)

/-- A mapping cylinder with vertical ribbons has the map of the one without ribbons. -/
theorem map_of_isMappingCylinder {S T : DecoratedSurface C}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    {M : DecoratedCobordism S T} (hM : M.IsMappingCylinder f) :
    Z.map (S := S.toExtendedSurface) (S' := T.toExtendedSurface) ⟨M.toBordismB, M.weight⟩ =
      Z.map (S := S.toExtendedSurface) (S' := T.toExtendedSurface)
        (ExtendedBordismB.mappingCylinder f hf) := by
  obtain ⟨ψ, hψ, -, hw⟩ := hM
  obtain ⟨ho, hi, hout⟩ := hψ.isBordismEquiv (CGP.isCylinderMap_relabelIn_cylinder f hf)
  exact Z.map_congr (S := S.toExtendedSurface) (S' := T.toExtendedSurface)
    ⟨M.toBordismB, M.weight⟩ (ExtendedBordismB.mappingCylinder f hf) _ ho hi hout hw

/-- An identity cylinder with vertical ribbons has the identity. -/
theorem map_of_isMappingCylinder_refl {S : DecoratedSurface C} {M : DecoratedCobordism S S}
    (hM : M.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _)) :
    Z.map (S := S.toExtendedSurface) (S' := S.toExtendedSurface) ⟨M.toBordismB, M.weight⟩ =
      LinearMap.id := by
  obtain ⟨ψ, hψ, -, hw⟩ := hM
  obtain ⟨ho, hi, hout⟩ :=
    CGP.IsCylinderMap.isBordismEquiv (f := id) hψ (CGP.isCylinderMap_cylinder S.surface)
  exact (Z.map_congr (S := S.toExtendedSurface) (S' := S.toExtendedSurface)
    ⟨M.toBordismB, M.weight⟩ (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
    _ ho hi hout hw).trans (Z.map_cylinder S.toExtendedSurface)

/-- **Forgetting marks and ribbons**: a theory on extended surfaces, read on decorated surfaces
and cobordisms, is a symmetric monoidal functor. -/
theorem isGraphFunctor_forget :
    IsGraphFunctor (C := C) (fun S => ModuleCat.of ℂ (V S.toExtendedSurface))
      (fun {S T} M => ModuleCat.ofHom
        (Z.map (S := S.toExtendedSurface) (S' := T.toExtendedSurface) ⟨M.toBordismB, M.weight⟩))
      (fun S T => (Z.tensor S.toExtendedSurface T.toExtendedSurface).toModuleIso)
      Z.unit.symm.toModuleIso where
  map_comp M₁ M₂ X := fun ⟨j₁, j₂, hg, _, _, _, hw⟩ =>
    ModuleCat.hom_ext (Z.map_gluing _ _ _ j₁ j₂ ⟨hg, hw⟩)
  μ_natural {S T S' T'} M M' X := by
    rintro ⟨ψ, ⟨ho, hi, hout⟩, -, -, hw⟩
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    exact (Z.map_sum _ _ x y).symm.trans (LinearMap.congr_fun
      (Z.map_congr (S := S.toExtendedSurface.sum S'.toExtendedSurface)
        (S' := T.toExtendedSurface.sum T'.toExtendedSurface)
        (ExtendedBordismB.sum ⟨M.toBordismB, M.weight⟩ ⟨M'.toBordismB, M'.weight⟩)
        ⟨X.toBordismB, X.weight⟩ ψ ho hi hout hw.symm) _)
  map_congr M M' := fun ⟨ψ, ⟨ho, hi, hout⟩, _, hw⟩ =>
    ModuleCat.hom_ext (Z.map_congr _ _ ψ ho hi hout hw)
  map_id _ _ hI := ModuleCat.hom_ext (map_of_isMappingCylinder_refl Z hI)
  associativity S T U _ hA := ModuleCat.hom_ext (TensorProduct.ext_threefold fun x y z =>
    (LinearMap.congr_fun (map_of_isMappingCylinder Z (ClosedOrientedManifold.preserves_sumAssoc
      S.surface T.surface U.surface) hA) _).trans (Z.map_associator _ _ _ x y z))
  left_unitality S _ hL := ModuleCat.hom_ext (TensorProduct.ext' fun r x => by
    have h := (LinearMap.congr_fun (map_of_isMappingCylinder Z
      (ClosedOrientedManifold.preserves_emptySum S.surface) hL) _).trans
        (Z.map_leftUnitor _ (Z.unit.symm r) x)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm)
  right_unitality S _ hR := ModuleCat.hom_ext (TensorProduct.ext' fun x r => by
    have h := (LinearMap.congr_fun (map_of_isMappingCylinder Z
      (ClosedOrientedManifold.preserves_sumEmpty S.surface) hR) _).trans
        (Z.map_rightUnitor _ x (Z.unit.symm r))
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm)
  braided S T _ hB := ModuleCat.hom_ext (TensorProduct.ext' fun x y =>
    (LinearMap.congr_fun (map_of_isMappingCylinder Z (ClosedOrientedManifold.preserves_sumComm
      S.surface T.surface) hB) _).trans (Z.map_braiding _ _ x y))

end FurtherTheory

end
