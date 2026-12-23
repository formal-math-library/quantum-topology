import Canon.Lemmas.CategoryTheory.CounitOfGenerators
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Projection maps of composite adjunctions

The projection map of a composite adjunction is built from those of its factors, that of an
equivalence is invertible and monoidally isomorphic left adjoints have the same projection maps up
to isomorphism.  So invertibility passes to composites with equivalences.

See more: Lurie, *Higher algebra*, Section 4.7.4; Ben-Zvi, Francis and Nadler, *Integral
transforms and Drinfeld centers*, Proposition 3.10.

## Main results

* `LanglandsTheory.Sections.isIso_projectionMap_comp`,
  `LanglandsTheory.Sections.isIso_projectionMap_ofNatIsoLeft`.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LanglandsTheory.Sections

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G)

/-- The projection maps of an equivalence are invertible. -/
theorem isIso_projectionMap_of_isEquivalence [F.IsEquivalence] (X : C) (Y : D) :
    IsIso (adj.projectionMap X Y) := by
  have := adj.isEquivalence_right_of_isEquivalence_left
  rw [Adjunction.projectionMap, adj.homEquiv_unit]
  infer_instance

variable {F' : D ⥤ E} [F'.Monoidal] {G' : E ⥤ D} (adj' : F' ⊣ G')

/-- **The projection maps of a composite are invertible when those of the factors are.** -/
theorem isIso_projectionMap_comp (X : C) (Y : E) [IsIso (adj.projectionMap X (G'.obj Y))]
    [IsIso (adj'.projectionMap (F.obj X) Y)] :
    IsIso ((adj.comp adj').projectionMap X Y) := by
  have key : (adj.comp adj').projectionMap X Y =
      adj.projectionMap X (G'.obj Y) ≫ G.map (adj'.projectionMap (F.obj X) Y) := by
    apply ((adj.comp adj').homEquiv _ _).symm.injective
    refine (Equiv.symm_apply_apply _ _).trans ?_
    rw [Adjunction.homEquiv_counit, Adjunction.comp_counit_app, Adjunction.comp_counit_app]
    simp only [Functor.comp_map, Functor.comp_obj]
    have h₁ : F.map (adj.projectionMap X (G'.obj Y)) ≫ adj.counit.app _ =
        δ F X (G.obj (G'.obj Y)) ≫ F.obj X ◁ adj.counit.app (G'.obj Y) :=
      (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
    have h₂ : F'.map (adj'.projectionMap (F.obj X) Y) ≫ adj'.counit.app _ =
        δ F' (F.obj X) (G'.obj Y) ≫ F'.obj (F.obj X) ◁ adj'.counit.app Y :=
      (adj'.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
    rw [F.map_comp, F'.map_comp, Category.assoc, ← F'.map_comp_assoc (F.map (G.map _)) _,
      adj.counit_naturality, F'.map_comp_assoc, h₂, ← F'.map_comp_assoc, h₁,
      F'.map_comp_assoc, MonoidalCategory.whiskerLeft_comp]
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact δ_natural_right_assoc F' _ _ _
  rw [key]
  infer_instance

variable {F₁ : C ⥤ D} [F₁.Monoidal] (e : F ≅ F₁) [NatTrans.IsMonoidal e.hom]

/-- **The projection maps of a monoidally isomorphic left adjoint are invertible.** -/
theorem isIso_projectionMap_ofNatIsoLeft (X : C) (Y : D) [IsIso (adj.projectionMap X Y)] :
    IsIso ((adj.ofNatIsoLeft e).projectionMap X Y) := by
  have key : (adj.ofNatIsoLeft e).projectionMap X Y =
      adj.projectionMap X Y ≫ G.map (e.hom.app X ▷ Y) := by
    apply ((adj.ofNatIsoLeft e).homEquiv _ _).symm.injective
    refine (Equiv.symm_apply_apply _ _).trans ?_
    rw [← cancel_epi (e.hom.app (X ⊗ G.obj Y))]
    have hδ : e.hom.app (X ⊗ G.obj Y) ≫ δ F₁ X (G.obj Y) =
        δ F X (G.obj Y) ≫ (e.hom.app X ⊗ₘ e.hom.app (G.obj Y)) := by
      rw [← cancel_epi (μ F X (G.obj Y)), Functor.Monoidal.μ_δ_assoc,
        NatTrans.IsMonoidal.tensor_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    have h₁ : F.map (adj.projectionMap X Y) ≫ adj.counit.app _ =
        δ F X (G.obj Y) ≫ F.obj X ◁ adj.counit.app Y :=
      (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
    have hε : ∀ Z, (adj.ofNatIsoLeft e).counit.app Z = e.inv.app (G.obj Z) ≫ adj.counit.app Z :=
      fun Z => by simp [Adjunction.ofNatIsoLeft]
    rw [Adjunction.homEquiv_counit, hε, hε, ← e.hom.naturality_assoc, Iso.hom_inv_id_app_assoc,
      F.map_comp, Category.assoc, adj.counit_naturality, reassoc_of% h₁,
      reassoc_of% hδ, tensorHom_def_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id_app_assoc, whisker_exchange]
  rw [key]
  infer_instance

end LanglandsTheory.Sections
