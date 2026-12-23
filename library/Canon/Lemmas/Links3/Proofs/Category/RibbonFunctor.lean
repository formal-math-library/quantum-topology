/-
Ribbon functors of the proofs are the official ones.
-/
import Canon.Bridge.Proofs.CGP.SlicedFunctor
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Ribbon functors

The proofs use braided functors that keep the twist, together with isomorphisms from the image of a
dual to the dual of the image under which the pairings correspond (`CGP.Bridge.RibbonTransfer`).
These isomorphisms exist for every monoidal functor and are determined by the pairings.  So a
braided functor has such a structure exactly when it is a ribbon functor in the official sense, and
has at most one.

## Main results

* `Published3.Links.nonempty_ribbonTransfer_iff`
* `Published3.Links.subsingleton_ribbonTransfer`
-/

universe v v' u u'

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Published3.Links

section Dual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {C' : Type u'}
  [Category.{v'} C'] [MonoidalCategory C'] [RightRigidCategory C'] (Φ : C ⥤ C') [Φ.Monoidal]

/-- A monoidal functor carries the dual of an object to the dual of its image, and the pairings to
the pairings. -/
theorem exists_map_rightDual (X : C) :
    ∃ e : Φ.obj Xᘁ ≅ (Φ.obj X)ᘁ,
      Φ.map (η_ X Xᘁ) ≫ δ Φ X Xᘁ ≫ Φ.obj X ◁ e.hom = η Φ ≫ η_ (Φ.obj X) (Φ.obj X)ᘁ ∧
        Φ.map (ε_ X Xᘁ) ≫ η Φ = δ Φ Xᘁ X ≫ e.hom ▷ Φ.obj X ≫ ε_ (Φ.obj X) (Φ.obj X)ᘁ := by
  let p := Functor.Monoidal.mapExactPairing Φ X Xᘁ
  refine ⟨rightDualIso p HasRightDual.exact, ?_, ?_⟩
  · have h : (ε Φ ≫ Φ.map (η_ X Xᘁ) ≫ δ Φ X Xᘁ) ≫
        Φ.obj X ◁ (rightDualIso p HasRightDual.exact).hom =
          η_ (Φ.obj X) (Φ.obj X)ᘁ ≫ 𝟙 (Φ.obj X) ▷ (Φ.obj X)ᘁ :=
      @coevaluation_comp_rightAdjointMate C' _ _ (Φ.obj X) (Φ.obj X) _ ⟨Φ.obj Xᘁ⟩ (𝟙 (Φ.obj X))
    rw [id_whiskerRight, Category.comp_id, Category.assoc, Category.assoc] at h
    rw [← h, Functor.Monoidal.η_ε_assoc]
  · have h : (rightDualIso p HasRightDual.exact).hom ▷ Φ.obj X ≫ ε_ (Φ.obj X) (Φ.obj X)ᘁ =
        Φ.obj Xᘁ ◁ 𝟙 (Φ.obj X) ≫ μ Φ Xᘁ X ≫ Φ.map (ε_ X Xᘁ) ≫ η Φ :=
      @rightAdjointMate_comp_evaluation C' _ _ (Φ.obj X) (Φ.obj X) _ ⟨Φ.obj Xᘁ⟩ (𝟙 (Φ.obj X))
    rw [h, whiskerLeft_id, Category.id_comp, Functor.Monoidal.δ_μ_assoc]

end Dual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] {C' : Type u'} [Category.{v'} C']
  [MonoidalCategory C'] [RightRigidCategory C'] [BraidedCategory C'] [Canon.RibbonCategory C']
  (Φ : C ⥤ C') [Φ.Braided]

/-- **Ribbon functors.** A braided functor between ribbon categories has the structure
`CGP.Bridge.RibbonTransfer` exactly when it is a ribbon functor for the twists of the two
categories. -/
theorem nonempty_ribbonTransfer_iff :
    Nonempty (CGP.Bridge.RibbonTransfer Φ) ↔
      TensorCat.IsRibbonFunctor Φ (TensorCat.otherTwist C) (TensorCat.otherTwist C') := by
  refine ⟨fun ⟨D⟩ => ⟨TensorCat.isRibbon_otherTwist C, TensorCat.isRibbon_otherTwist C',
    D.map_twist⟩, fun h => ?_⟩
  choose e he₁ he₂ using exists_map_rightDual Φ
  exact ⟨⟨e, he₁, he₂, h.2.2⟩⟩

/-- A braided functor has at most one structure `CGP.Bridge.RibbonTransfer`: the isomorphisms from
the image of a dual to the dual of the image are determined by the pairings. -/
theorem subsingleton_ribbonTransfer : Subsingleton (CGP.Bridge.RibbonTransfer Φ) := by
  refine ⟨fun D D' => ?_⟩
  have h : D.dual = D'.dual := funext fun X => Iso.ext <| by
    have h₁ := (D.map_evaluation X).symm.trans (D'.map_evaluation X)
    rw [cancel_epi] at h₁
    have h₂ := congrArg (tensorRightHomEquiv _ (Φ.obj X) (Φ.obj X)ᘁ _) h₁
    rwa [tensorRightHomEquiv_whiskerRight_comp_evaluation,
      tensorRightHomEquiv_whiskerRight_comp_evaluation, cancel_mono] at h₂
  cases D
  cases D'
  cases h
  rfl

end Published3.Links
