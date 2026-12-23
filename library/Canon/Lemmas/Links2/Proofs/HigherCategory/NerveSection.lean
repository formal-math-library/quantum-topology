/-
Sections of a relative nerve as maps into the official relative nerve.
-/
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveCoCartesian
import Canon.Lemmas.Links2.Proofs.HigherCategory.RelativeNerve
import Canon.Other.Proofs.HigherCategory.Quasicategory.Section
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RelativeNerve
import Mathlib.CategoryTheory.Category.ULift

/-!
# Sections of relative nerves

The proofs record a map from a simplicial set `X` to the relative nerve of a diagram `F` over
`p : X ⟶ nerve I` by its values at the last vertices, as `s : Canon.NerveSection p F`.  Such data
are the same as maps over the nerve into the official relative nerve `Export.relativeNerve`.  The
official one belongs to diagrams on small categories of the universe of their values, so `I` is
replaced by `AsSmall I`.

## Main definitions

* `Published2.Links.HigherCategory.sectionMap`: the map of a section.

## Main results

* `Published2.Links.HigherCategory.sectionMap_proj`: it lies over the nerve.
* `Published2.Links.HigherCategory.sectionMap_injective`, `exists_sectionMap_eq`: every map over the
  nerve is the map of exactly one section.
* `Published2.Links.HigherCategory.isCoCartesianEdge_sectionMap_iff`: its official coCartesian
  edges.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace Published2.Links.HigherCategory

open Canon (NerveSection)

variable {I : Type} [SmallCategory I]

/-- A diagram on `I` as a diagram on the same category in a larger universe. -/
abbrev smallDiagram (F : I ⥤ SSet.{u}) : AsSmall.{u} I ⥤ SSet.{u} := AsSmall.down ⋙ F

variable (I) in
/-- The nerve of `I` in a larger universe is the nerve of the same category there. -/
def smallNerveIso : SSet.uliftFunctor.{u, 0}.obj (nerve I) ≅ nerve (AsSmall.{u} I) where
  hom :=
    { app := fun _ => ↾fun c => c.down ⋙ AsSmall.up
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun c => ⟨c ⋙ AsSmall.down⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The relative nerve of a diagram in the sense of the proofs is the official relative nerve of the
same diagram on the category in a larger universe. -/
def smallRelativeNerveIso (F : I ⥤ SSet.{u}) :
    Canon.relativeNerve F ≅ Export.relativeNerve (smallDiagram F) :=
  (NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun s =>
        { base := s.base ⋙ AsSmall.up
          fibre := s.fibre
          compat := s.compat }
      invFun := fun s =>
        { base := s.base ⋙ AsSmall.down
          fibre := s.fibre
          compat := s.compat }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => rfl :
    Canon.relativeNerve F ≅ Canon.relativeNerve (smallDiagram F)) ≪≫ relativeNerveIso _

variable {X : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- The map into the official relative nerve given by a section. -/
def sectionMap (s : NerveSection p F) :
    SSet.uliftFunctor.{u, 0}.obj X ⟶ Export.relativeNerve (smallDiagram F) :=
  (Canon.RelativeNerve.sectionEquiv s).1 ≫ (smallRelativeNerveIso F).hom

/-- The map of a section lies over the nerve. -/
@[reassoc]
theorem sectionMap_proj (s : NerveSection p F) :
    sectionMap s ≫ Export.relativeNerve.proj _ =
      SSet.uliftFunctor.map p ≫ (smallNerveIso I).hom :=
  rfl

/-- **Sections are maps over the nerve.**  A section is determined by its map. -/
theorem sectionMap_injective : Function.Injective (sectionMap (p := p) (F := F)) := fun _ _ h =>
  Canon.RelativeNerve.sectionEquiv.injective
    (Subtype.ext ((cancel_mono (smallRelativeNerveIso F).hom).1 h))

/-- Every map over the nerve into the official relative nerve is the map of a section. -/
theorem exists_sectionMap_eq (g : SSet.uliftFunctor.{u, 0}.obj X ⟶
    Export.relativeNerve (smallDiagram F)) (hg : g ≫ Export.relativeNerve.proj _ =
      SSet.uliftFunctor.map p ≫ (smallNerveIso I).hom) :
    ∃ s : NerveSection p F, sectionMap s = g := by
  refine ⟨Canon.RelativeNerve.sectionEquiv.symm
    ⟨g ≫ (smallRelativeNerveIso F).inv, fun m x => ?_⟩, ?_⟩
  · exact congrArg (fun c : ComposableArrows (AsSmall.{u} I) m.unop.len => c ⋙ AsSmall.down)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hg m) x)
  · rw [sectionMap, Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The map of a restricted section is the composite with the restriction. -/
theorem uliftMap_sectionMap {X' : SSet.{0}} (s : NerveSection p F) (φ : X' ⟶ X) :
    SSet.uliftFunctor.{u, 0}.map φ ≫ sectionMap s = sectionMap (s.pullback φ) := by
  have h : Canon.RelativeNerve.sectionEquiv.symm ⟨SSet.uliftFunctor.{u, 0}.map φ ≫
      (Canon.RelativeNerve.sectionEquiv s).1, fun _ _ => rfl⟩ = s.pullback φ :=
    Canon.NerveSection.ext (funext fun m => funext fun x =>
      congrArg (fun t : NerveSection p F => t.app (φ.app m x))
        (Canon.RelativeNerve.sectionEquiv.symm_apply_apply s))
  exact congrArg (fun σ => σ.1 ≫ (smallRelativeNerveIso F).hom) ((Equiv.symm_apply_eq _).1 h)

open InfinityCat.Monadicity (lastValue)

/-- The last value of a simplex does not depend on the version of the relative nerve. -/
theorem lastValue_smallRelativeNerveIso {m : SimplexCategoryᵒᵖ}
    (t : (Canon.relativeNerve F).obj m) :
    lastValue (show Export.RelativeNerveSimplex (smallDiagram F) m.unop from
      (smallRelativeNerveIso F).hom.app m t) rfl = Canon.RelativeNerve.lastValue t rfl :=
  congrArg ((F.map (𝟙 _)).app m) ((F.obj _).map_id_apply _ _)

/-- The last value of the simplex of the official relative nerve that a section gives is the value
of the section. -/
theorem lastValue_sectionMap (s : NerveSection p F) {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    lastValue (show Export.RelativeNerveSimplex (smallDiagram F) m.unop from
      (sectionMap s).app m ⟨x⟩) rfl = s.app x :=
  (lastValue_smallRelativeNerveIso _).trans (congrArg (fun t : NerveSection p F => t.app x)
    (Canon.RelativeNerve.sectionEquiv.symm_apply_apply s))

/-- An edge of the official relative nerve that a section gives is coCartesian exactly when the
value of the section is an equivalence. -/
theorem isCoCartesianEdge_sectionMap_iff (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (s : NerveSection p F) (e : X _⦋1⦌) :
    InfinityCat.IsCoCartesianEdge (Export.relativeNerve.proj _) ((sectionMap s).app _ ⟨e⟩) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e)) := by
  rw [← lastValue_sectionMap s e]
  have hF' : ∀ i, SSet.Quasicategory ((smallDiagram F).obj i) := fun i => hF (AsSmall.down.obj i)
  exact ⟨fun h => InfinityCat.Monadicity.isInvertibleEdge_lastValue hF' h rfl,
    fun h => InfinityCat.Monadicity.isCoCartesianEdge_proj hF' _ h⟩

variable (X) in
/-- The product of a simplicial set with a simplex in a larger universe. -/
def uliftProdIso (q : SimplexCategory) :
    SSet.uliftFunctor.{u, 0}.obj X ⊗ SSet.stdSimplex.{u}.obj q ≅
      SSet.uliftFunctor.{u, 0}.obj (X ⊗ SSet.stdSimplex.{0}.obj q) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun z => ⟨(z.1.down, SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2))⟩
      invFun := fun z => (⟨z.down.1⟩,
        SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.down.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    fun _ => rfl

end Published2.Links.HigherCategory
