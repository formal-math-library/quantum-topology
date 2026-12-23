import Canon.Bridge.Proofs.Export.Higher.RelativeNerveFibration.Comparison
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RelativeNerve
import Canon.Published3.InfinityCat.RelativeNerve
import Mathlib.CategoryTheory.Category.ULift

/-!
# Sections of relative nerves as maps to the official relative nerve

For a diagram `F` of simplicial sets on `I` and a map `p : X ⟶ nerve I`, a `Canon.NerveSection p F`
attaches to each simplex of `X` a simplex of `F` at the last object of the chain under it.  This is
the same as a map over the nerve from `X` to the official relative nerve `Export.relativeNerve`: the
simplex attached is the official last value.  The official relative nerve has the index category in
the universe of the values, so `I` and `X` are lifted there.

## Main definitions

* `Published3.Links.NerveSection.smallDiagram`, `liftedChains`: the diagram and the map `p` after
  the change of universe.
* `Published3.Links.NerveSection.mapEquiv`: sections are maps to the official relative nerve.

## Main result

* `Published3.Links.NerveSection.lastValue_mapEquiv`
-/

noncomputable section

open CategoryTheory Opposite Simplicial

universe u

namespace Published3.Links.NerveSection

open Canon.RelativeNerve (Simplex)

variable {I : Type} [SmallCategory I] {X : SSet.{0}}

/-- A diagram on `I`, as one on the copy of `I` in the universe of its values. -/
abbrev smallDiagram (F : I ⥤ SSet.{u}) : AsSmall.{u} I ⥤ SSet.{u} := AsSmall.down ⋙ F

/-- A map to the nerve of `I`, in the universe `u`. -/
def liftedChains (p : X ⟶ nerve I) :
    SSet.uliftFunctor.{u, 0}.obj X ⟶ nerve (AsSmall.{u} I) where
  app _ := ↾fun x ↦ Canon.NerveSection.chain p x.down ⋙ AsSmall.up
  naturality _ m' g := ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (fun c : ComposableArrows I m'.unop.len ↦ c ⋙ AsSmall.up)
      (NatTrans.naturality_apply p g x.down)

variable (F : I ⥤ SSet.{u})

/-- The relative nerves before and after the change of universe. -/
def smallIso : Canon.relativeNerve F ≅ Canon.relativeNerve (smallDiagram F) where
  hom :=
    { app := fun m ↦ ↾fun s : Simplex F m.unop.len ↦
        (⟨s.base ⋙ AsSmall.up, s.fibre, s.compat⟩ : Simplex (smallDiagram F) m.unop.len) }
  inv :=
    { app := fun m ↦ ↾fun s : Simplex (smallDiagram F) m.unop.len ↦
        (⟨s.base ⋙ AsSmall.down, s.fibre, s.compat⟩ : Simplex F m.unop.len) }

variable {F} {p : X ⟶ nerve I}

/-- **Sections are maps to the relative nerve.** A section over `p` is a map to the official
relative nerve of the diagram over `p`. -/
def mapEquiv : Canon.NerveSection p F ≃
    {σ : SSet.uliftFunctor.{u, 0}.obj X ⟶ Export.relativeNerve (smallDiagram F) //
      σ ≫ Export.relativeNerve.proj (smallDiagram F) = liftedChains p} :=
  Canon.RelativeNerve.sectionEquiv.trans <|
    (smallIso F ≪≫ Export.RelativeNerve.comparison (smallDiagram F)).homToEquiv.subtypeEquiv
      fun σ ↦ by
        constructor
        · intro h
          refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
          exact congrArg (· ⋙ AsSmall.up) (h m x)
        · intro h m x
          exact congrArg (· ⋙ AsSmall.down) (ConcreteCategory.congr_hom (NatTrans.congr_app h m) x)

/-- The simplex that a section attaches to a simplex of `X` is the last value of the simplex of the
relative nerve. -/
theorem lastValue_mapEquiv (s : Canon.NerveSection p F) {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    relativeNerve.lastValue ((mapEquiv s).1.app m ⟨x⟩) = s.app x := by
  have hx : X.map (Canon.RelativeNerve.initialSegment (Fin.last m.unop.len)).op x = x :=
    X.map_id_apply _ x
  refine (Export.RelativeNerve.faceValue_initialSegment (F := F)
    (Canon.RelativeNerve.ofSectionApp s x) (Fin.last m.unop.len)).trans ?_
  refine (Canon.RelativeNerve.transport_app s hx _ rfl).trans ?_
  simp

end Published3.Links.NerveSection
