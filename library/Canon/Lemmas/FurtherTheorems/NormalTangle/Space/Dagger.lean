/-
Adjoints in the presented ribbon category and mirror images of framed tangles.
-/
import Canon.CategoryTheory.Dagger.Monoidal
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Mirror
import Canon.Lemmas.Tangle.Ribbon.FTTwist
import Canon.Lemmas.Tangle.Ribbon.Generation

/-!
# Adjoints and mirror images in space

## Main statements

* `FurtherTheorems.FramedCurves.areMirrored_dagger`: the adjoint of a morphism of the presented ribbon
  category stands for the mirror images of the tangles of the morphism.
-/

open Set CategoryTheory MonoidalCategory TangleB TangleB.FT TangleB.RibbonCat

namespace FurtherTheorems.FramedCurves

variable [DaggerCategory RibbonCat]

private theorem areMirrored_of_dagger_eq {v w : RibbonCat} {g : FramedHom v w} {g' : FramedHom w v}
    (h : AreMirrored g g') {e : v ⟶ w} {e' : w ⟶ v} (he : classFunctor.map e = g)
    (he' : classFunctor.map e' = g') (hd : e† = e') (f : v ⟶ w) (hf : classFunctor.map f = g) :
    AreMirrored g (classFunctor.map f†) := by
  obtain rfl : f = e := classFunctor_map_injective (hf.trans he.symm)
  rwa [hd, he']

/-- **Adjoints are mirror images**, when this is so for cups and crossings. -/
theorem areMirrored_dagger [IsDaggerMonoidal RibbonCat]
    (hc : ∀ s, (RibbonCat.cup s)† = RibbonCat.cap' s)
    (hX : ∀ s t, (X s t).hom† = (X s t).inv) {v w : RibbonCat} (f : v ⟶ w) :
    AreMirrored (classFunctor.map f) (classFunctor.map f†) := by
  suffices h : ∀ {v w : List Bool} {g : FramedHom v w}, FramedHom.IsGenerated g →
      ∀ f : ofList v ⟶ ofList w, classFunctor.map f = g → AreMirrored g (classFunctor.map f†) from
    h (FramedHom.isGenerated (classFunctor.map f)) f rfl
  have hX' : ∀ s t, (X s t).inv† = (X s t).hom := fun s t => by
    rw [← hX, DaggerCategory.dagger_dagger]
  have hc' : ∀ s, (RibbonCat.cap s)† = RibbonCat.cup' s
    | true => (congrArg (·†) (hc false)).symm.trans (DaggerCategory.dagger_dagger _)
    | false => (congrArg (·†) (hc true)).symm.trans (DaggerCategory.dagger_dagger _)
  intro v w g hg
  induction hg with
  | strands v =>
    exact areMirrored_of_dagger_eq (.strands v) (classFunctor.map_id (ofList v))
      (classFunctor.map_id (ofList v)) (DaggerCategory.dagger_id _)
  | crossing p s t =>
    cases p
    · exact areMirrored_of_dagger_eq (.crossing false s t) (e := (X t s).inv) (e' := (X t s).hom)
        (FramedHom.stacking.eval_cross false s t)
        (FramedHom.stacking.eval_cross true t s) (hX' t s)
    · exact areMirrored_of_dagger_eq (.crossing true s t) (e := (X s t).hom) (e' := (X s t).inv)
        (FramedHom.stacking.eval_cross true s t)
        (FramedHom.stacking.eval_cross false t s) (hX s t)
  | cup s =>
    exact areMirrored_of_dagger_eq (.cup s) (classFunctor_map_cup s) (classFunctor_map_cap' s)
      (hc s)
  | cap s =>
    exact areMirrored_of_dagger_eq (AreMirrored.cup' s).symm (classFunctor_map_cap s)
      (classFunctor_map_cup' s) (hc' s)
  | @comp u v w g h hg hh ihg ihh =>
    intro f hf
    have hg' := ihg (wordHom (v := ofList u) (w := ofList v) g) (classFunctor_map_wordHom _)
    have hh' := ihh (wordHom (v := ofList v) (w := ofList w) h) (classFunctor_map_wordHom _)
    refine areMirrored_of_dagger_eq (hg'.comp hh') (e := wordHom (v := ofList u) (w := ofList v) g ≫
      wordHom (v := ofList v) (w := ofList w) h) ?_ ?_ (DaggerCategory.dagger_comp _ _) f hf
    · refine (classFunctor.map_comp _ _).trans ?_
      erw [classFunctor_map_wordHom, classFunctor_map_wordHom]
      rfl
    · exact classFunctor.map_comp _ _
  | @tensor u v w z g h hg hh ihg ihh =>
    intro f hf
    have hg' := ihg (wordHom (v := ofList u) (w := ofList v) g) (classFunctor_map_wordHom _)
    have hh' := ihh (wordHom (v := ofList w) (w := ofList z) h) (classFunctor_map_wordHom _)
    refine areMirrored_of_dagger_eq (hg'.tensor hh')
      (e := wordHom (v := ofList u) (w := ofList v) g ⊗ₘ
      wordHom (v := ofList w) (w := ofList z) h) ?_ ?_ (IsDaggerMonoidal.dagger_tensorHom _ _) f hf
    · refine (classFunctor_map_tensorHom _ _).trans ?_
      erw [classFunctor_map_wordHom, classFunctor_map_wordHom]
      rfl
    · exact classFunctor_map_tensorHom _ _

end FurtherTheorems.FramedCurves
