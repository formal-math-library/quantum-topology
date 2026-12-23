import Canon.Lemmas.InfinityCat.ColimitTwoCocycles
import Canon.Lemmas.InfinityCat.Transport.TrivialFibrationPresentable
import Canon.Lemmas.InfinityCat.ZeroStableCategory

/-!
# A presentable infinity-category that is no category

The simplicial set of `2`-cochains has one vertex, one edge and two triangles.  It is contractible,
hence a presentable infinity-category, but the nerve of no category.

## Main results

* `FurtherTheory.isPresentable_twoCochains`: it is presentable.
* `FurtherTheory.isEmpty_nerve_iso_twoCochains`: it is no nerve.
-/

universe w

open CategoryTheory CartesianMonoidalCategory Simplicial Opposite SSet HigherCat InfinityCat

namespace FurtherTheory

/-- The `2`-cochains are contractible, so they are a presentable infinity-category. -/
theorem isPresentable_twoCochains :
    haveI := quasicategory_twoCochains
    InfinityCat.IsPresentable.{w} twoCochains := by
  have := quasicategory_twoCochains
  refine (isPresentable_iff_of_trivialFibration
    (π := ZeroCategory.isTerminalPoint.from _) fun A B i hi => ?_).2 ZeroCategory.isPresentable
  have := trivialFibrations_toUnit_twoCochains i hi
  refine ⟨fun {f g} _ => ?_⟩
  have sq : CommSq f i (toUnit _) (toUnit B) := ⟨toUnit_unique _ _⟩
  exact ⟨⟨⟨sq.lift, sq.fac_left, ZeroCategory.isTerminalPoint.hom_ext _ _⟩⟩⟩

/-- The two triangles of the `2`-cochains have the same edges, so these are the nerve of no
category. -/
theorem isEmpty_nerve_iso_twoCochains (C : Type) [SmallCategory C] :
    IsEmpty (nerve C ≅ twoCochains) := ⟨fun e => by
  have := subsingleton_twoCochains 1 one_lt_two
  have : Subsingleton ((nerve C) _⦋1⦌) := (e.app (op ⦋1⦌)).toEquiv.subsingleton
  exact twoCochains.zero_ne_top ((e.app (op ⦋2⦌)).toEquiv.symm.injective
    ((IsStrictSegal.segal (X := nerve C) 2).1 (Path.ext' fun _ => Subsingleton.elim _ _)))⟩

end FurtherTheory
