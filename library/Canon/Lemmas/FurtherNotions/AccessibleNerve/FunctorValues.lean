import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.DiscreteValuedFunctors
import Canon.Lemmas.FurtherNotions.AccessibleNerve.DiscreteColimits
import Canon.Lemmas.SatakeTheory.IndCompletion.CardinalFunctors
import Canon.Lemmas.SatakeTheory.IndCompletion.CardinalNerve

/-!
# Filtered colimits of functors to sets, as functors to spaces

## Main results

* `FurtherNotions.AccessibleNerve.valueDiscrete_comp_evalAt`: the values of a functor to sets as one to
  spaces.
* `FurtherNotions.AccessibleNerve.isCardinalContinuous_comp_valueDiscrete`: filtered colimits.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open SatakeTheory SatakeTheory.IndCompletion

noncomputable section

namespace FurtherNotions.AccessibleNerve

variable {A : Type} [Category.{u} A]

/-- The vertex of an object in the nerve of a small category. -/
abbrev smallVertex (a : A) : (FunctorNerve.smallNerve.{u} A) _⦋0⦌ :=
  nerveEquiv.symm ((AsSmall.up (C := A)).obj a)

/-- Every vertex of the nerve is that of an object. -/
theorem exists_smallVertex_eq (k : (FunctorNerve.smallNerve.{u} A) _⦋0⦌) :
    ∃ a, smallVertex a = k :=
  ⟨AsSmall.down.obj (nerveEquiv k), nerveEquiv.symm_apply_apply k⟩

/-- The value at an object of the functors to spaces of functors to sets. -/
theorem valueDiscrete_comp_evalAt (a : A) :
    InfinityCat.valueDiscrete A ≫ SSet.evalAt infinityCategoryOfSpaces.{u} (smallVertex a) =
      nerveMap ((evaluation A (Type u)).obj a) ≫ discreteMap := by
  rw [comp_evalAt, InfinityCat.valueDiscrete, MonoidalClosed.uncurry_natural_right,
    FunctorNerve.ofFunctorNerve, MonoidalClosed.uncurry_curry, ← Category.assoc]
  refine congrArg (· ≫ discreteMap) ?_
  ext n x
  let y : ComposableArrows (A ⥤ Type u) n.unop.len := x
  refine CategoryTheory.Functor.hext (fun i ↦ rfl) fun i j f ↦ heq_of_eq ?_
  exact (congrArg ((y.map f).app a ≫ ·) ((y.obj j).map_id a)).trans (Category.comp_id _)

/-- Functors to sets whose values preserve small `κ`-filtered colimits preserve them as functors to
spaces. -/
theorem isCardinalContinuous_comp_valueDiscrete {κ : Cardinal.{0}} [hκ : Fact κ.IsRegular]
    {C : Type 1} [Category.{0} C] {A : Type} [Category.{0} A] (F : C ⥤ A ⥤ Type)
    (hF : ∀ a, (F ⋙ (evaluation A Type).obj a).IsCardinalAccessible κ) :
    IsCardinalContinuous κ (nerveMap F ≫ InfinityCat.valueDiscrete A) := by
  have := quasicategory_infinityCategoryOfSpaces.{0}
  have : Quasicategory ((ihom (FunctorNerve.smallNerve.{0} A)).obj infinityCategoryOfSpaces.{0}) :=
    inferInstance
  refine isCardinalContinuous_iff.2 fun K hK hf h x hx ↦ isColimitCocone_of_evalAt ?_ fun k ↦ ?_
  · rw [← Category.assoc, hx.1, const_comp]
  · obtain ⟨a, rfl⟩ := exists_smallVertex_eq k
    have := hF a
    have e : (nerveMap F ≫ InfinityCat.valueDiscrete A) ≫ SSet.evalAt _ (smallVertex a) =
        nerveMap (F ⋙ (evaluation A Type).obj a) ≫ discreteMap :=
      (Category.assoc _ _ _).trans (congrArg (nerveMap F ≫ ·) (valueDiscrete_comp_evalAt a))
    have key := isCardinalContinuous_iff.1 (isCardinalContinuous_discreteMap hκ.out.aleph0_le)
      K hK hf _ _ (isCardinalContinuous_iff.1
        (isCardinalContinuous_nerveMap (κ := κ) (F ⋙ (evaluation A Type).obj a)) K hK hf h x hx)
    have e' := congrArg (fun φ : nerve C ⟶ infinityCategoryOfSpaces ↦ φ.app (op ⦋0⦌) x) e
    rw [Category.assoc, ← e, ← Category.assoc] at key
    exact (congrArg (InfinityCat.IsColimitCocone _) e').mpr key

end FurtherNotions.AccessibleNerve

end
