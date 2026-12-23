/-
The category of types with a filter, and the functor of germs of functions.
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.Order.Filter.Germ.Basic

/-!
# Filtered types

A filtered type is a type with a filter.  The maps are the germs, along the filter of the source, of
functions that tend to the filter of the target.  The germs of functions with values in an abelian
group are a contravariant functor.

## Main definitions

* `FurtherNotions.WeightFiltration.FilteredType`
* `FurtherNotions.WeightFiltration.FilteredType.ofFun`: the map of a function.
* `FurtherNotions.WeightFiltration.FilteredType.germs`: the functor of germs.
-/

open CategoryTheory Filter Opposite

namespace FurtherNotions.WeightFiltration

/-- A type with a filter. -/
structure FilteredType : Type 1 where
  /-- The type. -/
  carrier : Type
  /-- The filter. -/
  filter : Filter carrier

namespace FilteredType

/-- The category of filtered types. -/
instance : Category FilteredType where
  Hom X Y := {f : Germ X.filter Y.carrier // f.Tendsto Y.filter}
  id X := ⟨(id : X.carrier → X.carrier), tendsto_id⟩
  comp {X Y Z} f g := ⟨g.1.compTendsto' f.1 f.2, by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    induction f using Germ.inductionOn
    induction g using Germ.inductionOn
    exact Tendsto.comp (Germ.coe_tendsto.1 hg) (Germ.coe_tendsto.1 hf)⟩
  id_comp f := by
    obtain ⟨f, hf⟩ := f
    induction f using Germ.inductionOn
    rfl
  comp_id f := by
    obtain ⟨f, hf⟩ := f
    induction f using Germ.inductionOn
    rfl
  assoc f g h := by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    obtain ⟨h, hh⟩ := h
    induction f using Germ.inductionOn
    induction g using Germ.inductionOn
    induction h using Germ.inductionOn
    rfl

variable {X Y Z : FilteredType}

/-- The map of a function that tends to the filter of the target. -/
def ofFun (f : X.carrier → Y.carrier) (hf : Tendsto f X.filter Y.filter) : X ⟶ Y :=
  ⟨f, hf⟩

/-- Every map comes from a function. -/
theorem exists_ofFun (f : X ⟶ Y) :
    ∃ (g : X.carrier → Y.carrier) (hg : Tendsto g X.filter Y.filter), ofFun g hg = f := by
  obtain ⟨f, hf⟩ := f
  induction f using Germ.inductionOn with | _ f => exact ⟨f, hf, rfl⟩

/-- Two functions give the same map if and only if they agree along the filter. -/
theorem ofFun_eq_iff {f g : X.carrier → Y.carrier} {hf : Tendsto f X.filter Y.filter}
    {hg : Tendsto g X.filter Y.filter} : ofFun f hf = ofFun g hg ↔ f =ᶠ[X.filter] g :=
  Subtype.ext_iff.trans Germ.coe_eq

/-- The map of a composite of functions. -/
theorem ofFun_comp (f : X.carrier → Y.carrier) (hf : Tendsto f X.filter Y.filter)
    (g : Y.carrier → Z.carrier) (hg : Tendsto g Y.filter Z.filter) :
    ofFun f hf ≫ ofFun g hg = ofFun (g ∘ f) (hg.comp hf) := rfl

/-- Germs are pulled back along a composite in two steps. -/
theorem compTendsto'_comp {A : Type} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Germ Z.filter A) :
    h.compTendsto' (f ≫ g).1 (f ≫ g).2 = (h.compTendsto' g.1 g.2).compTendsto' f.1 f.2 := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  induction f using Germ.inductionOn
  induction g using Germ.inductionOn
  induction h using Germ.inductionOn
  rfl

/-- The germs of functions with values in an abelian group, as a contravariant functor. -/
def germs (A : Type) [AddCommGroup A] : FilteredTypeᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj X := AddCommGrpCat.of (Germ X.unop.filter A)
  map f := AddCommGrpCat.ofHom
    { toFun := fun g => g.compTendsto' f.unop.1 f.unop.2
      map_zero' := Germ.const_compTendsto' _ _
      map_add' := fun g h => by
        obtain ⟨f, hf⟩ := f.unop
        induction f using Germ.inductionOn
        induction g using Germ.inductionOn
        induction h using Germ.inductionOn
        rfl }
  map_id X := by
    ext g
    induction g using Germ.inductionOn
    rfl
  map_comp f g := by
    ext h
    exact compTendsto'_comp g.unop f.unop h

end FilteredType

end FurtherNotions.WeightFiltration
