import Canon.Lemmas.TensorCat.UnitFactor.SimpleUnit

/-!
# The factor of a simple unit object

The factors of a monoidal category are the simple subobjects of its unit object, the elements of
`TensorCat.UnitFactor`. If the unit object is simple, then `TensorCat.UnitFactor.uniqueOfSimpleUnit`
singles out one of them. This factor is the whole unit object, and there are no others.

## Main results

* `Published.Links.UnitFactor.subobject_default`: the factor is the whole unit object.
* `Published.Links.UnitFactor.eq_default`: every factor is this one.
-/

open CategoryTheory Limits MonoidalCategory
open TensorCat.UnitFactor (uniqueOfSimpleUnit)

namespace Published.Links.UnitFactor

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [MonoidalCategory C] [Simple (𝟙_ C)]

/-- For a simple unit object, the factor of `TensorCat.UnitFactor.uniqueOfSimpleUnit` is the whole
unit object. -/
theorem subobject_default : (uniqueOfSimpleUnit (C := C)).default.subobject = ⊤ :=
  Subobject.mk_eq_top_of_isIso _

/-- **A simple unit object has one factor**: every element of `TensorCat.UnitFactor` is the factor
of `TensorCat.UnitFactor.uniqueOfSimpleUnit`. -/
theorem eq_default (s : TensorCat.UnitFactor C) : s = (uniqueOfSimpleUnit (C := C)).default :=
  uniqueOfSimpleUnit.uniq s

end Published.Links.UnitFactor
