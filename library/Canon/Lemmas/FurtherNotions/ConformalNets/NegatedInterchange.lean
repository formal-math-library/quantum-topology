/-
The cells of nets in categories with one of the interchange cells negated.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Transformations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.NegatedUnit
import Canon.FieldTheoryResults.Dicategory.Forget

/-!
# Cells of nets with a negated interchange cell

Multiplication by `-1` is natural and lies over identities of defects, so the right expansion, the
dewhiskers, the switch and the associators of two right or of two left whiskers of the cells of nets
in categories can each be negated without losing naturality or their boundaries.

## Main definitions

* `FurtherNotions.ConformalNets.negExpansion`: the cells with negated right expansion.
* `FurtherNotions.ConformalNets.negRightDewhisker`: the cells with negated right dewhisker.
* `FurtherNotions.ConformalNets.negLeftDewhisker`: the cells with negated left dewhisker.
* `FurtherNotions.ConformalNets.negSwitch`: the cells with negated switch.
* `FurtherNotions.ConformalNets.negRightAssociator`: the cells with negated associator of two right
  whiskers.
* `FurtherNotions.ConformalNets.negLeftAssociator`: the cells with negated associator of two left
  whiskers.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra FieldTheoryResults.ConformalNets
open FieldTheoryResults (IsEqToHom IsEqUpTo Dicategory)
open FieldTheoryResults.ConcreteTwoCategory (cat)
open FieldTheoryResults.ConformalNets.SectorObj (upperFunctor lowerFunctor)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- An isomorphism of sectors with the opposite operator. -/
abbrev negatedIso {X Y : SectorObj} (i : X ≅ Y) : X ≅ Y :=
  i ≪≫ negation.app Y

/-- A negated isomorphism lies over the same isomorphism of upper defects. -/
theorem upper_negatedIso {X Y : SectorObj} (i : X ≅ Y) :
    upperFunctor.map (negatedIso i).hom = upperFunctor.map i.hom :=
  (congrArg upperFunctor.map (comp_negation i.hom)).trans rfl

/-- A negated isomorphism lies over the same isomorphism of lower defects. -/
theorem lower_negatedIso {X Y : SectorObj} (i : X ≅ Y) :
    lowerFunctor.map (negatedIso i).hom = lowerFunctor.map i.hom :=
  (congrArg lowerFunctor.map (comp_negation i.hom)).trans rfl

variable (C : LawfulChoices)

/-- The cells of nets in categories with the right vertical identity expansion negated. -/
abbrev negExpansion : Dicategory.Transformations cat.{1, 0} :=
  let T := C.transformations.forget
  { T with
    expandR := fun D E e => negatedIso (T.expandR D E e)
    expandR_source := fun D E e =>
      (congrArg IsEqToHom (upper_negatedIso _)).mpr (T.expandR_source D E e)
    expandR_target := fun D E e =>
      (congrArg IsEqToHom (lower_negatedIso _)).mpr (T.expandR_target D E e)
    expandR_isTwoIso := T.expandR_isTwoIso.trans_app negation trivial }

/-- The cells of nets in categories with the right dewhisker negated. -/
abbrev negRightDewhisker : Dicategory.Transformations cat.{1, 0} :=
  let T := C.transformations.forget
  { T with
    dewhiskerR := fun h k E e eE => negatedIso (T.dewhiskerR h k E e eE)
    dewhiskerR_source := fun h k E e eE =>
      (congrArg IsEqToHom (upper_negatedIso _)).mpr (T.dewhiskerR_source h k E e eE)
    dewhiskerR_target := fun h k E e eE =>
      (congrArg IsEqToHom (lower_negatedIso _)).mpr (T.dewhiskerR_target h k E e eE)
    dewhiskerR_isTwoIso := T.dewhiskerR_isTwoIso.trans_app negation trivial }

/-- The cells of nets in categories with the left dewhisker negated. -/
abbrev negLeftDewhisker : Dicategory.Transformations cat.{1, 0} :=
  let T := C.transformations.forget
  { T with
    dewhiskerL := fun D h k e eD => negatedIso (T.dewhiskerL D h k e eD)
    dewhiskerL_source := fun D h k e eD =>
      (congrArg IsEqToHom (upper_negatedIso _)).mpr (T.dewhiskerL_source D h k e eD)
    dewhiskerL_target := fun D h k e eD =>
      (congrArg IsEqToHom (lower_negatedIso _)).mpr (T.dewhiskerL_target D h k e eD)
    dewhiskerL_isTwoIso := T.dewhiskerL_isTwoIso.trans_app negation trivial }

/-- The cells of nets in categories with the switch negated. -/
abbrev negSwitch : Dicategory.Transformations cat.{1, 0} :=
  let T := C.transformations.forget
  { T with
    switch := fun h k e => negatedIso (T.switch h k e)
    switch_source := fun h k e =>
      (congrArg IsEqToHom (upper_negatedIso _)).mpr (T.switch_source h k e)
    switch_target := fun h k e =>
      (congrArg IsEqToHom (lower_negatedIso _)).mpr (T.switch_target h k e)
    switch_isTwoIso := T.switch_isTwoIso.trans_app negation trivial }

/-- The cells of nets in categories with the associator of two right whiskers negated. -/
abbrev negRightAssociator : Dicategory.Transformations cat.{1, 0} :=
  let T := C.transformations.forget
  { T with
    whiskerAssocR := fun h E F e e' => negatedIso (T.whiskerAssocR h E F e e')
    whiskerAssocR_source := fun h E F e e' =>
      (congrArg (IsEqUpTo · _) (upper_negatedIso _)).mpr (T.whiskerAssocR_source h E F e e')
    whiskerAssocR_target := fun h E F e e' =>
      (congrArg (IsEqUpTo · _) (lower_negatedIso _)).mpr (T.whiskerAssocR_target h E F e e')
    whiskerAssocR_isTwoIso := T.whiskerAssocR_isTwoIso.trans_app negation trivial }

/-- The cells of nets in categories with the associator of two left whiskers negated. -/
abbrev negLeftAssociator : Dicategory.Transformations cat.{1, 0} :=
  let T := C.transformations.forget
  { T with
    whiskerAssocL := fun D E k e e' => negatedIso (T.whiskerAssocL D E k e e')
    whiskerAssocL_source := fun D E k e e' =>
      (congrArg (IsEqUpTo · _) (upper_negatedIso _)).mpr (T.whiskerAssocL_source D E k e e')
    whiskerAssocL_target := fun D E k e e' =>
      (congrArg (IsEqUpTo · _) (lower_negatedIso _)).mpr (T.whiskerAssocL_target D E k e e')
    whiskerAssocL_isTwoIso := T.whiskerAssocL_isTwoIso.trans_app negation trivial }

end FurtherNotions.ConformalNets

end
