/-
Cells of nets that are right on vacuum sectors only, and cells with negated expansions.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.NegatedInterchange

/-!
# Cells of nets with signs

Morphisms of sectors lie over isomorphisms of defects, so multiplication by `-1` on those sectors
whose two defects are not isomorphic is natural. It does not move vacuum sectors. Hence the right
dewhisker and the switch of the cells of nets in categories can be changed without losing their
boundaries, their naturality or their values on vacuum sectors. Both expansions can be negated, and
still coincide.

## Main definitions

* `FurtherNotions.ConformalNets.unequalSign`: the signs.
* `FurtherNotions.ConformalNets.unequalDewhisker`, `FurtherNotions.ConformalNets.unequalSwitch`: the cells of
  nets with these signs on the right dewhisker and on the switch.
* `FurtherNotions.ConformalNets.negExpansions`: the cells of nets with both expansions negated.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra FieldTheoryResults.ConformalNets
open FieldTheoryResults (IsEqToHom Dicategory)
open FieldTheoryResults.ConcreteTwoCategory (cat)
open FieldTheoryResults.ConformalNets.SectorObj (upperFunctor lowerFunctor)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The two defects of the sector `X` are isomorphic. -/
def HasIsoDefects (X : SectorObj) : Prop :=
  Nonempty (upperFunctor.obj X ≅ lowerFunctor.obj X)

/-- Sectors with a morphism between them both have isomorphic defects, or neither has. -/
theorem hasIsoDefects_iff {X Y : SectorObj} (f : X ⟶ Y) :
    HasIsoDefects X ↔ HasIsoDefects Y := by
  have : IsIso (upperFunctor.map f) := IsGroupoid.all_isIso _
  have : IsIso (lowerFunctor.map f) := IsGroupoid.all_isIso _
  exact ⟨fun ⟨e⟩ => ⟨(asIso (upperFunctor.map f)).symm ≪≫ e ≪≫ asIso (lowerFunctor.map f)⟩,
    fun ⟨e⟩ => ⟨asIso (upperFunctor.map f) ≪≫ e ≪≫ (asIso (lowerFunctor.map f)).symm⟩⟩

open Classical in
/-- **Multiplication by `-1` on the sectors whose defects are not isomorphic.** -/
def unequalSign : 𝟭 SectorObj ≅ 𝟭 SectorObj :=
  NatIso.ofComponents
    (fun X => if HasIsoDefects X then Iso.refl X else negation.app X) fun {X Y} f => by
      by_cases h : HasIsoDefects X
      · rw [if_pos h, if_pos ((hasIsoDefects_iff f).1 h)]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      · rw [if_neg h, if_neg (mt (hasIsoDefects_iff f).2 h)]
        exact negation.hom.naturality f

open Classical in
/-- On a sector between isomorphic defects it is the identity. -/
theorem unequalSign_of_iso {X : SectorObj} (h : HasIsoDefects X) :
    unequalSign.app X = Iso.refl X :=
  Iso.ext (congrArg Iso.hom (if_pos h))

open Classical in
/-- On any other sector it is `-1`. -/
theorem unequalSign_of_not {X : SectorObj} (h : ¬HasIsoDefects X) :
    unequalSign.app X = negation.app X :=
  Iso.ext (congrArg Iso.hom (if_neg h))

/-- An isomorphism with these signs. -/
abbrev signedIso {X Y : SectorObj} (i : X ≅ Y) : X ≅ Y :=
  i ≪≫ unequalSign.app Y

/-- It lies over the same isomorphisms of defects. -/
theorem map_signedIso {X Y : SectorObj} (i : X ≅ Y) :
    upperFunctor.map (signedIso i).hom = upperFunctor.map i.hom ∧
      lowerFunctor.map (signedIso i).hom = lowerFunctor.map i.hom := by
  by_cases h : HasIsoDefects Y
  · rw [signedIso, unequalSign_of_iso h, Iso.trans_refl]
    exact ⟨rfl, rfl⟩
  · rw [signedIso, unequalSign_of_not h]
    exact ⟨(congrArg upperFunctor.map (comp_negation i.hom)).trans rfl,
      (congrArg lowerFunctor.map (comp_negation i.hom)).trans rfl⟩

section Cells

variable (C : LawfulChoices)

/-- The cells of nets in categories with these signs on the right dewhisker. -/
abbrev unequalDewhisker : Dicategory.Transformations cat.{1, 0} :=
  let T := C.transformations.forget
  { T with
    dewhiskerR := fun h k E e eE => signedIso (T.dewhiskerR h k E e eE)
    dewhiskerR_source := fun h k E e eE =>
      (congrArg IsEqToHom (map_signedIso _).1).mpr (T.dewhiskerR_source h k E e eE)
    dewhiskerR_target := fun h k E e eE =>
      (congrArg IsEqToHom (map_signedIso _).2).mpr (T.dewhiskerR_target h k E e eE)
    dewhiskerR_isTwoIso := T.dewhiskerR_isTwoIso.trans_app unequalSign trivial }

/-- The cells of nets in categories with these signs on the switch. -/
abbrev unequalSwitch : Dicategory.Transformations cat.{1, 0} :=
  let T := C.transformations.forget
  { T with
    switch := fun h k e => signedIso (T.switch h k e)
    switch_source := fun h k e =>
      (congrArg IsEqToHom (map_signedIso _).1).mpr (T.switch_source h k e)
    switch_target := fun h k e =>
      (congrArg IsEqToHom (map_signedIso _).2).mpr (T.switch_target h k e)
    switch_isTwoIso := T.switch_isTwoIso.trans_app unequalSign trivial }

/-- The cells of nets in categories with both vertical identity expansions negated. -/
abbrev negExpansions : Dicategory.Transformations cat.{1, 0} :=
  let T := C.transformations.forget
  { negExpansion C with
    expandL := fun D E e => negatedIso (T.expandL D E e)
    expandL_source := fun D E e =>
      (congrArg IsEqToHom (upper_negatedIso _)).mpr (T.expandL_source D E e)
    expandL_target := fun D E e =>
      (congrArg IsEqToHom (lower_negatedIso _)).mpr (T.expandL_target D E e)
    expandL_isTwoIso := T.expandL_isTwoIso.trans_app negation trivial }

end Cells

end FurtherNotions.ConformalNets

end
