/-
The category of framed tangles in space.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Diagrams
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Homs
import Canon.FurtherTheorems.NormalTangle.Representatives

/-!
# The category of framed tangles in space

Isotopy classes of framed tangles in space are the morphisms of the presented ribbon category.

## Main definitions

* `FurtherTheorems.FramedCurves.spaceModel`
-/

open Set CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat

noncomputable section

namespace FurtherTheorems.FramedCurves

/-- **The category of framed tangles in space.** -/
def spaceModel : TangleModel space :=
  Supplements.TangleModel.ofHoms (Equiv.refl (List Bool)) (fun M => toHom M)
    (homOf_eq_iff := fun _ _ => toHom_eq_toHom_iff)
    (exists_isStack := exists_isStack_toHom)
    (signs_tensorUnit := rfl)
    (signs_tensorObj := fun _ _ => rfl)
    (signs_dual := fun _ => Autonomous.WordCat.leftDual_as _)
    (exists_isBeside := exists_isBeside_toHom)
    (exists_isMirror := exists_isMirror_toHom dagger_cup fun _ _ => rfl)
    (exists_associator := fun X Y Z => by
      rw [associator_hom_eq]
      exact exists_isUpright_toHom _)
    (exists_leftUnitor := fun X => by
      rw [leftUnitor_hom_eq]
      exact exists_isUpright_toHom rfl)
    (exists_rightUnitor := fun X => by
      rw [rightUnitor_hom_eq]
      exact exists_isUpright_toHom _)
    (exists_isCup := fun X hX => by
      obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 hX
      exact exists_isCup_toHom s)
    (exists_isCrossing := fun _ X Y hX hY => by
      obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 hX
      obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hY
      obtain ⟨M, hM, h⟩ := exists_isCrossing_toHom s t
      exact ⟨M, hM.trans (congrArg Iso.hom (braiding_pt_pt s t)).symm, h⟩)

/-- The morphism that a tangle stands for. -/
theorem spaceModel_homOf {X Y : space}
    (M : FramedCurves 1 (spaceModel.signs X) (spaceModel.signs Y)) :
    spaceModel.homOf M = toHom M :=
  Supplements.TangleModel.homOf_ofHoms (M := M)
    (exists_isMirror := exists_isMirror_toHom dagger_cup fun _ _ => rfl) ..

end FurtherTheorems.FramedCurves
