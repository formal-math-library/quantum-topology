import Canon.Lemmas.FurtherNotions.GluedExcision.Models.ChainLocalization
import Canon.Lemmas.FurtherNotions.GluedExcision.NestedGaps

/-!
# The count of gaps is a localization

The nerve of the opposite simplex category is the localization of the nerve of the disc-like open
subsets of `[-1, 1]` that contain both end points, at the inclusions that keep the gaps.

## Main results

* `FurtherNotions.GluedExcision.isLocalizationAt_gapsMap`
-/

universe u

open CategoryTheory Opposite SSet Simplicial
open InfinityCat FactorizationHomology FactorizationHomology.Bridge FurtherTheory

namespace FurtherNotions.GluedExcision

/-- The gaps of a disc-like subset. -/
noncomputable def endsData : EndsDisc.{u} ⥤ ULift.{u + 1} GapData where
  obj U := ⟨EndsDisc.data U⟩
  map a := homOfLE (show ULift.up _ ≤ ULift.up _ from EndsDisc.data_mono a.hom.down.down)

/-- The disc-like subset with given gaps. -/
noncomputable def endsOfData : ULift.{u + 1} GapData ⥤ EndsDisc.{u} where
  obj X := GapData.toDisc X.down
  map {X Y} h := ObjectProperty.homMk ⟨⟨GapData.outside_mono (show X ≤ Y from leOfHom h)⟩⟩

/-- The disc-like subsets that contain both ends are the configurations of their gaps. -/
noncomputable def endsIso : nerve EndsDisc.{u} ≅ nerve (ULift.{u + 1} GapData) where
  hom := { app := fun _ => ↾fun c => (c ⋙ endsData : ComposableArrows _ _) }
  inv := { app := fun _ => ↾fun c => (c ⋙ endsOfData : ComposableArrows _ _) }
  hom_inv_id := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.ext (fun _ => GapData.toDisc_data _) fun _ _ _ => Subsingleton.elim _ _
  inv_hom_id := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.ext (fun _ => congrArg ULift.up (GapData.data_toDisc _))
      fun _ _ _ => Subsingleton.elim _ _

theorem endsData_gapCount :
    endsData.{u} ⋙ gapCount ⋙ ULiftHom.down = IntervalOp.Disc.gaps := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun U V a => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Quiver.Hom.unop_inj (funext fun _ => SimplexCategory.Hom.ext _ _ ?_)
  exact EndsDisc.index_data a.hom.down.down _

theorem endsIso_gapCount : endsIso.{u}.hom ≫ nerveMap gapCount ≫ (nerveLiftIso _).hom =
    IntervalOp.Disc.gapsMap :=
  SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => congrArg
    (fun F => (show ComposableArrows EndsDisc.{u} l.unop.len from c) ⋙ F) endsData_gapCount

/-- **The count of gaps is a localization** at the inclusions that keep the gaps. -/
theorem isLocalizationAt_gapsMap : IsLocalizationAt
    (fun e : (nerve EndsDisc.{u}) _⦋1⦌ => IsVertical gapCount
      (endsData.obj (ComposableArrows.left e)) (endsData.obj (ComposableArrows.right e)))
    IntervalOp.Disc.gapsMap.{u} := by
  rw [← endsIso_gapCount]
  have h := isLocalizationAt_nerveMap_of_chainLift
    (p := gapCount.{u + 1}) isContractible_nerve_chainLift_gapCount
  exact isLocalizationAt_iso_comp (T := nerveEdges (vertical gapCount)) endsIso
    (fun e => vertical_iff_isVertical (endsData.map (ComposableArrows.hom e)))
    (isLocalizationAt_comp_of_isEquivalence h (isEquivalence_of_isIso (nerveLiftIso _).hom))

end FurtherNotions.GluedExcision
