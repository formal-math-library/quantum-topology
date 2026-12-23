/-
The orders of the intervals and of the boxes of the line are localizations.
-/
import Canon.Lemmas.InfinityCat.CatTransfer.LocalizationUlift
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.ChainLocalization
import Canon.Lemmas.FurtherNotions.LineAlgebras.IntervalOrders
import Canon.Lemmas.FurtherNotions.LineAlgebras.NestedIntervals

/-!
# The orders of intervals and boxes are localizations

The associative ∞-operad is the localization of the nerve of the families of intervals of the line
at the inclusions of every interval in an interval, and of that of the families of boxes.

## Main results

* `FurtherNotions.LineAlgebras.isLocalizationAt_intervalsOrders`
* `FurtherNotions.LineAlgebras.isLocalizationAt_boxesOrders`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat FactorizationHomology FurtherNotions.GluedExcision

noncomputable section

namespace FurtherNotions.LineAlgebras

/-- A morphism of families of intervals is determined by the order of the intervals. -/
instance : orders.Faithful where
  map_injective {X Y _ _} h := Subtype.ext (funext fun i => congrArg
    (fun φ : Ass.Hom X.card Y.card => φ.toFinPointed.hom.toFun (some i)) h)

/-- A morphism of families of boxes is determined by the order of the boxes. -/
instance : boxOrders.Faithful where
  map_injective {U V _ _} h := BoxTuple.hom_ext (funext fun i => congrArg
    (fun φ : Ass.Hom U.card V.card => φ.toFinPointed.hom.toFun (some i)) h)

/-- **The order of the intervals is a localization** at the morphisms that keep their number and
their order. -/
theorem isLocalizationAt_intervalsOrders :
    IsLocalizationAt (fun e : intervalFamilies.{u} _⦋1⦌ => nerveEdges (vertical orders) e.down)
      intervalsOrders :=
  CatTransfer.isLocalizationAt_uliftMap
    (isLocalizationAt_nerveMap_of_chainLift isContractible_nerve_chainLift_orders)

/-- **The order of the boxes is a localization** at the morphisms that keep their number and their
order. -/
theorem isLocalizationAt_boxesOrders :
    IsLocalizationAt (fun e : (boxTuples.{u} 1) _⦋1⦌ => nerveEdges (vertical boxOrders) e.down)
      boxesOrders :=
  CatTransfer.isLocalizationAt_uliftMap
    (isLocalizationAt_nerveMap_of_chainLift isContractible_nerve_chainLift_boxOrders)

end FurtherNotions.LineAlgebras

end
