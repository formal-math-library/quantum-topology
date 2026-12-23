/-
The sign of the closed components of a bare map as a product.
-/
import Canon.Lemmas.BareCurves.ClosedSigns
import Canon.FurtherProofs.OoguriVafa.BareCount

/-!
# The sign of the closed components of a bare map

## Main results

* `BareCurves.genusSign_eq_finprod`: it is the product of the signs of the closed components.
* `BareCurves.genusSign_eq_one`: it is `1` if there are none.
-/

open FurtherProofs.OoguriVafa SkeinCount

noncomputable section

namespace BareCurves

variable {X : Type} [TopologicalSpace X] {L : Set X} {u : BareMap L}

/-- The sign of the closed components of a bare map is the product of their signs. -/
theorem genusSign_eq_finprod (u : BareMap L) :
    genusSign u = ∏ᶠ c : ConnectedComponents u.carrier, closedSign (Quotient.out c) :=
  (finprod_closedSign u.carrier).symm

/-- A bare map without closed components has the sign `1`. -/
theorem genusSign_eq_one (hu : u ∈ BareMap.reduced L) : genusSign u = 1 :=
  (genusSign_eq_finprod u).trans (finprod_eq_one_of_forall_eq_one fun _ => if_pos (hu _))

end BareCurves
