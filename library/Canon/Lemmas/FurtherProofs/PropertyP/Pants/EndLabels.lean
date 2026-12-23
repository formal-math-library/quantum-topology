/-
The labels of the necks at the ends of the product of pants and a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SwappedLabels
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.StraightNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.TurnFrame

/-!
# The necks at the ends of the pants

The plane without two points has three ends, and on each of them another combination of the two
labels winds round the end.  So the neck at an end is that of the surface with this combination as
its left label.

## Main definitions

* `FurtherProofs.PropertyP.endLabels α l`: the labels of the neck at the end `l`.
* `FurtherProofs.PropertyP.endRelabel l`: the signs of the covering in terms of those of the neck.
-/

noncomputable section

namespace FurtherProofs.PropertyP

/-- The right and the left label of the neck at the end `l`. -/
def endLabels {R : Type*} [TopologicalSpace R] (α : Fin 2 → C(R, Circle)) :
    Fin 3 → Fin 2 → C(R, Circle) := ![![α 1, α 0], ![α 0, α 1], ![α 0 * α 1, α 1]]

/-- The signs of the neck at the end `l` for those of the covering. -/
def endRelabel : Fin 3 → (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ) :=
  ![MulEquiv.refl _, swapSigns, (shearSigns 1).trans swapSigns]

end FurtherProofs.PropertyP
