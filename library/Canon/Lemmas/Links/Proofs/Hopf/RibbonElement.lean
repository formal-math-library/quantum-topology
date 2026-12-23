import Canon.Hopf.QuantumTrace
import Canon.Lemmas.SharedLemmasB.Proofs.RibbonElement

/-!
# Ribbon elements and pivotal elements of a Hopf algebra

The library has two definitions of a ribbon element, `Hopf.IsRibbonElement` and
`Canon.IsRibbonElement`, and two of a pivotal element, `Hopf.IsPivotalElem` and
`Canon.IsPivotalElement`. In every Hopf algebra over a commutative ring the same elements satisfy
both definitions.

## Main results

* `Published.Links.RibbonElement.isRibbonElement_iff`: the ribbon elements are the same.
* `Published.Links.RibbonElement.isPivotalElement_iff`: the pivotal elements are the same.
-/

open scoped TensorProduct
open HopfAlgebra

namespace Published.Links.RibbonElement

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The ribbon elements `Canon.IsRibbonElement` are the ribbon elements `Hopf.IsRibbonElement`: for
every two-tensor `R` and every element `v` of a Hopf algebra, `R` is a universal R-matrix with
ribbon element `v` in one sense exactly when it is in the other. -/
theorem isRibbonElement_iff (R : A ⊗[k] A) (v : A) :
    Canon.IsRibbonElement R v ↔ Hopf.IsRibbonElement k R v :=
  SharedLemmasB.isRibbonElement_iff

/-- The pivotal elements `Canon.IsPivotalElement` are the pivotal elements `Hopf.IsPivotalElem`:
for a group-like element `g`, the rule `g x = S²(x) g` for all `x` is the rule
`S²(x) = g x g⁻¹`. -/
theorem isPivotalElement_iff (g : A) : Canon.IsPivotalElement k g ↔ Hopf.IsPivotalElem k g := by
  constructor
  · refine fun h => ⟨h.isGroupLikeElem, fun x => ?_⟩
    rw [h.mul_eq, mul_assoc, h.isGroupLikeElem.mul_antipode_cancel, mul_one]
  · refine fun h => ⟨h.isGroupLikeElem, fun x => ?_⟩
    rw [h.antipode_antipode, mul_assoc, h.isGroupLikeElem.antipode_mul_cancel, mul_one]

end Published.Links.RibbonElement
