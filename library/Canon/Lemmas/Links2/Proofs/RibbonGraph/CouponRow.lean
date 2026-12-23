/-
The ends at a base of a coupon are the official colours and directions of its ribbons.
-/
import Canon.Bridge.Proofs.CGP.GraphLabelling
import Canon.Published2.CouponRow

/-!
# The row of a base of a coupon

The proofs list the tangle ends at a base of a coupon.  This is the official list of the colours and
directions of the ribbons attached to the base.

## Main results

* `Published2.Links.RibbonGraph.baseEnds_eq_row`
-/

namespace Published2.Links.RibbonGraph

/-- **The rows of a base agree.** -/
theorem baseEnds_eq_row (Γ : RibbonGraphB) {κ : Type*} (col : Fin Γ.ribbons → κ)
    (c : Fin Γ.coupons) (top : Bool) : Γ.baseEnds col c top = CouponRow.row Γ col c top :=
  rfl

end Published2.Links.RibbonGraph
