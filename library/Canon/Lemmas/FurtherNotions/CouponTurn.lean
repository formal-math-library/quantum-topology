import Canon.Lemmas.RibbonGraph.Deformation

/-!
# The parameters of coupons do not matter up to deformation

A coupon of a ribbon diagram is a parametrised square.  Two ribbon diagrams with the same ribbons
and the same coupons, with the same colours, but with any parameters on the coupons that keep their
bases, can be deformed into each other.

## Main results

* `FurtherNotions.CouponTurn.isDeformableTo_of_isSameCoupon`: two diagrams with the same ribbons and the
  same coupons can be deformed into each other.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram

universe v u

namespace FurtherNotions.CouponTurn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **Two ribbon diagrams with the same ribbons and the same coupons**, with the same colours, can
be deformed into each other, whatever the parameters of the coupons are. -/
theorem isDeformableTo_of_isSameCoupon {D D' : Diagram A B} (h : D.figure.1 = D'.figure.1)
    (hc : ∀ w ∈ D.figure.2, ∃ w' ∈ D'.figure.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1)
    (hc' : ∀ w' ∈ D'.figure.2, ∃ w ∈ D.figure.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1) :
    D.IsDeformableTo D' := by
  obtain ⟨ρ, H, hH⟩ := exists_turn_of_isSameCoupon h hc hc'
  exact (isDeformableTo_turn H).trans (isDeformableTo_of_figure_eq hH)

end FurtherNotions.CouponTurn
