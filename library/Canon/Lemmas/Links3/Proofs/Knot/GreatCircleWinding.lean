/-
The group of a knot that is the great circle.
-/
import Canon.Lemmas.Knot.MilnorGreatCircle
import Canon.Published3.Knot.UnknotGroup

/-!
# The group of the great circle

The group of a knot that is the great circle of the 3-sphere is identified with the integers by the
number of times a loop winds around the circle.  The complement of the knot is that of the official
unknot, and the isomorphism is the official one.

## Main results

* `Published3.Links.GreatCircleWinding.windingEquiv_eq`: the two isomorphisms agree.
-/

open Metric
open scoped Manifold

namespace Published3.Links.GreatCircleWinding

open Knot Knot.SphereTube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The complement of a knot that is the great circle is that of the official unknot. -/
def toUnknotComplement (hK : K = greatCircle) : C(K.complement, ↥(sphereUnknotᶜ)) where
  toFun y := ⟨y, fun h => y.2 ((carrier_eq_of_eq_greatCircle hK).superset h)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- **The group of the unknot**: the integer of a loop is the official one. -/
theorem windingEquiv_eq (hK : K = greatCircle) (x : K.complement)
    (g : FundamentalGroup K.complement x) :
    windingEquiv hK x g = unknotGroupEquiv (toUnknotComplement hK x)
      (FundamentalGroup.map (toUnknotComplement hK) x g) := by
  induction g using Quotient.ind with | _ γ
  exact (windingNumber_unknotAngle _ _).symm

end Published3.Links.GreatCircleWinding
