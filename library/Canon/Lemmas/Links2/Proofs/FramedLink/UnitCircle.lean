import Canon.Lemmas.Links2.Proofs.FramedLink.RoundCircles
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ComponentMoves

/-!
# The horizontal circle of the proofs is a zero-framed unknot

The proofs move a component of a link onto the round circle `Canon.Skein.unitCircleLink` of radius
one half in a horizontal plane, with the vertical framing.

## Main results

* `Published2.Links.FramedUnlink.toFun_unitCircleLink`: the circle as an official framed knot.
* `Published2.Links.FramedUnlink.isZeroFramedUnlink_unitCircleLink`: it is an official zero-framed
  unknot.
-/

open Real Published2.FramedUnlink

namespace Published2.Links.FramedUnlink

/-- The official framed knot of the horizontal circle runs through the points
`(cos t / 2, sin t / 2, 0)`. -/
theorem toFun_unitCircleLink (t : ℝ) :
    (Skein.spaceLinkEquiv Canon.Skein.unitCircleLink).2.toFun (0 : Fin 1) t =
      !₂[cos t / 2, sin t / 2, 0] := by
  refine (toFun_roundCircles (0 : Fin 1) t).trans ?_
  rw [zero_add, one_div, inv_mul_eq_div, inv_mul_eq_div]

/-- **The horizontal circle** of radius one half, with the vertical framing, is an official
zero-framed unknot: it is isotopic, as a framed link, to `zeroFramedUnlink 1`. -/
theorem isZeroFramedUnlink_unitCircleLink :
    IsZeroFramedUnlink (n := 1) (Skein.spaceLinkEquiv Canon.Skein.unitCircleLink).2 :=
  isZeroFramedUnlink_roundCircles

end Published2.Links.FramedUnlink
