/-
The writhe of framed curves over a plane surface is the official writhe of a framed link.
-/
import Canon.Lemmas.Homfly.Writhe.Points
import Canon.Lemmas.Links2.Proofs.Knot.FramedWrithe

/-!
# The writhe of the framed curves over a plane surface

The framed Homfly skeins of plane surfaces are spanned by systems of framed curves in `ℝ³`.  A
system without arcs is an official framed link, with the parameter of the curves divided by `2π`,
and the writhe that the proofs give to the system is the official writhe of this link.

## Main results

* `Published2.Links.FramedWrithe.existsUnique_framedLink`: the framed link of a system of curves.
* `Published2.Links.FramedWrithe.framedCurves_writhe_eq`: the two writhes agree.
-/

namespace Published2.Links.FramedWrithe

open Homfly

/-- The closed curves of a framed link over a region `F` of the plane are the components of exactly
one official framed link, run with `2π` times the speed. -/
theorem existsUnique_framedLink {F : Set ℂ} {L : FramedCurves} (hL : IsSurfaceTangle F ∅ ∅ L) :
    ∃! K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) L.2.1,
      quick K.toFun = (fun j => (L.2.2.2 j).1) ∧ quick K.framing = fun j => (L.2.2.2 j).2 :=
  isFramed_iff.1 hL.isFramed

/-- **The writhe of framed curves agrees** with the official writhe of the framed link whose
components they are, for every system of framed curves whose closed curves are a framed link. -/
theorem framedCurves_writhe_eq {L : FramedCurves}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) L.2.1}
    (hc : quick K.toFun = fun j => (L.2.2.2 j).1)
    (hv : quick K.framing = fun j => (L.2.2.2 j).2) :
    L.writhe = FramedLinkWrithe.writhe K := by
  rw [FramedCurves.writhe, ← hc, ← hv, writhe_eq]

end Published2.Links.FramedWrithe
