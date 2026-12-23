import Canon.Lemmas.GaussDiagram.Formula.DiagramCode

/-!
# Gauss diagrams of crossing data and of long knots

The predicate `BasedGaussDiagram.HasCode` says that a based Gauss diagram lists the crossings and
the signs given by two relations between parameters on the line. For the crossings of the diagram of
a long knot, seen from above, it says that the Gauss diagram is the one of the long knot,
`Knot.LongKnot.HasGaussDiagram`.

## Main results

* `Published.Links.HasCode.hasCode_iff`: the two predicates agree for every regular long knot.
* `Published.Links.HasCode.hasGaussDiagram_iff`: the form for any long knot.
-/

namespace Published.Links.HasCode

open Knot Diagram

variable {K : LongKnot} {G : BasedGaussDiagram}

/-- The based Gauss diagrams `Knot.LongKnot.HasGaussDiagram` of a long knot are those with
`BasedGaussDiagram.HasCode` for its crossings and their signs, if its projection is regular, and
there are none otherwise. -/
theorem hasGaussDiagram_iff : K.HasGaussDiagram G ↔ K.IsRegular ∧
    G.HasCode (fun s t => K.proj s = K.proj t ∧ K t 2 < K s 2)
      (fun s t => 0 < planeDet (deriv K.proj s) (deriv K.proj t)) :=
  LongKnot.hasGaussDiagram_iff

/-- **Gauss diagrams of long knots.** Let `K` be a long knot with a regular projection. The crossing
data of its diagram are the pairs of an upper parameter `s` and a lower parameter `t` over one point
of the plane, and the crossing is positive when the velocity at `t` points to the left of the
velocity at `s`. A based Gauss diagram has these data, `BasedGaussDiagram.HasCode`, exactly when it
is the Gauss diagram `Knot.LongKnot.HasGaussDiagram` of `K`. -/
theorem hasCode_iff (hK : K.IsRegular) :
    G.HasCode (fun s t => K.proj s = K.proj t ∧ K t 2 < K s 2)
      (fun s t => 0 < planeDet (deriv K.proj s) (deriv K.proj t)) ↔ K.HasGaussDiagram G :=
  (hasGaussDiagram_iff.trans (and_iff_right hK)).symm

end Published.Links.HasCode
