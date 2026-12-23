/-
The polygon of the Conway knot at the start of the chain of dual handles.
-/
import Canon.Knot.ConwayKnot
import Canon.Lemmas.Diagram.IntegerPolygon
import Canon.Lemmas.Knot.ConwayKnotEdges
import Canon.Lemmas.Knot.PolygonChain.Check

/-!
# The start polygon of the Conway knot

An enlarged copy of the polygon of the mutation, with two bridges raised, in the unit of the
dual handles.  It draws the diagram of the Conway knot with the same edges at the crossings.

## Main definitions and results

* `Knot.ConwayStartPolygon.vertex`: the polygon.
* `Knot.ConwayStartPolygon.draws`, `Knot.ConwayStartPolygon.isValid`: it draws the code and is
  embedded.
-/

open Diagram

noncomputable section

namespace Knot.ConwayStartPolygon

/-- The vertices of the start polygon. -/
def vertex : Fin (55 + 1) → PolygonChain.Point :=
  ![(-36998852, -430505724, -46594460), (163641148, -430505724, 53725540),
    (263961148, -330185724, 53725540), (163641148, -29225724, -46594460),
    (63321148, 71094276, -46594460), (-237638852, 71094276, 53725540),
    (-337958852, -29225724, 53725540), (-438278852, -330185724, -46594460),
    (-337958852, -430505724, -46594460), (-137318852, -430505724, 53725540),
    (-36998852, -330185724, 53725540), (163641148, -330185724, -46594460),
    (263961148, -430505724, -46594460), (314121148, -580985724, 3565540),
    (514761148, -781625724, 3565540), (665241148, -932105724, -46594460),
    (765561148, -1032425724, -46594460), (1367481148, -229865724, 154045540),
    (1467801148, -129545724, 154045540), (1467801148, 1325094276, 3565540),
    (-939878852, 1325094276, 3565540), (-939878852, 673014276, -46594460),
    (-839558852, 572694276, -46594460), (-689078852, 422214276, 3565540),
    (-488438852, 221574276, 3565540), (-337958852, 71094276, -46594460),
    (-237638852, -29225724, -46594460), (63321148, -29225724, 53725540),
    (163641148, 71094276, 53725540), (314121148, 221574276, 3565540),
    (514761148, 422214276, 3565540), (665241148, 572694276, 53725540),
    (765561148, 673014276, 53725540), (765561148, 973974276, -46594460),
    (665241148, 1074294276, -46594460), (-839558852, 673014276, 53725540),
    (-939878852, 572694276, 53725540), (-939878852, -932105724, -46594460),
    (-839558852, -1032425724, -46594460), (665241148, -1032425724, 53725540),
    (765561148, -932105724, 53725540), (765561148, 572694276, -46594460),
    (665241148, 673014276, -46594460), (665241148, 973974276, 53725540),
    (765561148, 1074294276, 53725540), (1367481148, -129545724, 103885540),
    (1467801148, -229865724, 103885540), (1467801148, -1684505724, 3565540),
    (-939878852, -1684505724, 3565540), (-939878852, -1032425724, 53725540),
    (-839558852, -932105724, 53725540), (-689078852, -781625724, 3565540),
    (-488438852, -580985724, 3565540), (-438278852, -430505724, 53725540),
    (-337958852, -330185724, 53725540), (-137318852, -330185724, -46594460)]

/-- The polygon draws the diagram of the Conway knot. -/
theorem draws : IntPolygon.Draws conwayKnotDiagram vertex ConwayKnotMutant.lowerEdge
    ConwayKnotMutant.upperEdge ConwayKnotMutant.lowerDirection :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by unfold Function.Injective; decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-- The polygon is a valid state. -/
theorem isValid : PolygonChain.IsValid [List.ofFn vertex] := by decide +kernel

end Knot.ConwayStartPolygon

end
