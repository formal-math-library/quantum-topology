/-
Checked moves of the run of the drawing of the partner, file 1.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.PartnerStates1
import Canon.Lemmas.Knot.CompanionChain.ValidPartner

/-!
# Checked moves of the run of the drawing of the partner, file 1

## Main results

* `Knot.CompanionChain.partner_run1` to `Knot.CompanionChain.partner_run2`:
  checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 1 of the run of the drawing of the partner. -/
def partnerSteps1 : List Step :=
  [.delete 0 0, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 2,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1]

/-- The moves of part 1 are checked. -/
theorem partner_run1 :
    run partnerSteps1 (scaleState 1000 [partnerPolygon]) =
      some partner1 :=
  eq_some_of_shifted (by decide +kernel)

/-- The moves of part 2 of the run of the drawing of the partner. -/
def partnerSteps2 : List Step :=
  [.delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 2,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 3, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 2, .delete 0 1, .delete 0 3, .delete 0 1, .delete 0 2, .delete 0 1,
   .delete 0 2, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 3,
   .delete 0 1, .delete 0 4, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 2, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 4, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 2,
   .delete 0 1, .delete 0 1, .delete 0 3, .delete 0 2, .delete 0 2, .delete 0 1, .delete 0 3,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 2, .delete 0 1, .delete 0 1, .delete 0 4,
   .delete 0 2, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 3, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 13, .delete 0 1, .delete 0 2,
   .delete 0 10, .delete 0 4, .delete 0 5, .delete 0 3, .delete 0 5, .delete 0 7, .delete 0 2,
   .delete 0 8, .delete 0 2, .delete 0 3, .delete 0 1, .delete 0 30, .delete 0 15, .delete 0 6,
   .insert 0 9 (vertex 53000 29000 (-1000)), .delete 0 64, .insert 0 60 (vertex 37000 65000 0),
   .delete 0 64, .insert 0 47 (vertex 61000 19000 (-1000)), .delete 0 64,
   .insert 0 23 (vertex 60000 38000 0), .delete 0 64, .insert 0 0 (vertex 64000 28000 1000),
   .delete 0 64, .insert 0 43 (vertex 72000 71000 0), .delete 0 64,
   .insert 0 13 (vertex 37000 9000 1000), .delete 0 64, .delete 0 6,
   .insert 0 41 (vertex 78000 16000 0), .delete 0 63, .delete 0 22,
   .insert 0 20 (vertex 29000 47000 0), .delete 0 1, .delete 0 0, .delete 0 0,
   .insert 0 13 (vertex 26000 55000 2000), .delete 0 1, .insert 0 29 (vertex 64000 34000 2000),
   .delete 0 60, .delete 0 31, .delete 0 45, .insert 0 55 (vertex 61000 25000 1000), .delete 0 58,
   .insert 0 20 (vertex 31000 18000 0), .delete 0 58, .insert 0 50 (vertex 62000 67000 1000),
   .delete 0 58, .insert 0 7 (vertex 38000 44000 1000), .delete 0 58,
   .insert 0 29 (vertex 63000 75000 0), .delete 0 58, .insert 0 9 (vertex 36000 69000 0),
   .delete 0 58, .delete 0 5, .insert 0 0 (vertex 49000 42000 (-1000)), .delete 0 57,
   .insert 0 39 (vertex 38000 9000 1000), .delete 0 57, .insert 0 38 (vertex 12000 56000 (-1000)),
   .delete 0 57, .delete 0 29, .insert 0 36 (vertex 71000 71000 0), .delete 0 56,
   .insert 0 2 (vertex 63000 14000 (-2000)), .delete 0 56, .insert 0 31 (vertex 61000 20000 1000),
   .delete 0 56]

/-- The moves of part 2 are checked. -/
theorem partner_run2 :
    run partnerSteps2 partner1 =
      some partner2 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
