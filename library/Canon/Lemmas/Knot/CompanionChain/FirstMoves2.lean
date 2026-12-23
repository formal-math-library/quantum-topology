/-
Checked moves of the stretch before the first slide, file 2.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.FirstEnds
import Canon.Lemmas.Knot.CompanionChain.FirstStates1

/-!
# Checked moves of the stretch before the first slide, file 2

## Main results

* `Knot.CompanionChain.first_run2`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 2 of the stretch before the first slide. -/
def firstSteps2 : List Step := [
  .delete 3 74, .insert 3 0 (vertex 86504099428 58621200812 803596078276566), .delete 3 74,
  .insert 3 0 (vertex 196699899210 147836299386 90000000000), .delete 3 74,
  .insert 3 0 (vertex 196699899189 147836299415 (-90000000000)), .delete 3 74,
  .insert 3 0 (vertex 13343699630 21707800907 (-1467836496132797)), .delete 3 74,
  .insert 3 0 (vertex (-120502599007) (-740899883) (-557728256700000)), .delete 3 74,
  .insert 3 0 (vertex (-110649799873) 11325700992 (-371778938000000)), .delete 3 74,
  .insert 3 0 (vertex (-103260200596) 20375649197 (-232316948975000)), .delete 3 74,
  .insert 3 0 (vertex (-100796999546) 23392299110 (-185829619287430)), .delete 3 74,
  .insert 3 0 (vertex (-49645799887) 22018100993 (-910648159820616)), .delete 3 74,
  .insert 3 0 (vertex 22747200371 8305200929 (-90000000000)), .delete 3 74,
  .insert 3 0 (vertex 22747200943 8305200333 89999999999), .delete 3 74,
  .insert 3 0 (vertex 48443249849 16805350989 20045000000000), .delete 3 74,
  .insert 3 0 (vertex 67715287168 23180461557 35011250000001), .delete 3 74,
  .insert 3 0 (vertex 70927294571 24242980678 37505624999999), .delete 3 74,
  .insert 1 3 (vertex 39000000000 0 (-81000000000)), .delete 1 1,
  .insert 1 0 (vertex 221000000000 0 (-81000000000)), .delete 1 1,
  .insert 1 0 (vertex 221000000000 0 81000000000), .delete 1 1,
  .insert 1 0 (vertex 39000000000 0 81000000000), .delete 1 1,
  .insert 3 72 (vertex 24466000957 8350799709 (-80000000000)),
  .insert 2 48 (vertex 24466000000 8350800000 (-80000000000)),
  .insert 3 1 (vertex 24466000957 8350799709 (-79999999999)), .delete 3 75, .delete 3 74,
  .delete 2 66, .insert 3 1 (vertex 24466000957 8350799710 80000000000),
  .insert 2 1 (vertex 24466000000 8350800000 80000000000),
  .insert 3 3 (vertex 74139297035 25305500012 39999997680407), .delete 3 75,
  .insert 3 74 (vertex 24466000957 8350799710 79999999999), .delete 3 75, .delete 3 1, .delete 2 1,
  .insert 3 0 (vertex 49302650976 16828150217 20039999999999),
  .insert 3 2 (vertex 74139298927 25305500029 39999998568906), .delete 3 75, .delete 3 1,
  .delete 3 72, .insert 3 72 (vertex 24466000957 8350799709 (-79999999000)), .delete 3 73,
  .insert 3 0 (vertex 54000000979 202 (-79999999113)),
  .insert 2 64 (vertex 54000000000 0 (-80000000000)),
  .insert 3 0 (vertex 64069649313 12652750726 (-20040000000000)),
  .insert 3 74 (vertex 74139299196 25305499406 (-40000000000000)), .delete 3 1,
  .insert 3 4 (vertex 24466000957 8350799710 80000000095), .delete 3 75,
  .insert 3 74 (vertex 54000001000 2 (-79999999908)), .delete 3 75, .delete 3 1, .delete 2 1,
  .insert 3 1 (vertex 24466000958 8350799709 80000001000), .delete 3 74,
  .insert 3 0 (vertex 54000001000 0 (-80000000000)), .delete 3 74,
  .insert 3 1 (vertex 54000000971 237 80000000870), .insert 2 0 (vertex 54000000000 0 80000000000),
  .insert 3 1 (vertex 54000000972 237 80000000870), .delete 3 75,
  .insert 3 0 (vertex 54100000000 0 (-80000000000)), .delete 3 75,
  .insert 3 2 (vertex 54000001000 0 80000000000), .delete 3 75, .delete 3 1, .delete 2 1,
  .insert 3 1 (vertex 74139298927 25305500029 39999998569039), .delete 3 74,
  .insert 3 0 (vertex 54100000000 0 80000000000), .delete 3 74,
  .insert 3 3 (vertex 61291274003 21055425081 30022500000001),
  .insert 3 73 (vertex 54629352774 790797811 1327500000000),
  .insert 3 1 (vertex 69261812284 19176824143 30331875000001),
  .insert 3 0 (vertex 64384325566 13048148362 20663750000001),
  .insert 3 2 (vertex 74139297827 25305498447 39999997669758), .delete 3 1, .delete 3 0,
  .delete 3 75, .insert 3 0 (vertex 74139299861 25305499104 40000000131155), .delete 3 1,
  .delete 3 0, .delete 3 73, .insert 3 0 (vertex 56517412295 3163186521 5070000000001),
  .insert 3 1 (vertex 65328356677 14234342846 22535000000000),
  .insert 3 1 (vertex 74139302100 25305501062 40000002407164), .delete 3 1, .delete 3 0,
  .delete 3 73, .insert 3 70 (vertex 54001009983 1267811 (-81999999999)),
  .insert 3 4 (vertex 55258705253 1581593675 2575000000001),
  .insert 3 2 (vertex 59034825886 6326374536 10060000000000),
  .insert 3 1 (vertex 74139298637 25305499776 39999998273896), .delete 3 1,
  .insert 3 72 (vertex 54001009983 1267814 81999999999),
  .insert 3 46 (vertex (-44855200000) (-19726200000) (-1049842414800000)), .delete 3 78,
  .insert 3 2 (vertex 800900000 (-19228500000) (-90000000000)), .delete 3 78,
  .insert 3 2 (vertex 800800000 (-19228600000) 90000000000), .delete 3 78,
  .insert 3 2 (vertex 40285000000 (-89128000000) 840614901900000), .delete 3 78]

/-- The moves of part 2 are checked. -/
theorem first_run2 :
    run firstSteps2 first1 =
      some first2 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
