/-
Structure of node 62 of the tree of Piccirillo's knot.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer62
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Structure of node 62 of the tree of Piccirillo's knot

A node passes the check of tables, heights and degrees.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- The first half of the generators of node 62 passes the check. -/
theorem structure62_first :
    ((List.range layer62.size).take 37).all
      (generatorOK layer62 layer32 layer61
        (crossingMask [52, 42, 41, 7, 6, 9, 40, 31, 8, 32, 33, 18, 19, 20, 21, 5, 34])
        (crossingMask [39, 22, 10, 11, 51, 50, 49, 38, 37, 23, 36, 24, 30, 29, 12])) = true := by
  decide +kernel

/-- The second half of the generators of node 62 passes the check. -/
theorem structure62_second :
    ((List.range layer62.size).drop 37).all
      (generatorOK layer62 layer32 layer61
        (crossingMask [52, 42, 41, 7, 6, 9, 40, 31, 8, 32, 33, 18, 19, 20, 21, 5, 34])
        (crossingMask [39, 22, 10, 11, 51, 50, 49, 38, 37, 23, 36, 24, 30, 29, 12])) = true := by
  decide +kernel

/-- The generators of node 62 pass the check. -/
theorem structure62_generators :
    (List.range layer62.size).all (generatorOK layer62 layer32 layer61
        (crossingMask [52, 42, 41, 7, 6, 9, 40, 31, 8, 32, 33, 18, 19, 20, 21, 5, 34])
        (crossingMask [39, 22, 10, 11, 51, 50, 49, 38, 37, 23, 36, 24, 30, 29, 12])) = true := by
  rw [← List.take_append_drop 37 (List.range layer62.size)]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨structure62_first, structure62_second⟩

/-- The tables, heights and degrees of node 62. -/
theorem structure62 :
    structureOK 110 layer62 layer32 layer61
      [52, 42, 41, 7, 6, 9, 40, 31, 8, 32, 33, 18, 19, 20,
      21, 5, 34]
      [39, 22, 10, 11, 51, 50, 49, 38, 37, 23, 36, 24, 30, 29,
      12] = true := by
  rw [structureOK, structure62_generators]
  decide +kernel

end PiccirilloCycle

end Knot
