/-
Structure of node 107 of the tree of Piccirillo's knot.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer106
import Canon.Lemmas.Knot.PiccirilloCycle.Layer107
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Structure of node 107 of the tree of Piccirillo's knot

A node passes the check of tables, heights and degrees.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- The first quarter of the generators of node 107 passes the check. -/
theorem structure107_first :
    ((List.range layer107.size).take 63).all
      (generatorOK layer107 layer71 layer106
        (crossingMask [53, 43, 17, 1, 35])
        (crossingMask [4, 2, 48, 47, 3, 13, 46, 14, 45, 15, 28, 25, 54, 0, 16, 44,
          26, 27])) = true := by
  decide +kernel

/-- The second quarter of the generators of node 107 passes the check. -/
theorem structure107_second :
    (((List.range layer107.size).drop 63).take 63).all
      (generatorOK layer107 layer71 layer106
        (crossingMask [53, 43, 17, 1, 35])
        (crossingMask [4, 2, 48, 47, 3, 13, 46, 14, 45, 15, 28, 25, 54, 0, 16, 44,
          26, 27])) = true := by
  decide +kernel

/-- The third quarter of the generators of node 107 passes the check. -/
theorem structure107_third :
    (((List.range layer107.size).drop 126).take 63).all
      (generatorOK layer107 layer71 layer106
        (crossingMask [53, 43, 17, 1, 35])
        (crossingMask [4, 2, 48, 47, 3, 13, 46, 14, 45, 15, 28, 25, 54, 0, 16, 44,
          26, 27])) = true := by
  decide +kernel

/-- The fourth quarter of the generators of node 107 passes the check. -/
theorem structure107_fourth :
    ((List.range layer107.size).drop 189).all
      (generatorOK layer107 layer71 layer106
        (crossingMask [53, 43, 17, 1, 35])
        (crossingMask [4, 2, 48, 47, 3, 13, 46, 14, 45, 15, 28, 25, 54, 0, 16, 44,
          26, 27])) = true := by
  decide +kernel

/-- The generators of node 107 pass the check. -/
theorem structure107_generators :
    (List.range layer107.size).all (generatorOK layer107 layer71 layer106
        (crossingMask [53, 43, 17, 1, 35])
        (crossingMask [4, 2, 48, 47, 3, 13, 46, 14, 45, 15, 28, 25, 54, 0, 16, 44,
          26, 27])) = true := by
  rw [← List.take_append_drop 63 (List.range layer107.size),
    ← List.take_append_drop 63 ((List.range layer107.size).drop 63), List.drop_drop,
    ← List.take_append_drop 63 ((List.range layer107.size).drop (63 + 63)), List.drop_drop]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨structure107_first, structure107_second, structure107_third, structure107_fourth⟩

/-- The checked generators of node 107 pass the check. -/
theorem structure107_checked :
    (List.range layer107.checked).all (checkedOK 110 layer107 layer71 layer106
        (crossingMask [53, 43, 17, 1, 35])
        (crossingMask [4, 2, 48, 47, 3, 13, 46, 14, 45, 15, 28, 25, 54, 0, 16, 44,
          26, 27])) = true := by
  decide +kernel

/-- The tables, heights and degrees of node 107. -/
theorem structure107 :
    structureOK 110 layer107 layer71 layer106
      [53, 43, 17, 1, 35]
      [4, 2, 48, 47, 3, 13, 46, 14, 45, 15, 28, 25, 54, 0,
      16, 44, 26, 27] = true := by
  rw [structureOK, structure107_generators, structure107_checked]
  decide +kernel

end PiccirilloCycle

end Knot
