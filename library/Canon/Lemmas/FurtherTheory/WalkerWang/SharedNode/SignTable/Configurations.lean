/-
The sign configurations at the nodes of the lattice.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.SignTable.Code

/-!
# The table of configurations

An entry is the code of the ten determinants of the ends of a node and two vectors into
plaquettes, a mask of the pairs of parallel vectors among them, and the ways in which two loops
with these vectors can pass the node, each a number with four digits to the base three. The signs
of the ten turns seen by the viewer are found by a search that keeps the three-term relations.

## Main definitions

* `FurtherTheory.WalkerWang.SignTable.completions`: the signs that can complete an entry.
* `FurtherTheory.WalkerWang.SignTable.configurationGroups`: the table, in groups.
* `FurtherTheory.WalkerWang.SignTable.configurations`: its entries.
* `FurtherTheory.WalkerWang.SignTable.checkEntry`: the test of an entry.
-/

namespace FurtherTheory.WalkerWang.SignTable

/-- The relations used by the search up to the turn between the second end and the third, by the
turn that completes them. -/
def earlyRelations : List (List (ℕ × ℕ × ℕ × ℕ × ℕ)) :=
  [[],
    [],
    [],
    [(0, 2, 3, 4, 5), (0, 1, 2, 4, 5), (0, 1, 3, 4, 5)],
    []]

/-- The relations used by the search after that turn. -/
def lateRelations : List (List (ℕ × ℕ × ℕ × ℕ × ℕ)) :=
  [[(1, 0, 2, 3, 5)],
    [(1, 2, 3, 4, 5), (1, 0, 2, 4, 5)],
    [(3, 0, 1, 2, 5), (5, 0, 1, 2, 3)],
    [(2, 0, 3, 4, 5), (2, 1, 3, 4, 5), (4, 0, 1, 2, 5), (5, 0, 1, 2, 4)],
    [(3, 0, 1, 4, 5)]]

/-- One step of the search: the turn number `i` is zero for parallel vectors, else of either
sign. -/
def step (par i : ℕ) (R : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (l : List ℕ) : List ℕ :=
  (bif par / 2 ^ i % 2 == 1 then l
    else l.flatMap fun Z => [Z + 4 ^ (10 + i), Z + 2 * 4 ^ (10 + i)]).filter
      fun Z => R.all (holdsRelation Z)

/-- The codes that complete an entry, with the ends counterclockwise. -/
def completions (c par : ℕ) : List ℕ :=
  (lateRelations.zipIdx 5).foldl (fun l R => step par R.2 R.1 l)
    (((earlyRelations.zipIdx 0).foldl (fun l R => step par R.2 R.1 l) [c]).filter fun Z =>
      ccw Z 0 1 2)

/-- The group in which an entry is listed. -/
def groupNumber (c par : ℕ) : ℕ := (c + par) % 23

/-- The configurations at the nodes, in groups by `groupNumber`. -/
def configurationGroups : List (List (ℕ × ℕ × List ℕ)) :=
  [[(2645, 0, [69]),
    (284692, 2, [69]),
    (431526, 0, [33, 57]),
    (661158, 0, [57, 60]),
    (697705, 0, [33])],
   [(409, 512, [57]),
    (1450, 0, [69]),
    (90136, 2, [61, 69]),
    (92736, 1, [61, 69]),
    (301092, 2, [34, 66]),
    (338538, 0, [57, 60]),
    (545812, 2, [61]),
    (606810, 0, [34, 61]),
    (681536, 1, [30, 34, 66]),
    (697706, 0, [33])],
   [(410, 512, [33]),
    (92761, 0, [60]),
    (106536, 2, [66]),
    (299392, 1, [34, 66]),
    (436264, 2, [34, 61]),
    (608858, 0, [34, 61]),
    (680984, 2, [30, 33, 57])],
   [(1429, 0, [61]),
    (92762, 0, [60]),
    (173376, 1, [34]),
    (607893, 0, [34, 61]),
    (660885, 0, [57, 60]),
    (697384, 2, [33, 34, 60])],
   [(151572, 2, [66]),
    (338265, 0, [57, 60]),
    (350869, 0, [33]),
    (362921, 0, [30, 57]),
    (397973, 0, [66, 69]),
    (415360, 1, [66, 69]),
    (615001, 0, [33, 57]),
    (617024, 1, [34, 66, 70])],
   [(167972, 2, [61, 69]),
    (350870, 0, [33]),
    (400021, 0, [66, 69]),
    (615002, 0, [33, 57]),
    (617049, 0, [33, 57])],
   [(108864, 1, [66]),
    (362854, 0, [30, 57]),
    (617050, 0, [33, 57]),
    (697664, 1, [30, 33, 69])],
   [(305192, 2, [61]),
    (346709, 0, [33, 60]),
    (346778, 0, [33, 60]),
    (350848, 1, [30, 33, 69]),
    (398758, 0, [66, 69]),
    (427370, 0, [34, 61]),
    (549912, 2, [34, 66]),
    (550489, 0, [30])],
   [(426405, 0, [34, 61]),
    (550490, 0, [30]),
    (566312, 2, [69]),
    (599641, 0, [66, 69])],
   [(169381, 0, [60]),
    (303424, 1, [61]),
    (350228, 2, [33, 34, 60]),
    (428453, 0, [34, 61]),
    (431488, 1, [34, 66, 70]),
    (633152, 1, [66, 69])],
   [(1689, 0, [66]),
    (169382, 0, [60]),
    (366628, 2, [30, 33, 57]),
    (430501, 0, [33, 57]),
    (545408, 1, [61]),
    (598378, 0, [66, 69]),
    (611348, 2, [34, 61]),
    (665193, 0, [30, 33])],
   [(2725, 0, [34]),
    (172072, 2, [34]),
    (430502, 0, [33, 57]),
    (432549, 0, [33, 57]),
    (600426, 0, [66, 69])],
   [(334501, 0, [30, 33]),
    (366976, 1, [30, 34, 66]),
    (432550, 0, [33, 57])],
   [(1370, 0, [34]),
    (371049, 0, [57]),
    (607834, 0, [34, 61])],
   [(2406, 0, [66]),
    (153216, 1, [66]),
    (354880, 1, [33, 57, 60]),
    (371050, 0, [57]),
    (606869, 0, [34, 61]),
    (677525, 0, [57])],
   [(354328, 2, [60, 61, 69]),
    (608917, 0, [34, 61]),
    (664922, 0, [30, 33]),
    (677526, 0, [57]),
    (689509, 0, [33, 60]),
    (689578, 0, [33, 60])],
   [(36900, 514, [33, 57, 60]),
    (301477, 0, [30]),
    (370728, 2, [57, 60, 66]),
    (398997, 0, [66, 69]),
    (435520, 1, [34, 61]),
    (615448, 2, [61, 69, 70]),
    (616025, 0, [33, 57]),
    (673433, 0, [30, 57])],
   [(88704, 1, [34]),
    (301478, 0, [30]),
    (334230, 0, [30, 33]),
    (549440, 1, [34, 66]),
    (616026, 0, [33, 57]),
    (631848, 2, [66, 69]),
    (677504, 1, [30, 57, 61])],
   [(37248, 513, [30, 33, 57]),
    (86036, 2, [34]),
    (397734, 0, [66, 69]),
    (415764, 2, [66, 69]),
    (426346, 0, [34, 61]),
    (673366, 0, [30, 57])],
   [(169344, 1, [61, 69]),
    (371008, 1, [30, 57, 61]),
    (399782, 0, [66, 69]),
    (428394, 0, [34, 61]),
    (432164, 2, [61, 69, 70]),
    (598617, 0, [66, 69]),
    (676884, 2, [57, 60, 66])],
   [(25152, 513, [30, 33, 57]),
    (283264, 1, [69]),
    (427429, 0, [34, 61]),
    (600665, 0, [66, 69]),
    (612992, 1, [34, 61]),
    (693284, 2, [60, 61, 69])],
   [(613, 512, [33]),
    (2666, 0, [61]),
    (24600, 514, [33, 57, 60])],
   [(614, 512, [57]),
    (431525, 0, [33, 57]),
    (565568, 1, [69]),
    (599402, 0, [66, 69]),
    (693632, 1, [33, 57, 60])]]

/-- The configurations at the nodes. -/
def configurations : List (ℕ × ℕ × List ℕ) := configurationGroups.flatten

/-- The test of an entry: every completion lets the loops be disjoint in each of its ways. -/
def checkEntry (e : ℕ × ℕ × List ℕ) : Bool :=
  (completions e.1 e.2.1).all fun Z => e.2.2.all fun r =>
    isGood Z (Fin.ofNat 3 r) (Fin.ofNat 3 (r / 3)) (Fin.ofNat 3 (r / 9)) (Fin.ofNat 3 (r / 27))

end FurtherTheory.WalkerWang.SignTable
