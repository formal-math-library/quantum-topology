import Mathlib.Data.Nat.Notation

/-!
# Tables of the colour `alt`

Numbers computed for the comparison of the parallels of the Conway and Kinoshita–Terasaka knots in
the field with 101 elements at `s = 2`.  An entry `v` in row `k` of a column is written
`128 * k + v`; the column `i + w * j` of a table of width `w` is the `i`-th member of its row `j`.
Each table is checked by the kernel against what it is said to be.
-/

namespace LinkPoly.MortonCromwell.Tables

/-- Row 0 of `altCross`. -/
def altCross0 : List (List ℕ) :=
    [[8], [134, 516], [262, 1028], [390, 1540]]

/-- Row 1 of `altCross`. -/
def altCross1 : List (List ℕ) :=
    [[132], [648], [774, 1156], [902, 1668]]

/-- Row 2 of `altCross`. -/
def altCross2 : List (List ℕ) :=
    [[260], [772], [1288], [1414, 1796]]

/-- Row 3 of `altCross`. -/
def altCross3 : List (List ℕ) :=
    [[388], [900], [1412], [1928]]

/-- The crossing of two cables on the colour, width 4. -/
def altCross : List (List (List ℕ)) :=
    [ altCross0, altCross1, altCross2, altCross3]

/-- Row 0 of `altCrossInv`. -/
def altCrossInv0 : List (List ℕ) :=
    [[38], [588], [1100], [1612]]

/-- Row 1 of `altCrossInv`. -/
def altCrossInv1 : List (List ℕ) :=
    [[204, 600], [678], [1228], [1740]]

/-- Row 2 of `altCrossInv`. -/
def altCrossInv2 : List (List ℕ) :=
    [[332, 1112], [844, 1240], [1318], [1868]]

/-- Row 3 of `altCrossInv`. -/
def altCrossInv3 : List (List ℕ) :=
    [[460, 1624], [972, 1752], [1484, 1880], [1958]]

/-- The inverse crossing on the colour, width 4. -/
def altCrossInv : List (List (List ℕ)) :=
    [ altCrossInv0, altCrossInv1, altCrossInv2, altCrossInv3]

/-- Row 0 of `altCrossSq`. -/
def altCrossSq0 : List (List ℕ) :=
    [[64], [180, 536], [308, 1048], [436, 1560]]

/-- Row 1 of `altCrossSq`. -/
def altCrossSq1 : List (List ℕ) :=
    [[152, 528], [704], [820, 1176], [948, 1688]]

/-- Row 2 of `altCrossSq`. -/
def altCrossSq2 : List (List ℕ) :=
    [[280, 1040], [792, 1168], [1344], [1460, 1816]]

/-- Row 3 of `altCrossSq`. -/
def altCrossSq3 : List (List ℕ) :=
    [[408, 1552], [920, 1680], [1432, 1808], [1984]]

/-- The square of the crossing on the colour, width 4. -/
def altCrossSq : List (List (List ℕ)) :=
    [ altCrossSq0, altCrossSq1, altCrossSq2, altCrossSq3]

/-- Row 0 of `altCrossInvSq`. -/
def altCrossInvSq0 : List (List ℕ) :=
    [[30], [147, 534], [275, 1046], [403, 1558]]

/-- Row 1 of `altCrossInvSq`. -/
def altCrossInvSq1 : List (List ℕ) :=
    [[150, 599], [670], [787, 1174], [915, 1686]]

/-- Row 2 of `altCrossInvSq`. -/
def altCrossInvSq2 : List (List ℕ) :=
    [[278, 1111], [790, 1239], [1310], [1427, 1814]]

/-- Row 3 of `altCrossInvSq`. -/
def altCrossInvSq3 : List (List ℕ) :=
    [[406, 1623], [918, 1751], [1430, 1879], [1950]]

/-- The square of the inverse crossing on the colour, width 4. -/
def altCrossInvSq : List (List (List ℕ)) :=
    [ altCrossInvSq0, altCrossInvSq1, altCrossInvSq2, altCrossInvSq3]

/-- Row 0 of `altPre`. -/
def altPre0 : List (List ℕ) :=
    [[28, 725, 1365, 2005], [523], [1052], [1543]]

/-- Row 1 of `altPre`. -/
def altPre1 : List (List ℕ) :=
    [[172], [85, 736, 1365, 2005], [1180], [1671]]

/-- Row 2 of `altPre`. -/
def altPre2 : List (List ℕ) :=
    [[300], [779], [85, 725, 1292, 2005], [1799]]

/-- Row 3 of `altPre`. -/
def altPre3 : List (List ℕ) :=
    [[428], [907], [1436], [85, 725, 1365, 2012]]

/-- The first stage of closing the middle piece on the colour, width 4. -/
def altPre : List (List (List ℕ)) :=
    [ altPre0, altPre1, altPre2, altPre3]

/-- Row 0 of `altClosed`. -/
def altClosed0 : List (List ℕ) :=
    [[3], [222, 532], [350, 1044], [478, 1556]]

/-- Row 1 of `altClosed`. -/
def altClosed1 : List (List ℕ) :=
    [[148, 576], [643], [862, 1172], [990, 1684]]

/-- Row 2 of `altClosed`. -/
def altClosed2 : List (List ℕ) :=
    [[276, 1088], [788, 1216], [1283], [1502, 1812]]

/-- Row 3 of `altClosed`. -/
def altClosed3 : List (List ℕ) :=
    [[404, 1600], [916, 1728], [1428, 1856], [1923]]

/-- The closed middle piece on the colour, width 4. -/
def altClosed : List (List (List ℕ)) :=
    [ altClosed0, altClosed1, altClosed2, altClosed3]

end LinkPoly.MortonCromwell.Tables
