/-
Cell codes of small Heegaard diagrams, as plain data.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Cell codes of small Heegaard diagrams

The combinatorial data of some Heegaard diagrams, in the format of the cell codes of
`Canon.HeegaardFloer.Hat`: the crossings are numbered, the pair `(p, j)` with `j` in `ZMod 4` is
the `j`-th end at the crossing `p` (ends `0` and `2` on the lower circle, ends `1` and `3` on the
upper circle, in cyclic order), and the code exchanges the two ends of every arc. The same pair
`(p, j)` stands for the corner between the ends `j` and `j + 1`.

This file holds data only; it is shared by the examples for the complex.
-/

namespace HeegaardFloer

/-- The diagram of genus one of the three-sphere with one crossing: a meridian and a longitude
of the torus. Each of the two circles is a single arc from the crossing to itself. -/
def torusEdge : Fin 1 × ZMod 4 → Fin 1 × ZMod 4 := fun d => (d.1, d.2 + 2)

/-- A diagram of genus one of the three-sphere with three crossings: the meridian and a
longitude pushed across it by a finger move. The complement of the circles consists of two
bigons and an octagon. -/
def fingerEdge : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (0, 0) => (1, 2)
  | (1, 2) => (0, 0)
  | (1, 0) => (2, 2)
  | (2, 2) => (1, 0)
  | (2, 0) => (0, 2)
  | (0, 2) => (2, 0)
  | (0, 1) => (1, 1)
  | (1, 1) => (0, 1)
  | (1, 3) => (2, 3)
  | (2, 3) => (1, 3)
  | (2, 1) => (0, 3)
  | (0, 3) => (2, 1)

/-- The corners of the octagon of `fingerEdge`. -/
def fingerBase : Finset (Fin 3 × ZMod 4) :=
  {(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (2, 0), (2, 1), (2, 3)}

/-- A diagram of genus one of the product of the circle and the two-sphere: two isotopic
circles on the torus that cross twice. The complement of the circles consists of two bigons and
an annulus. -/
def productEdge : Fin 2 × ZMod 4 → Fin 2 × ZMod 4
  | (0, 0) => (1, 2)
  | (1, 2) => (0, 0)
  | (1, 0) => (0, 2)
  | (0, 2) => (1, 0)
  | (0, 1) => (1, 1)
  | (1, 1) => (0, 1)
  | (0, 3) => (1, 3)
  | (1, 3) => (0, 3)

/-- The corners of the annulus of `productEdge`: two on each of its two boundary circuits. -/
def productBase : Finset (Fin 2 × ZMod 4) := {(0, 1), (1, 0), (0, 3), (1, 2)}

/-- The diagram of genus one of the lens space `L(p, q)`: the lower circle is the meridian, the
upper circle winds `p` times along it and `q` times across it. The crossings are numbered along
the lower circle, and the upper circle runs from the crossing `k` to the crossing `k + q`. The
complement of the circles consists of `p` squares. -/
def lensEdge (p : ℕ) [NeZero p] (q : Fin p) : Fin p × ZMod 4 → Fin p × ZMod 4
  | (k, 0) => (k + 1, 2)
  | (k, 2) => (k - 1, 0)
  | (k, 1) => (k + q, 3)
  | (k, 3) => (k - q, 1)

/-- The corners of the four squares of `lensEdge 10 3` around the crossing `4`. -/
def lensBlock : Finset (Fin 10 × ZMod 4) :=
  {(0, 0), (1, 1), (4, 2), (3, 3), (1, 0), (2, 1), (5, 2), (4, 3),
    (3, 0), (4, 1), (7, 2), (6, 3), (4, 0), (5, 1), (8, 2), (7, 3)}

/-- A diagram of genus one of the three-sphere with five crossings, all on the one lower and the
one upper circle. The complement of the circles consists of two bigons, two squares and an
octagon; each bigon shares an arc with each square. -/
def nestedEdge : Fin 5 × ZMod 4 → Fin 5 × ZMod 4
  | (0, 0) => (1, 0)
  | (1, 0) => (0, 0)
  | (0, 2) => (2, 0)
  | (2, 0) => (0, 2)
  | (1, 2) => (3, 0)
  | (3, 0) => (1, 2)
  | (2, 2) => (4, 0)
  | (4, 0) => (2, 2)
  | (3, 2) => (4, 2)
  | (4, 2) => (3, 2)
  | (0, 1) => (1, 1)
  | (1, 1) => (0, 1)
  | (0, 3) => (3, 1)
  | (3, 1) => (0, 3)
  | (1, 3) => (2, 1)
  | (2, 1) => (1, 3)
  | (2, 3) => (4, 3)
  | (4, 3) => (2, 3)
  | (3, 3) => (4, 1)
  | (4, 1) => (3, 3)

/-- The corners of the octagon of `nestedEdge`. -/
def nestedBase : Finset (Fin 5 × ZMod 4) :=
  {(0, 0), (1, 3), (2, 0), (0, 1), (1, 0), (0, 3), (3, 0), (1, 1)}

/-- A diagram of genus two of the three-sphere with five crossings. The lower circle `0` passes
through the crossings `0` and `1`, the lower circle `1` through `2`, `3` and `4`; the upper
circle `0` passes through `0` and `2`, the upper circle `1` through `1`, `3` and `4`. The
complement of the circles consists of two squares and a region with twelve corners. -/
def doubleEdge : Fin 5 × ZMod 4 → Fin 5 × ZMod 4
  | (0, 0) => (1, 0)
  | (1, 0) => (0, 0)
  | (0, 2) => (1, 2)
  | (1, 2) => (0, 2)
  | (2, 0) => (3, 0)
  | (3, 0) => (2, 0)
  | (2, 2) => (4, 0)
  | (4, 0) => (2, 2)
  | (3, 2) => (4, 2)
  | (4, 2) => (3, 2)
  | (0, 1) => (2, 1)
  | (2, 1) => (0, 1)
  | (0, 3) => (2, 3)
  | (2, 3) => (0, 3)
  | (1, 1) => (3, 1)
  | (3, 1) => (1, 1)
  | (1, 3) => (4, 1)
  | (4, 1) => (1, 3)
  | (3, 3) => (4, 3)
  | (4, 3) => (3, 3)

/-- The circles through each crossing of `doubleEdge`: `doubleCirc (p, false)` is the lower
circle through the crossing `p`, and `doubleCirc (p, true)` the upper circle. -/
def doubleCirc : Fin 5 × Bool → Fin 2
  | (0, false) => 0
  | (1, false) => 0
  | (2, false) => 1
  | (3, false) => 1
  | (4, false) => 1
  | (0, true) => 0
  | (1, true) => 1
  | (2, true) => 0
  | (3, true) => 1
  | (4, true) => 1

/-- The corners of the region with twelve corners of `doubleEdge`. -/
def doubleBase : Finset (Fin 5 × ZMod 4) :=
  {(0, 1), (2, 0), (3, 3), (4, 2), (3, 1), (1, 0), (0, 3), (2, 2), (4, 3), (3, 2), (4, 1), (1, 2)}

end HeegaardFloer
