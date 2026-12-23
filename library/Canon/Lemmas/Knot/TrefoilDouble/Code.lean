/-
A diagram code of the twice twisted positive Whitehead double of the right-handed trefoil.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.PlanarTable
import Canon.Lemmas.Lee.CircleTable

/-!
# A code of the twice twisted double of the trefoil

The trefoil is drawn as the closure of the cube of the generator on two strands, of writhe three,
and two oppositely directed copies of it are joined by a clasp.  The crossings are numbered as
follows.

* `4 q + 2 a + b`, for a crossing `q` of the trefoil and `a, b ∈ {0, 1}`: the copy `a` of the
  branch through the darts `0` and `2` of `q` meets the copy `b` of the other branch; the darts
  keep their places, and the copy `1` runs backwards.
* `12` and `13`: the left-handed full twist of the two copies that makes up for the writhe, one
  crossing before the first crossing of the trefoil and one after the last.
* `14` and `15`: the clasp.

## Main definitions

* `Knot.TrefoilDouble.code`: the code; `Knot.TrefoilDouble.direction`: its direction.
* `Knot.TrefoilDouble.numbering`, `Knot.TrefoilDouble.mirrorNumbering`: its numberings of darts.
-/

namespace Knot.TrefoilDouble

open Diagram

/-- The table of the arcs. -/
def arcs : Fin 16 → Fin 4 → Fin 16 × ZMod 4 :=
  ![![(13, 3), (8, 0), (1, 0), (2, 1)], ![(0, 2), (10, 0), (10, 3), (3, 1)],
    ![(13, 0), (0, 3), (3, 0), (5, 2)], ![(2, 2), (1, 3), (11, 3), (7, 2)],
    ![(8, 1), (12, 0), (5, 0), (6, 1)], ![(4, 2), (12, 3), (2, 3), (7, 1)],
    ![(9, 1), (4, 3), (7, 0), (9, 2)], ![(6, 2), (5, 3), (3, 3), (11, 2)],
    ![(0, 1), (4, 0), (9, 0), (10, 1)], ![(8, 2), (6, 0), (6, 3), (11, 1)],
    ![(1, 1), (8, 3), (11, 0), (1, 2)], ![(10, 2), (9, 3), (7, 3), (3, 2)],
    ![(4, 1), (15, 3), (14, 0), (5, 1)], ![(2, 0), (14, 3), (15, 0), (0, 0)],
    ![(12, 2), (15, 2), (15, 1), (13, 1)], ![(13, 2), (14, 2), (14, 1), (12, 1)]]

/-- The strand through the darts `1` and `3` is the upper one exactly at the first twelve
crossings. -/
def upper (c : Fin 16) : Bool := decide (c.val < 12)

/-- The table of the arcs followed by a quarter turn, on the numbers of the darts. -/
def faceStep (i : ℕ) : ℕ :=
  (0xcbaef7dbeff307de095b9f123dc92b1ed806b98663aa5442bcc51b9dd426788c13695c627ec10b5cd0353a8a43285874 >>> (6 * i)) % 64

/-- A step towards the crossing `0` along an arc. -/
def rootStep : Fin 16 → Fin 16 :=
  ![0, 0, 0, 1, 8, 2, 4, 3, 0, 8, 1, 3, 5, 0, 13, 13]

/-- The code of the double. -/
def code : PD :=
  haveI : Fact (IsPlanarPairing fun d : Fin 16 × ZMod 4 => arcs d.1 d.2) :=
    ⟨isPlanarPairing_of_natTable (by decide +kernel) faceStep (by decide +kernel) (by decide +kernel)
      rootStep 0 3 (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨16, fun d => arcs d.1 d.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd upper, PD.overOfOdd_rot _, 0⟩

/-- The direction of the code along the double. -/
def direction : code.Orientation where
  out d := decide (d.2 = (![0, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1, 0, 0, 0, 0] : Fin 16 → ZMod 4) d.1 ∨
    d.2 = (![3, 1, 3, 2, 3, 1, 3, 2, 3, 1, 3, 2, 1, 1, 1, 1] : Fin 16 → ZMod 4) d.1)
  out_edge := by decide +kernel
  out_opp := by decide +kernel
  loopDir k := k.elim0

/-- The arcs on the numbers of the darts. -/
def edgeNum (i : ℕ) : ℕ :=
  (0xc79eb6d7dfb203cec8578fd139f9ea1ac8c5b5b622a64401b8f5da99c4e574bcd2654c217af1ca58c0f436ba02244837 >>> (6 * i)) % 64

/-- The numbering of the code. -/
def numbering : KhovanovB.Numbering code where
  edge := edgeNum
  over := fun i => decide (i % 2 = 1) == decide (i < 48)
  edge_eq := by decide +kernel
  over_eq := by decide +kernel
  loops_eq := rfl

/-- The numbering of the mirrored code. -/
def mirrorNumbering : KhovanovB.Numbering code.mirror where
  edge := edgeNum
  over := fun i => !(decide (i % 2 = 1) == decide (i < 48))
  edge_eq := by decide +kernel
  over_eq := by decide +kernel
  loops_eq := rfl

/-- The direction on the mirrored code. -/
def mirrorDirection : code.mirror.Orientation :=
  ⟨direction.out, direction.out_edge, direction.out_opp, direction.loopDir⟩

end Knot.TrefoilDouble
