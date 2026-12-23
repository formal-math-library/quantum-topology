/-
The code of the two positions of S_N.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.Diagram.PlanarTable

/-!
# The code of the two positions of `S_N`

## Main definitions and results

* `Kirby.ExoticTrace.Chain.tripleNJoinCode`: the code.
-/

open Diagram

namespace Kirby.ExoticTrace.Chain

/-- The arcs of the code of the two positions of `S_N`. -/
def tripleNJoinArcs : Fin 14 → ZMod 4 → Fin 14 × ZMod 4 :=
  ![![(1, 0), (2, 0), (2, 3), (3, 0)], ![(0, 0), (3, 3), (4, 1), (5, 0)],
   ![(0, 1), (6, 1), (7, 0), (0, 2)], ![(0, 3), (8, 0), (4, 2), (1, 1)],
   ![(5, 1), (1, 2), (3, 2), (8, 3)], ![(1, 3), (4, 0), (9, 1), (6, 2)],
   ![(10, 1), (2, 1), (5, 3), (9, 0)], ![(2, 2), (10, 0), (10, 3), (11, 0)],
   ![(3, 1), (12, 0), (12, 3), (4, 3)], ![(6, 3), (5, 2), (12, 2), (13, 0)],
   ![(7, 1), (6, 0), (11, 1), (7, 2)], ![(7, 3), (10, 2), (13, 3), (13, 2)],
   ![(8, 1), (13, 1), (9, 2), (8, 2)], ![(9, 3), (12, 1), (11, 3), (11, 2)]]

/-- A map of the crossings along arcs towards the crossing `2`. -/
def tripleNJoinTowards : Fin 14 → Fin 14 :=
  ![2, 0, 2, 0, 1, 6, 2, 2, 3, 6, 6, 7, 9, 9]

/-- The table of the arcs read on the numbers of the darts, followed by a quarter turn. -/
def tripleNJoinFaceStep (j : ℕ) : ℕ :=
  ([
    5, 9, 8, 13, 1, 12, 18, 21, 2, 26, 29, 3, 0, 33, 19, 6, 22, 7, 15, 32, 4, 17, 38, 27, 42,
     10, 20, 37, 11, 41, 40, 45, 14, 49, 48, 16, 24, 23, 51, 53, 30, 25, 46, 31, 28, 43, 52, 55,
     34, 54, 39, 35, 36, 50, 44, 47] : List ℕ).getD j 0

/-- The code of the two positions of `S_N`, with 14 crossings. -/
def tripleNJoinCode : Diagram.PD :=
  haveI : Fact (Diagram.IsPlanarPairing fun d : Fin 14 × ZMod 4 => tripleNJoinArcs d.1 d.2) :=
    ⟨Diagram.isPlanarPairing_of_natTable (by decide +kernel) tripleNJoinFaceStep
      (by decide +kernel) (by decide +kernel) tripleNJoinTowards 2 3
      (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨14, fun d => tripleNJoinArcs d.1 d.2, by decide +kernel, by decide +kernel,
    Diagram.PD.overOfOdd fun _ => true, Diagram.PD.overOfOdd_rot _, 0⟩

end Kirby.ExoticTrace.Chain
