/-
The code of the two positions of S_M.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.Diagram.PlanarTable

/-!
# The code of the two positions of `S_M`

## Main definitions and results

* `Kirby.ExoticTrace.Chain.tripleMJoinCode`: the code.
-/

open Diagram

namespace Kirby.ExoticTrace.Chain

/-- The arcs of the code of the two positions of `S_M`. -/
def tripleMJoinArcs : Fin 11 → ZMod 4 → Fin 11 × ZMod 4 :=
  ![![(1, 0), (2, 0), (2, 3), (3, 0)], ![(0, 0), (4, 0), (5, 0), (6, 0)],
   ![(0, 1), (6, 3), (7, 1), (0, 2)], ![(0, 3), (7, 0), (7, 3), (8, 0)],
   ![(1, 1), (8, 3), (9, 1), (9, 0)], ![(1, 2), (9, 3), (10, 1), (10, 0)],
   ![(1, 3), (10, 3), (8, 2), (2, 1)], ![(3, 1), (2, 2), (8, 1), (3, 2)],
   ![(3, 3), (7, 2), (6, 2), (4, 1)], ![(4, 3), (4, 2), (10, 2), (5, 1)],
   ![(5, 3), (5, 2), (9, 2), (6, 1)]]

/-- A map of the crossings along arcs towards the crossing `6`. -/
def tripleMJoinTowards : Fin 11 → Fin 11 :=
  ![1, 6, 6, 8, 1, 1, 6, 8, 6, 10, 6]

/-- The table of the arcs read on the numbers of the darts, followed by a quarter turn. -/
def tripleMJoinFaceStep (j : ℕ) : ℕ :=
  ([
    5, 9, 8, 13, 1, 17, 21, 25, 2, 24, 30, 3, 0, 29, 28, 33, 6, 32, 38, 37, 7, 36, 42, 41, 4,
     40, 35, 10, 14, 11, 34, 15, 12, 31, 27, 18, 16, 19, 43, 22, 20, 23, 39, 26] : List ℕ).getD j 0

/-- The code of the two positions of `S_M`, with 11 crossings. -/
def tripleMJoinCode : Diagram.PD :=
  haveI : Fact (Diagram.IsPlanarPairing fun d : Fin 11 × ZMod 4 => tripleMJoinArcs d.1 d.2) :=
    ⟨Diagram.isPlanarPairing_of_natTable (by decide +kernel) tripleMJoinFaceStep
      (by decide +kernel) (by decide +kernel) tripleMJoinTowards 6 2
      (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨11, fun d => tripleMJoinArcs d.1 d.2, by decide +kernel, by decide +kernel,
    Diagram.PD.overOfOdd fun _ => true, Diagram.PD.overOfOdd_rot _, 0⟩

end Kirby.ExoticTrace.Chain
