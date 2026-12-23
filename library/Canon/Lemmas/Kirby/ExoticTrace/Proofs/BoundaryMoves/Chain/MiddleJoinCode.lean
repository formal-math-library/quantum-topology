/-
The code of the two links left by the circles C.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.Diagram.PlanarTable

/-!
# The code of the two links left by the circles `C`

## Main definitions and results

* `Kirby.ExoticTrace.Chain.middleJoinCode`: the code.
-/

open Diagram

namespace Kirby.ExoticTrace.Chain

/-- The arcs of the code of the two links left by the circles `C`. -/
def middleJoinArcs : Fin 9 → ZMod 4 → Fin 9 × ZMod 4 :=
  ![![(1, 0), (2, 0), (2, 3), (3, 1)], ![(0, 0), (3, 0), (4, 1), (5, 0)],
   ![(0, 1), (6, 0), (6, 3), (0, 2)], ![(1, 1), (0, 3), (7, 1), (7, 0)],
   ![(5, 1), (1, 2), (7, 3), (5, 2)], ![(1, 3), (4, 0), (4, 3), (8, 1)],
   ![(2, 1), (8, 0), (8, 3), (2, 2)], ![(3, 3), (3, 2), (8, 2), (4, 2)],
   ![(6, 1), (5, 3), (7, 2), (6, 2)]]

/-- A map of the crossings along arcs towards the crossing `0`. -/
def middleJoinTowards : Fin 9 → Fin 9 :=
  ![0, 0, 0, 0, 1, 1, 2, 3, 5]

/-- The table of the arcs read on the numbers of the darts, followed by a quarter turn. -/
def middleJoinFaceStep (j : ℕ) : ℕ :=
  ([
    5, 9, 8, 14, 1, 13, 18, 21, 2, 25, 24, 3, 6, 0, 30, 29, 22, 7, 28, 23, 4, 17, 16, 34, 10,
     33, 32, 11, 12, 15, 35, 19, 26, 20, 31, 27] : List ℕ).getD j 0

/-- The code of the two links left by the circles `C`, with 9 crossings. -/
def middleJoinCode : Diagram.PD :=
  haveI : Fact (Diagram.IsPlanarPairing fun d : Fin 9 × ZMod 4 => middleJoinArcs d.1 d.2) :=
    ⟨Diagram.isPlanarPairing_of_natTable (by decide +kernel) middleJoinFaceStep
      (by decide +kernel) (by decide +kernel) middleJoinTowards 0 3
      (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨9, fun d => middleJoinArcs d.1 d.2, by decide +kernel, by decide +kernel,
    Diagram.PD.overOfOdd fun _ => true, Diagram.PD.overOfOdd_rot _, 0⟩

end Kirby.ExoticTrace.Chain
