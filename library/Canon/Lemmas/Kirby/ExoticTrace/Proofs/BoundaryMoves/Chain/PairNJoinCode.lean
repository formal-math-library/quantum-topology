/-
The code of S_N blown down along D and the position of L_N.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.Diagram.PlanarTable

/-!
# The code of `S_N` blown down along `D` and the position of `L_N`

## Main definitions and results

* `Kirby.ExoticTrace.Chain.pairNJoinCode`: the code.
-/

open Diagram

namespace Kirby.ExoticTrace.Chain

/-- The arcs of the code of `S_N` blown down along `D` and the position of `L_N`. -/
def pairNJoinArcs : Fin 14 → ZMod 4 → Fin 14 × ZMod 4 :=
  ![![(1, 0), (2, 0), (3, 1), (3, 0)], ![(0, 0), (4, 0), (5, 1), (6, 0)],
   ![(0, 1), (7, 1), (8, 0), (9, 0)], ![(0, 3), (0, 2), (10, 1), (10, 0)],
   ![(1, 1), (11, 0), (11, 3), (5, 2)], ![(6, 1), (1, 2), (4, 3), (8, 2)],
   ![(1, 3), (5, 0), (7, 3), (7, 2)], ![(8, 1), (2, 1), (6, 3), (6, 2)],
   ![(2, 2), (7, 0), (5, 3), (11, 2)], ![(2, 3), (11, 1), (12, 1), (12, 0)],
   ![(3, 3), (3, 2), (13, 1), (13, 0)], ![(4, 1), (9, 1), (8, 3), (4, 2)],
   ![(9, 3), (9, 2), (13, 3), (13, 2)], ![(10, 3), (10, 2), (12, 3), (12, 2)]]

/-- A map of the crossings along arcs towards the crossing `0`. -/
def pairNJoinTowards : Fin 14 → Fin 14 :=
  ![0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 9, 10]

/-- The table of the arcs read on the numbers of the darts, followed by a quarter turn. -/
def pairNJoinFaceStep (j : ℕ) : ℕ :=
  ([
    5, 9, 14, 13, 1, 17, 22, 25, 2, 30, 33, 37, 0, 3, 42, 41, 6, 45, 44, 23, 26, 7, 16, 35, 4,
     21, 28, 31, 34, 10, 24, 27, 11, 29, 20, 47, 8, 46, 50, 49, 12, 15, 54, 53, 18, 38, 32, 19,
     36, 39, 52, 55, 40, 43, 48, 51] : List ℕ).getD j 0

/-- The code of `S_N` blown down along `D` and the position of `L_N`, with 14 crossings. -/
def pairNJoinCode : Diagram.PD :=
  haveI : Fact (Diagram.IsPlanarPairing fun d : Fin 14 × ZMod 4 => pairNJoinArcs d.1 d.2) :=
    ⟨Diagram.isPlanarPairing_of_natTable (by decide +kernel) pairNJoinFaceStep
      (by decide +kernel) (by decide +kernel) pairNJoinTowards 0 3
      (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨14, fun d => pairNJoinArcs d.1 d.2, by decide +kernel, by decide +kernel,
    Diagram.PD.overOfOdd fun _ => true, Diagram.PD.overOfOdd_rot _, 0⟩

end Kirby.ExoticTrace.Chain
