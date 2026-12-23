/-
The code of S_M blown down along D and the position of L_M.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.Diagram.PlanarTable

/-!
# The code of `S_M` blown down along `D` and the position of `L_M`

## Main definitions and results

* `Kirby.ExoticTrace.Chain.pairMJoinCode`: the code.
-/

open Diagram

namespace Kirby.ExoticTrace.Chain

/-- The arcs of the code of `S_M` blown down along `D` and the position of `L_M`. -/
def pairMJoinArcs : Fin 7 → ZMod 4 → Fin 7 × ZMod 4 :=
  ![![(1, 1), (2, 0), (2, 3), (1, 2)], ![(3, 1), (0, 0), (0, 3), (3, 2)],
   ![(0, 1), (4, 0), (5, 1), (0, 2)], ![(4, 1), (1, 0), (1, 3), (6, 0)],
   ![(2, 1), (3, 0), (6, 3), (5, 2)], ![(6, 1), (2, 2), (4, 3), (6, 2)],
   ![(3, 3), (5, 0), (5, 3), (4, 2)]]

/-- A map of the crossings along arcs towards the crossing `2`. -/
def pairMJoinTowards : Fin 7 → Fin 7 :=
  ![2, 0, 2, 4, 2, 2, 4]

/-- The table of the arcs read on the numbers of the darts, followed by a quarter turn. -/
def pairMJoinFaceStep (j : ℕ) : ℕ :=
  ([
    6, 9, 8, 7, 14, 1, 0, 15, 2, 17, 22, 3, 18, 5, 4, 25, 10, 13, 24, 23, 26, 11, 16, 27, 12,
     21, 20, 19] : List ℕ).getD j 0

/-- The code of `S_M` blown down along `D` and the position of `L_M`, with 7 crossings. -/
def pairMJoinCode : Diagram.PD :=
  haveI : Fact (Diagram.IsPlanarPairing fun d : Fin 7 × ZMod 4 => pairMJoinArcs d.1 d.2) :=
    ⟨Diagram.isPlanarPairing_of_natTable (by decide +kernel) pairMJoinFaceStep
      (by decide +kernel) (by decide +kernel) pairMJoinTowards 2 2
      (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨7, fun d => pairMJoinArcs d.1 d.2, by decide +kernel, by decide +kernel,
    Diagram.PD.overOfOdd fun _ => true, Diagram.PD.overOfOdd_rot _, 0⟩

end Kirby.ExoticTrace.Chain
