/-
Drawings of the code of S_M blown down along D and the position of L_M.
-/
import Canon.Lemmas.Diagram.NumberedUnique.IntegerPolygons
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Chain.Regular
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.PairMJoinCode
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.PairMJoinRuns

/-!
# Drawings of the code of `S_M` blown down along `D` and the position of `L_M`

## Main definitions and results

* `Kirby.ExoticTrace.Chain.draws_pairMJoinLeft`, `Kirby.ExoticTrace.Chain.draws_pairMJoinRight`:
  the drawings.
-/

open Knot.PolygonChain

namespace Kirby.ExoticTrace.Chain

/-- The numbers of edges, less one, of the drawing `pairMJoinLeftEnd`. -/
abbrev pairMJoinLeftSize : Fin 2 → ℕ := ![21, 14]

/-- The vertices of the drawing `pairMJoinLeftEnd`. -/
def pairMJoinLeftPoint (j : Fin 2) (i : Fin (pairMJoinLeftSize j + 1)) : Point :=
  (pairMJoinLeftEnd.getD j []).getD i (0, 0, 0)

/-- The lower passages in the drawing `pairMJoinLeftEnd`. -/
def pairMJoinLeftUnder :
    Fin pairMJoinCode.numCrossings → Σ j : Fin 2, Fin (pairMJoinLeftSize j + 1) :=
  ![⟨0, 0⟩, ⟨1, 3⟩, ⟨1, 13⟩, ⟨0, 17⟩, ⟨0, 5⟩, ⟨0, 11⟩, ⟨1, 7⟩]

/-- The upper passages in the drawing `pairMJoinLeftEnd`. -/
def pairMJoinLeftOver :
    Fin pairMJoinCode.numCrossings → Σ j : Fin 2, Fin (pairMJoinLeftSize j + 1) :=
  ![⟨1, 0⟩, ⟨0, 20⟩, ⟨0, 3⟩, ⟨1, 5⟩, ⟨0, 14⟩, ⟨1, 9⟩, ⟨0, 8⟩]

/-- The directions in the drawing `pairMJoinLeftEnd`. -/
def pairMJoinLeftSign : Fin pairMJoinCode.numCrossings → ℤˣ :=
  ![-1, 1, 1, -1, -1, -1, -1]

set_option maxRecDepth 100000 in
/-- The polygons at the end of the moves draw the code. -/
theorem draws_pairMJoinLeft :
    Diagram.IntPolygons.Draws pairMJoinCode pairMJoinLeftPoint pairMJoinLeftUnder pairMJoinLeftOver
      pairMJoinLeftSign where
  horizontal := by decide +kernel
  apart := Diagram.IntPolygons.apart_of_apartPairsB (by decide +kernel)
  crossing := by decide +kernel
  injective := by unfold Function.Injective; decide +kernel
  next := by decide +kernel
  covered := by decide +kernel
  loops := by decide +kernel

/-- The numbers of edges, less one, of the drawing `pairMJoinRightEnd`. -/
abbrev pairMJoinRightSize : Fin 2 → ℕ := ![19, 18]

/-- The vertices of the drawing `pairMJoinRightEnd`. -/
def pairMJoinRightPoint (j : Fin 2) (i : Fin (pairMJoinRightSize j + 1)) : Point :=
  (pairMJoinRightEnd.getD j []).getD i (0, 0, 0)

/-- The lower passages in the drawing `pairMJoinRightEnd`. -/
def pairMJoinRightUnder :
    Fin pairMJoinCode.numCrossings → Σ j : Fin 2, Fin (pairMJoinRightSize j + 1) :=
  ![⟨0, 16⟩, ⟨1, 10⟩, ⟨1, 4⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 5⟩, ⟨1, 16⟩]

/-- The upper passages in the drawing `pairMJoinRightEnd`. -/
def pairMJoinRightOver :
    Fin pairMJoinCode.numCrossings → Σ j : Fin 2, Fin (pairMJoinRightSize j + 1) :=
  ![⟨1, 7⟩, ⟨0, 18⟩, ⟨0, 14⟩, ⟨1, 13⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 7⟩]

/-- The directions in the drawing `pairMJoinRightEnd`. -/
def pairMJoinRightSign : Fin pairMJoinCode.numCrossings → ℤˣ :=
  ![1, 1, 1, 1, 1, 1, -1]

set_option maxRecDepth 100000 in
/-- The polygons at the end of the moves draw the code. -/
theorem draws_pairMJoinRight :
    Diagram.IntPolygons.Draws pairMJoinCode pairMJoinRightPoint pairMJoinRightUnder
        pairMJoinRightOver
      pairMJoinRightSign where
  horizontal := by decide +kernel
  apart := Diagram.IntPolygons.apart_of_apartPairsB (by decide +kernel)
  crossing := by decide +kernel
  injective := by unfold Function.Injective; decide +kernel
  next := by decide +kernel
  covered := by decide +kernel
  loops := by decide +kernel

end Kirby.ExoticTrace.Chain
