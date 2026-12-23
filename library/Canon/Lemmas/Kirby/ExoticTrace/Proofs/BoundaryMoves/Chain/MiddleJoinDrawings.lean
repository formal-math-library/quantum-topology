/-
Drawings of the code of the two links left by the circles C.
-/
import Canon.Lemmas.Diagram.NumberedUnique.IntegerPolygons
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Chain.Regular
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.MiddleJoinCode
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.MiddleJoinRuns

/-!
# Drawings of the code of the two links left by the circles `C`

## Main definitions and results

* `Kirby.ExoticTrace.Chain.draws_middleJoinLeft`, `Kirby.ExoticTrace.Chain.draws_middleJoinRight`:
  the drawings.
-/

open Knot.PolygonChain

namespace Kirby.ExoticTrace.Chain

/-- The numbers of edges, less one, of the drawing `middleJoinLeftEnd`. -/
abbrev middleJoinLeftSize : Fin 2 → ℕ := ![30, 14]

/-- The vertices of the drawing `middleJoinLeftEnd`. -/
def middleJoinLeftPoint (j : Fin 2) (i : Fin (middleJoinLeftSize j + 1)) : Point :=
  (middleJoinLeftEnd.getD j []).getD i (0, 0, 0)

/-- The lower passages in the drawing `middleJoinLeftEnd`. -/
def middleJoinLeftUnder :
    Fin middleJoinCode.numCrossings → Σ j : Fin 2, Fin (middleJoinLeftSize j + 1) :=
  ![⟨0, 15⟩, ⟨0, 18⟩, ⟨1, 3⟩, ⟨0, 28⟩, ⟨0, 3⟩, ⟨0, 24⟩, ⟨0, 10⟩, ⟨1, 10⟩, ⟨1, 13⟩]

/-- The upper passages in the drawing `middleJoinLeftEnd`. -/
def middleJoinLeftOver :
    Fin middleJoinCode.numCrossings → Σ j : Fin 2, Fin (middleJoinLeftSize j + 1) :=
  ![⟨1, 5⟩, ⟨0, 26⟩, ⟨0, 12⟩, ⟨1, 8⟩, ⟨0, 21⟩, ⟨0, 5⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩]

/-- The directions in the drawing `middleJoinLeftEnd`. -/
def middleJoinLeftSign : Fin middleJoinCode.numCrossings → ℤˣ :=
  ![1, -1, 1, -1, 1, 1, 1, -1, 1]

set_option maxRecDepth 100000 in
/-- The polygons at the end of the moves draw the code. -/
theorem draws_middleJoinLeft :
    Diagram.IntPolygons.Draws middleJoinCode middleJoinLeftPoint middleJoinLeftUnder
        middleJoinLeftOver
      middleJoinLeftSign where
  horizontal := by decide +kernel
  apart := Diagram.IntPolygons.apart_of_apartPairsB (by decide +kernel)
  crossing := by decide +kernel
  injective := by unfold Function.Injective; decide +kernel
  next := by decide +kernel
  covered := by decide +kernel
  loops := by decide +kernel

/-- The numbers of edges, less one, of the drawing `middleJoinRightEnd`. -/
abbrev middleJoinRightSize : Fin 2 → ℕ := ![30, 16]

/-- The vertices of the drawing `middleJoinRightEnd`. -/
def middleJoinRightPoint (j : Fin 2) (i : Fin (middleJoinRightSize j + 1)) : Point :=
  (middleJoinRightEnd.getD j []).getD i (0, 0, 0)

/-- The lower passages in the drawing `middleJoinRightEnd`. -/
def middleJoinRightUnder :
    Fin middleJoinCode.numCrossings → Σ j : Fin 2, Fin (middleJoinRightSize j + 1) :=
  ![⟨0, 6⟩, ⟨0, 4⟩, ⟨1, 0⟩, ⟨0, 24⟩, ⟨0, 17⟩, ⟨0, 28⟩, ⟨0, 10⟩, ⟨1, 10⟩, ⟨1, 6⟩]

/-- The upper passages in the drawing `middleJoinRightEnd`. -/
def middleJoinRightOver :
    Fin middleJoinCode.numCrossings → Σ j : Fin 2, Fin (middleJoinRightSize j + 1) :=
  ![⟨1, 14⟩, ⟨0, 26⟩, ⟨0, 8⟩, ⟨1, 12⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨1, 3⟩, ⟨0, 21⟩, ⟨0, 12⟩]

/-- The directions in the drawing `middleJoinRightEnd`. -/
def middleJoinRightSign : Fin middleJoinCode.numCrossings → ℤˣ :=
  ![-1, 1, -1, 1, -1, -1, -1, 1, -1]

set_option maxRecDepth 100000 in
/-- The polygons at the end of the moves draw the code. -/
theorem draws_middleJoinRight :
    Diagram.IntPolygons.Draws middleJoinCode middleJoinRightPoint middleJoinRightUnder
        middleJoinRightOver
      middleJoinRightSign where
  horizontal := by decide +kernel
  apart := Diagram.IntPolygons.apart_of_apartPairsB (by decide +kernel)
  crossing := by decide +kernel
  injective := by unfold Function.Injective; decide +kernel
  next := by decide +kernel
  covered := by decide +kernel
  loops := by decide +kernel

end Kirby.ExoticTrace.Chain
