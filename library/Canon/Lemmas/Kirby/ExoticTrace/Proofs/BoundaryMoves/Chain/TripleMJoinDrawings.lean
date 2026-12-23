/-
Drawings of the code of the two positions of S_M.
-/
import Canon.Lemmas.Diagram.NumberedUnique.IntegerPolygons
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Chain.Regular
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.TripleMJoinCode
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.TripleMJoinRuns

/-!
# Drawings of the code of the two positions of `S_M`

## Main definitions and results

* `Kirby.ExoticTrace.Chain.draws_tripleMJoinLeft`,
  `Kirby.ExoticTrace.Chain.draws_tripleMJoinRight`: the drawings.
-/

open Knot.PolygonChain

namespace Kirby.ExoticTrace.Chain

/-- The numbers of edges, less one, of the drawing `tripleMJoinLeftEnd`. -/
abbrev tripleMJoinLeftSize : Fin 3 → ℕ := ![10, 31, 14]

/-- The vertices of the drawing `tripleMJoinLeftEnd`. -/
def tripleMJoinLeftPoint (j : Fin 3) (i : Fin (tripleMJoinLeftSize j + 1)) : Point :=
  (tripleMJoinLeftEnd.getD j []).getD i (0, 0, 0)

/-- The lower passages in the drawing `tripleMJoinLeftEnd`. -/
def tripleMJoinLeftUnder :
    Fin tripleMJoinCode.numCrossings → Σ j : Fin 3, Fin (tripleMJoinLeftSize j + 1) :=
  ![⟨2, 11⟩, ⟨2, 13⟩, ⟨0, 7⟩, ⟨0, 3⟩, ⟨1, 12⟩, ⟨2, 0⟩, ⟨1, 16⟩, ⟨1, 25⟩, ⟨1, 20⟩, ⟨1, 0⟩, ⟨1, 4⟩]

/-- The upper passages in the drawing `tripleMJoinLeftEnd`. -/
def tripleMJoinLeftOver :
    Fin tripleMJoinCode.numCrossings → Σ j : Fin 3, Fin (tripleMJoinLeftSize j + 1) :=
  ![⟨0, 5⟩, ⟨1, 14⟩, ⟨2, 8⟩, ⟨1, 22⟩, ⟨1, 30⟩, ⟨1, 6⟩, ⟨2, 5⟩, ⟨0, 0⟩, ⟨1, 28⟩, ⟨1, 8⟩, ⟨2, 3⟩]

/-- The directions in the drawing `tripleMJoinLeftEnd`. -/
def tripleMJoinLeftSign : Fin tripleMJoinCode.numCrossings → ℤˣ :=
  ![1, -1, -1, 1, 1, -1, -1, -1, 1, -1, 1]

set_option maxRecDepth 100000 in
/-- The polygons at the end of the moves draw the code. -/
theorem draws_tripleMJoinLeft :
    Diagram.IntPolygons.Draws tripleMJoinCode tripleMJoinLeftPoint tripleMJoinLeftUnder
        tripleMJoinLeftOver
      tripleMJoinLeftSign where
  horizontal := by decide +kernel
  apart := Diagram.IntPolygons.apart_of_apartPairsB (by decide +kernel)
  crossing := by decide +kernel
  injective := by unfold Function.Injective; decide +kernel
  next := by decide +kernel
  covered := by decide +kernel
  loops := by decide +kernel

/-- The numbers of edges, less one, of the drawing `tripleMJoinRightEnd`. -/
abbrev tripleMJoinRightSize : Fin 3 → ℕ := ![14, 32, 10]

/-- The vertices of the drawing `tripleMJoinRightEnd`. -/
def tripleMJoinRightPoint (j : Fin 3) (i : Fin (tripleMJoinRightSize j + 1)) : Point :=
  (tripleMJoinRightEnd.getD j []).getD i (0, 0, 0)

/-- The lower passages in the drawing `tripleMJoinRightEnd`. -/
def tripleMJoinRightUnder :
    Fin tripleMJoinCode.numCrossings → Σ j : Fin 3, Fin (tripleMJoinRightSize j + 1) :=
  ![⟨0, 4⟩, ⟨0, 6⟩, ⟨2, 0⟩, ⟨2, 6⟩, ⟨1, 22⟩, ⟨0, 8⟩, ⟨1, 18⟩, ⟨1, 8⟩, ⟨1, 13⟩, ⟨1, 0⟩, ⟨1, 30⟩]

/-- The upper passages in the drawing `tripleMJoinRightEnd`. -/
def tripleMJoinRightOver :
    Fin tripleMJoinCode.numCrossings → Σ j : Fin 3, Fin (tripleMJoinRightSize j + 1) :=
  ![⟨2, 9⟩, ⟨1, 20⟩, ⟨0, 0⟩, ⟨1, 11⟩, ⟨1, 3⟩, ⟨1, 27⟩, ⟨0, 13⟩, ⟨2, 4⟩, ⟨1, 5⟩, ⟨1, 25⟩, ⟨0, 10⟩]

/-- The directions in the drawing `tripleMJoinRightEnd`. -/
def tripleMJoinRightSign : Fin tripleMJoinCode.numCrossings → ℤˣ :=
  ![1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1]

set_option maxRecDepth 100000 in
/-- The polygons at the end of the moves draw the code. -/
theorem draws_tripleMJoinRight :
    Diagram.IntPolygons.Draws tripleMJoinCode tripleMJoinRightPoint tripleMJoinRightUnder
        tripleMJoinRightOver
      tripleMJoinRightSign where
  horizontal := by decide +kernel
  apart := Diagram.IntPolygons.apart_of_apartPairsB (by decide +kernel)
  crossing := by decide +kernel
  injective := by unfold Function.Injective; decide +kernel
  next := by decide +kernel
  covered := by decide +kernel
  loops := by decide +kernel

end Kirby.ExoticTrace.Chain
