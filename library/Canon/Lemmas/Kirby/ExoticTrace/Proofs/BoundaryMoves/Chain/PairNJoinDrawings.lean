/-
Drawings of the code of S_N blown down along D and the position of L_N.
-/
import Canon.Lemmas.Diagram.NumberedUnique.IntegerPolygons
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Chain.Regular
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.PairNJoinCode
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.PairNJoinRuns

/-!
# Drawings of the code of `S_N` blown down along `D` and the position of `L_N`

## Main definitions and results

* `Kirby.ExoticTrace.Chain.draws_pairNJoinLeft`, `Kirby.ExoticTrace.Chain.draws_pairNJoinRight`:
  the drawings.
-/

open Knot.PolygonChain

namespace Kirby.ExoticTrace.Chain

/-- The numbers of edges, less one, of the drawing `pairNJoinLeftEnd`. -/
abbrev pairNJoinLeftSize : Fin 2 → ℕ := ![55, 14]

/-- The vertices of the drawing `pairNJoinLeftEnd`. -/
def pairNJoinLeftPoint (j : Fin 2) (i : Fin (pairNJoinLeftSize j + 1)) : Point :=
  (pairNJoinLeftEnd.getD j []).getD i (0, 0, 0)

/-- The lower passages in the drawing `pairNJoinLeftEnd`. -/
def pairNJoinLeftUnder :
    Fin pairNJoinCode.numCrossings → Σ j : Fin 2, Fin (pairNJoinLeftSize j + 1) :=
  ![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 50⟩, ⟨0, 43⟩, ⟨0, 19⟩, ⟨1, 5⟩, ⟨0, 26⟩, ⟨1, 0⟩, ⟨0, 52⟩, ⟨0, 32⟩, ⟨0, 8⟩,
   ⟨1, 10⟩, ⟨0, 13⟩, ⟨0, 37⟩]

/-- The upper passages in the drawing `pairNJoinLeftEnd`. -/
def pairNJoinLeftOver :
    Fin pairNJoinCode.numCrossings → Σ j : Fin 2, Fin (pairNJoinLeftSize j + 1) :=
  ![⟨0, 46⟩, ⟨0, 23⟩, ⟨0, 30⟩, ⟨0, 6⟩, ⟨1, 7⟩, ⟨0, 54⟩, ⟨1, 3⟩, ⟨0, 28⟩, ⟨1, 13⟩, ⟨0, 15⟩,
   ⟨0, 40⟩, ⟨0, 17⟩, ⟨0, 35⟩, ⟨0, 10⟩]

/-- The directions in the drawing `pairNJoinLeftEnd`. -/
def pairNJoinLeftSign : Fin pairNJoinCode.numCrossings → ℤˣ :=
  ![-1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, -1, 1, 1]

set_option maxRecDepth 100000 in
/-- The polygons at the end of the moves draw the code. -/
theorem draws_pairNJoinLeft :
    Diagram.IntPolygons.Draws pairNJoinCode pairNJoinLeftPoint pairNJoinLeftUnder pairNJoinLeftOver
      pairNJoinLeftSign where
  horizontal := by decide +kernel
  apart := Diagram.IntPolygons.apart_of_apartPairsB (by decide +kernel)
  crossing := by decide +kernel
  injective := by unfold Function.Injective; decide +kernel
  next := by decide +kernel
  covered := by decide +kernel
  loops := by decide +kernel

/-- The numbers of edges, less one, of the drawing `pairNJoinRightEnd`. -/
abbrev pairNJoinRightSize : Fin 2 → ℕ := ![14, 55]

/-- The vertices of the drawing `pairNJoinRightEnd`. -/
def pairNJoinRightPoint (j : Fin 2) (i : Fin (pairNJoinRightSize j + 1)) : Point :=
  (pairNJoinRightEnd.getD j []).getD i (0, 0, 0)

/-- The lower passages in the drawing `pairNJoinRightEnd`. -/
def pairNJoinRightUnder :
    Fin pairNJoinCode.numCrossings → Σ j : Fin 2, Fin (pairNJoinRightSize j + 1) :=
  ![⟨1, 35⟩, ⟨1, 31⟩, ⟨1, 25⟩, ⟨1, 18⟩, ⟨1, 53⟩, ⟨0, 6⟩, ⟨1, 3⟩, ⟨0, 0⟩, ⟨1, 27⟩, ⟨1, 10⟩,
   ⟨1, 40⟩, ⟨0, 11⟩, ⟨1, 46⟩, ⟨1, 14⟩]

/-- The upper passages in the drawing `pairNJoinRightEnd`. -/
def pairNJoinRightOver :
    Fin pairNJoinCode.numCrossings → Σ j : Fin 2, Fin (pairNJoinRightSize j + 1) :=
  ![⟨1, 21⟩, ⟨1, 0⟩, ⟨1, 8⟩, ⟨1, 37⟩, ⟨0, 8⟩, ⟨1, 29⟩, ⟨0, 4⟩, ⟨1, 6⟩, ⟨0, 13⟩, ⟨1, 49⟩, ⟨1, 16⟩,
   ⟨1, 51⟩, ⟨1, 12⟩, ⟨1, 43⟩]

/-- The directions in the drawing `pairNJoinRightEnd`. -/
def pairNJoinRightSign : Fin pairNJoinCode.numCrossings → ℤˣ :=
  ![-1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, -1, 1, 1]

set_option maxRecDepth 100000 in
/-- The polygons at the end of the moves draw the code. -/
theorem draws_pairNJoinRight :
    Diagram.IntPolygons.Draws pairNJoinCode pairNJoinRightPoint pairNJoinRightUnder
        pairNJoinRightOver
      pairNJoinRightSign where
  horizontal := by decide +kernel
  apart := Diagram.IntPolygons.apart_of_apartPairsB (by decide +kernel)
  crossing := by decide +kernel
  injective := by unfold Function.Injective; decide +kernel
  next := by decide +kernel
  covered := by decide +kernel
  loops := by decide +kernel

end Kirby.ExoticTrace.Chain
