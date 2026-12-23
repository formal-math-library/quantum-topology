/-
Drawings of the code of the two positions of S_N.
-/
import Canon.Lemmas.Diagram.NumberedUnique.IntegerPolygons
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Chain.Regular
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.TripleNJoinCode
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.TripleNJoinRuns

/-!
# Drawings of the code of the two positions of `S_N`

## Main definitions and results

* `Kirby.ExoticTrace.Chain.draws_tripleNJoinLeft`,
  `Kirby.ExoticTrace.Chain.draws_tripleNJoinRight`: the drawings.
-/

open Knot.PolygonChain

namespace Kirby.ExoticTrace.Chain

/-- The numbers of edges, less one, of the drawing `tripleNJoinLeftEnd`. -/
abbrev tripleNJoinLeftSize : Fin 3 → ℕ := ![18, 29, 18]

/-- The vertices of the drawing `tripleNJoinLeftEnd`. -/
def tripleNJoinLeftPoint (j : Fin 3) (i : Fin (tripleNJoinLeftSize j + 1)) : Point :=
  (tripleNJoinLeftEnd.getD j []).getD i (0, 0, 0)

/-- The lower passages in the drawing `tripleNJoinLeftEnd`. -/
def tripleNJoinLeftUnder :
    Fin tripleNJoinCode.numCrossings → Σ j : Fin 3, Fin (tripleNJoinLeftSize j + 1) :=
  ![⟨0, 3⟩, ⟨0, 5⟩, ⟨2, 0⟩, ⟨2, 15⟩, ⟨2, 12⟩, ⟨1, 8⟩, ⟨2, 8⟩, ⟨2, 4⟩, ⟨1, 16⟩, ⟨0, 14⟩, ⟨1, 28⟩,
   ⟨1, 22⟩, ⟨0, 12⟩, ⟨1, 3⟩]

/-- The upper passages in the drawing `tripleNJoinLeftEnd`. -/
def tripleNJoinLeftOver :
    Fin tripleNJoinCode.numCrossings → Σ j : Fin 3, Fin (tripleNJoinLeftSize j + 1) :=
  ![⟨2, 17⟩, ⟨1, 10⟩, ⟨0, 0⟩, ⟨1, 12⟩, ⟨0, 7⟩, ⟨2, 10⟩, ⟨0, 17⟩, ⟨1, 25⟩, ⟨0, 9⟩, ⟨1, 5⟩, ⟨2, 6⟩,
   ⟨1, 0⟩, ⟨1, 18⟩, ⟨1, 20⟩]

/-- The directions in the drawing `tripleNJoinLeftEnd`. -/
def tripleNJoinLeftSign : Fin tripleNJoinCode.numCrossings → ℤˣ :=
  ![1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1]

set_option maxRecDepth 100000 in
/-- The polygons at the end of the moves draw the code. -/
theorem draws_tripleNJoinLeft :
    Diagram.IntPolygons.Draws tripleNJoinCode tripleNJoinLeftPoint tripleNJoinLeftUnder
        tripleNJoinLeftOver
      tripleNJoinLeftSign where
  horizontal := by decide +kernel
  apart := Diagram.IntPolygons.apart_of_apartPairsB (by decide +kernel)
  crossing := by decide +kernel
  injective := by unfold Function.Injective; decide +kernel
  next := by decide +kernel
  covered := by decide +kernel
  loops := by decide +kernel

/-- The numbers of edges, less one, of the drawing `tripleNJoinRightEnd`. -/
abbrev tripleNJoinRightSize : Fin 3 → ℕ := ![28, 18, 19]

/-- The vertices of the drawing `tripleNJoinRightEnd`. -/
def tripleNJoinRightPoint (j : Fin 3) (i : Fin (tripleNJoinRightSize j + 1)) : Point :=
  (tripleNJoinRightEnd.getD j []).getD i (0, 0, 0)

/-- The lower passages in the drawing `tripleNJoinRightEnd`. -/
def tripleNJoinRightUnder :
    Fin tripleNJoinCode.numCrossings → Σ j : Fin 3, Fin (tripleNJoinRightSize j + 1) :=
  ![⟨2, 0⟩, ⟨2, 18⟩, ⟨1, 16⟩, ⟨1, 12⟩, ⟨1, 9⟩, ⟨0, 25⟩, ⟨1, 5⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨2, 8⟩, ⟨0, 16⟩,
   ⟨0, 10⟩, ⟨2, 10⟩, ⟨0, 21⟩]

/-- The upper passages in the drawing `tripleNJoinRightEnd`. -/
def tripleNJoinRightOver :
    Fin tripleNJoinCode.numCrossings → Σ j : Fin 3, Fin (tripleNJoinRightSize j + 1) :=
  ![⟨1, 14⟩, ⟨0, 27⟩, ⟨2, 4⟩, ⟨0, 0⟩, ⟨2, 16⟩, ⟨1, 7⟩, ⟨2, 6⟩, ⟨0, 14⟩, ⟨2, 14⟩, ⟨0, 23⟩, ⟨1, 3⟩,
   ⟨0, 18⟩, ⟨0, 6⟩, ⟨0, 8⟩]

/-- The directions in the drawing `tripleNJoinRightEnd`. -/
def tripleNJoinRightSign : Fin tripleNJoinCode.numCrossings → ℤˣ :=
  ![-1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1]

set_option maxRecDepth 100000 in
/-- The polygons at the end of the moves draw the code. -/
theorem draws_tripleNJoinRight :
    Diagram.IntPolygons.Draws tripleNJoinCode tripleNJoinRightPoint tripleNJoinRightUnder
        tripleNJoinRightOver
      tripleNJoinRightSign where
  horizontal := by decide +kernel
  apart := Diagram.IntPolygons.apart_of_apartPairsB (by decide +kernel)
  crossing := by decide +kernel
  injective := by unfold Function.Injective; decide +kernel
  next := by decide +kernel
  covered := by decide +kernel
  loops := by decide +kernel

end Kirby.ExoticTrace.Chain
