/-
Words of chords between the edges of a closed curve: their chord diagram and their sign.
-/
import Canon.ChordDiagram.Endpoints

/-!
# Words of chords between the edges of a Morse knot

The critical points of the height cut a Morse knot into `c` edges, numbered along the knot.  A
word of `m` chords names, for each chord from the highest to the lowest, the two edges that it
joins.  The chord diagram of the word and its sign depend only on the word and on the directions
of the edges.

## Main definitions

* `Kontsevich.Invariance.footCoord`: the place on the circle of a foot of a chord.
* `Kontsevich.Invariance.wordDiagram`: the chord diagram of a word.
* `Kontsevich.Invariance.wordSign`: the sign of a word.
-/

open ChordDiagram

namespace Kontsevich

namespace Invariance

variable {c m : ℕ}

/-- The coordinate on the circle of the foot on the edge `e` of the `j`-th of `m` chords, the
chord `0` being the highest: the edges follow one another along the circle, and on an ascending
edge the higher chords come later, on a descending edge they come first. -/
noncomputable def footCoord (up : Fin c → Bool) (m j : ℕ) (e : Fin c) : ℝ :=
  (e : ℝ) + if up e then ((m : ℝ) - j) / (m + 1) else ((j : ℝ) + 1) / (m + 1)

/-- The chord diagram on the circle of a word of chords between the edges of a closed curve:
the `j`-th chord, counted from the top, joins the edges `(w j).1` and `(w j).2`. -/
noncomputable def wordDiagram (up : Fin c → Bool) (w : Fin m → Fin c × Fin c) : OnCircles 1 :=
  ofEndpoints fun j b => ((0 : Fin 1), footCoord up m j (bif b then (w j).2 else (w j).1))

/-- The sign of a word of chords: `-1` to the number of feet on descending edges. -/
def wordSign (up : Fin c → Bool) (w : Fin m → Fin c × Fin c) : ℤ :=
  ∏ j, (bif up (w j).1 then 1 else -1) * (bif up (w j).2 then 1 else -1)

end Invariance

end Kontsevich
