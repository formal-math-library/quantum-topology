/-
Words for the cables of the kinked mirror diagram.
-/
import Canon.Lemmas.Khovanov.CableBound.Code

/-!
# Words for the cables of the kinked mirror diagram

The mirror of the five-crossing diagram of `J(2, -3)` in Morse position on six strands: three
maxima, one crossing of the pair in the places `0, 1`, one of `2, 3`, three of `4, 5`, three
minima, all with the smoothing `0` vertical.  In its cable every strand becomes a band of `n`
strands and every crossing a grid.  Six curls with their loop on the left sit on the leftmost band
below the maxima.

## Main definitions

* `KhovanovB.PlatWord.σ`, `KhovanovB.PlatWord.twist`: a crossing and a row of crossings.
* `KhovanovB.PlatWord.grid`, `KhovanovB.PlatWord.kinkCable`: the cables of a crossing and of a
  curl.
* `KhovanovB.PlatWord.around`: a word inserted into the cable of the diagram without curls.
* `KhovanovB.PlatWord.cableWord`: the cable of the kinked diagram.
-/

namespace KhovanovB

namespace PlatWord

/-- A crossing of the strands in the places `i` and `i + 1` with the smoothing `0` vertical. -/
def σ (i : ℕ) : Piece := .cross i true

/-- A row of crossings in the places `p, p + 1, ..., p + m - 1`. -/
def row (p m : ℕ) : List Piece := (List.range m).map fun b => σ (p + b)

/-- The row of `n - 1` crossings that moves one strand across `n - 1` others: the `n`-th part
of a full twist of `n` strands. -/
def twist (n : ℕ) : List Piece := row 0 (n - 1)

/-- A word repeated. -/
def times (m : ℕ) (w : List Piece) : List Piece := (List.replicate m w).flatten

/-- `k` rows of length `b`, each starting one place to the left of the one above, the last at
`0`: `k` strands cross `b` strands to their right. -/
def rows (k b : ℕ) : List Piece :=
  ((List.range k).map fun i => row (k - 1 - i) b).flatten

/-- The crossing of two bands of `n` strands that start at the place `p`. -/
def grid (p n : ℕ) : List Piece :=
  ((List.range n).map fun a => row (p + (n - 1 - a)) n).flatten

theorem map_shift_row (q p m : ℕ) : (row p m).map (Piece.shift q) = row (q + p) m := by
  simp [row, σ, Piece.shift, Nat.add_assoc, List.map_map, Function.comp_def]

theorem grid_eq_map (p n : ℕ) : grid p n = (rows n n).map (Piece.shift p) := by
  simp [grid, rows, List.map_flatten, List.map_map, Function.comp_def, map_shift_row]

/-- A band of `n` nested maxima at the place `p`. -/
def peaks (p n : ℕ) : List Piece := (List.range n).map fun a => .peak (p + a)

/-- A band of `n` nested minima at the place `p`. -/
def valleys (p n : ℕ) : List Piece := (List.range n).map fun a => .valley (p + (n - 1 - a))

/-- The cable of a curl on the leftmost band with its loop on the left. -/
def kinkCable (n : ℕ) : List Piece := peaks 0 n ++ grid n n ++ valleys 0 n

/-- The maxima of the cable of the diagram. -/
def top (n : ℕ) : List Piece := peaks 0 n ++ peaks n n ++ peaks (3 * n) n

/-- The crossings and minima of the cable of the diagram. -/
def bottom (n : ℕ) : List Piece :=
  grid 0 n ++ grid (2 * n) n ++ times 3 (grid (4 * n) n) ++
    (valleys (3 * n) n ++ valleys n n ++ valleys 0 n)

/-- The word `w` inserted into the leftmost band of the cable of the diagram without curls. -/
def around (n : ℕ) (w : List Piece) : List Piece := top n ++ w ++ bottom n

/-- **The cable of the kinked mirror diagram.** -/
def cableWord (n : ℕ) : List Piece := around n (times 6 (kinkCable n))

end PlatWord

end KhovanovB
