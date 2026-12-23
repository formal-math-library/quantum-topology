/-
The braid word of a partially closed word together with its axis.
-/
import Canon.Lemmas.Braid.ClosedBraid.InnerStrand

/-!
# A word with a strand for the axis of its first positions

Let `w` be a word on `m` strands and `n ≤ m`.  A further strand, innermost during `w`, goes out
over all others, comes back under the first `n` and over the others.  Its component is a meridian
of the first `n` strands, which is the axis of the closure of these strands.

## Main definitions

* `FloerLinks.GrigsbyNi.axisWord`: the word on `m + 1` strands.
-/

namespace FloerLinks.GrigsbyNi

variable {m : ℕ}

/-- The passage of the outermost strand inwards, under the first `n` strands and over the
others. -/
def inwardWord (m n : ℕ) : List (Fin (m + 1 - 1) × Bool) :=
  (List.finRange m).map fun i => (i, decide ((i : ℕ) < n))

/-- The passage of the innermost strand outwards over all others. -/
def outwardWord (m : ℕ) : List (Fin (m + 1 - 1) × Bool) :=
  (List.finRange m).reverse.map fun i => (i, true)

/-- The word `w` with the strand of the axis: inwards, through `w`, and outwards. -/
def axisWord (w : List (Fin (m - 1) × Bool)) (n : ℕ) : List (Fin (m + 1 - 1) × Bool) :=
  inwardWord m n ++ w.map Braid.liftLetter ++ outwardWord m

end FloerLinks.GrigsbyNi
