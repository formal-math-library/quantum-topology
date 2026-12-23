/-
Moves of planar words in which no marked crossing takes part.
-/
import Canon.Lemmas.FoamCategories.Kirby.TurnbackSlide

/-!
# Moves of words with marked crossings

Some crossings of a planar word are marked.  A turnback passes a marked crossing on other strands,
and parts of the word without marks change by any moves.

## Main definitions

* `FoamCat.MarkedMove`: these moves.
* `FoamCat.markedGrid`: the cable of a crossing, marked where two marked strands cross.
-/

namespace FoamCat

open PlanarPiece

/-- A planar word with marks at some of its pieces. -/
abbrev MarkedWord : Type := List (PlanarPiece × Bool)

namespace MarkedWord

/-- The word without the marks. -/
abbrev word (W : MarkedWord) : List PlanarPiece := W.map Prod.fst

/-- A word without marks. -/
abbrev plain (w : List PlanarPiece) : MarkedWord := w.map (·, false)

/-- A marked word with `c` more strands on its left. -/
abbrev move (c : ℕ) (W : MarkedWord) : MarkedWord := W.map (Prod.map (PlanarPiece.move c) id)

end MarkedWord

open MarkedWord (plain)

/-- **Moves of marked words** on `n` strands: any moves of words without marks, the exchange of a
turnback and a marked crossing on its right or on its left, and what they generate. -/
inductive MarkedMove : ℕ → MarkedWord → MarkedWord → Prop
  | plain {n : ℕ} {w w' : List PlanarPiece} : WordMove n w w' → MarkedMove n (plain w) (plain w')
  | right {n : ℕ} (t : PlanarPiece) (i : ℕ) (o : Bool) (ht : t.crossings = 0)
      (h : t.place + t.ins + (i + 2) ≤ n) :
      MarkedMove n [(t, false), (.cross (t.place + t.outs + i) o, true)]
        [(.cross (t.place + t.ins + i) o, true), (t, false)]
  | left {n : ℕ} (t : PlanarPiece) (i : ℕ) (o : Bool) (ht : t.crossings = 0)
      (h : i + 2 ≤ t.place) (h' : t.place + t.ins ≤ n) :
      MarkedMove n [(t, false), (.cross i o, true)] [(.cross i o, true), (t, false)]
  | refl (n : ℕ) (W : MarkedWord) : MarkedMove n W W
  | symm {n : ℕ} {W W' : MarkedWord} : MarkedMove n W W' → MarkedMove n W' W
  | trans {n : ℕ} {U V W : MarkedWord} : MarkedMove n U V → MarkedMove n V W → MarkedMove n U W
  | cons {n : ℕ} (p : PlanarPiece × Bool) {W W' : MarkedWord} :
      p.1.place + p.1.ins ≤ n → MarkedMove (p.1.after n) W W' → MarkedMove n (p :: W) (p :: W')
  | append {n : ℕ} {W W' : MarkedWord} (V : MarkedWord) :
      MarkedMove n W W' → MarkedMove n (W ++ V) (W' ++ V)

/-- The strand on the left crosses the strands `ys`; marked are the crossings of marked strands. -/
def markedRow (o x : Bool) : List Bool → MarkedWord
  | [] => []
  | y :: ys => (.cross 0 o, x && y) :: (markedRow o x ys).move 1

/-- The strands `xs` on the left cross the strands `ys` on the right; marked are the crossings of
marked strands. -/
def markedGrid (o : Bool) : List Bool → List Bool → MarkedWord
  | [], _ => []
  | x :: xs, ys => (markedGrid o xs ys).move 1 ++ markedRow o x ys

end FoamCat
