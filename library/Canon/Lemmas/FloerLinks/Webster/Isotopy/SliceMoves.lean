/-
The local moves of slices.
-/
import Canon.Lemmas.FloerLinks.Webster.Isotopy.SliceFamily

/-!
# The local moves of slices

The local moves are equalities of families of values of slices, that is, equalities in every
position: the third move, the four slides of a strand over cups and caps, the two
zigzags of the elementary cup and cap, the cancellation of the two curls of an upward strand, and
the two ways of writing the reversed cup and the reversed cap by a crossing and a curl.

## Main definitions

* `FloerLinks.Webster.SliceValues.curlFam`, `FloerLinks.Webster.SliceValues.curlInvFam`: the
  curls of an upward strand.
* `FloerLinks.Webster.SliceValues.HasLocalMoves`: the local moves hold.
-/

universe v u w

open CategoryTheory

namespace FloerLinks.Webster.SliceValues

variable {P : Type w} {W : Type u} [Category.{v} W] (S : SliceValues P W)

/-- A positive curl on an upward strand: a cup on its right, a crossing of the strand with
itself, a cap. -/
def curlFam (c : P) : S.Fam [(c, true)] [(c, true)] :=
  ((S.cupFam c false).whiskerLeft [(c, true)]).comp
    (((S.crossingFam (c, true) (c, true)).whiskerRight [(c, false)]).comp
      ((S.capFam c false).whiskerLeft [(c, true)]))

/-- A negative curl on an upward strand: a cup on its left, a crossing of the strand with itself,
a cap. -/
def curlInvFam (c : P) : S.Fam [(c, true)] [(c, true)] :=
  ((S.cupFam c true).whiskerRight [(c, true)]).comp
    (((S.crossingInvFam (c, true) (c, true)).whiskerLeft [(c, false)]).comp
      ((S.capFam c true).whiskerRight [(c, true)]))

/-- The local moves hold, in every position. -/
structure HasLocalMoves : Prop where
  /-- Distant slices commute. -/
  exchange : S.IsExchangeable
  /-- The third move. -/
  braid (a b d : P × Bool) :
    ((S.crossingFam b d).whiskerLeft [a]).comp
        (((S.crossingFam a d).whiskerRight [b]).comp ((S.crossingFam a b).whiskerLeft [d])) =
      ((S.crossingFam a b).whiskerRight [d]).comp
        (((S.crossingFam a d).whiskerLeft [b]).comp ((S.crossingFam b d).whiskerRight [a]))
  /-- A strand slides over a cup from its left. -/
  slide_cup_left (a : P × Bool) (c : P) (e : Bool) :
    ((S.cupFam c e).whiskerLeft [a]).comp
        (((S.crossingFam a (c, !e)).whiskerRight [(c, e)]).comp
          ((S.crossingFam a (c, e)).whiskerLeft [(c, !e)])) =
      (S.cupFam c e).whiskerRight [a]
  /-- A strand slides over a cup from its right. -/
  slide_cup_right (a : P × Bool) (c : P) (e : Bool) :
    ((S.cupFam c e).whiskerRight [a]).comp
        (((S.crossingFam (c, e) a).whiskerLeft [(c, !e)]).comp
          ((S.crossingFam (c, !e) a).whiskerRight [(c, e)])) =
      (S.cupFam c e).whiskerLeft [a]
  /-- A strand slides over a cap from its left. -/
  slide_cap_left (a : P × Bool) (c : P) (e : Bool) :
    ((S.crossingFam a (c, !e)).whiskerRight [(c, e)]).comp
        (((S.crossingFam a (c, e)).whiskerLeft [(c, !e)]).comp
          ((S.capFam c e).whiskerRight [a])) =
      (S.capFam c e).whiskerLeft [a]
  /-- A strand slides over a cap from its right. -/
  slide_cap_right (a : P × Bool) (c : P) (e : Bool) :
    ((S.crossingFam (c, e) a).whiskerLeft [(c, !e)]).comp
        (((S.crossingFam (c, !e) a).whiskerRight [(c, e)]).comp
          ((S.capFam c e).whiskerLeft [a])) =
      (S.capFam c e).whiskerRight [a]
  /-- An upward zigzag is straight. -/
  zigzag_up (c : P) :
    ((S.cupFam c false).whiskerRight [(c, true)]).comp ((S.capFam c true).whiskerLeft [(c, true)]) =
      Fam.cast rfl
  /-- A downward zigzag is straight. -/
  zigzag_down (c : P) :
    ((S.cupFam c false).whiskerLeft [(c, false)]).comp
        ((S.capFam c true).whiskerRight [(c, false)]) =
      Fam.cast rfl
  /-- A positive curl followed by a negative one is straight. -/
  curl_curlInv (c : P) : (S.curlFam c).comp (S.curlInvFam c) = Fam.cast rfl
  /-- A negative curl followed by a positive one is straight. -/
  curlInv_curl (c : P) : (S.curlInvFam c).comp (S.curlFam c) = Fam.cast rfl
  /-- The reversed cup with a negative crossing and a negative curl. -/
  cupRev_eq (c : P) :
    S.cupFam c true = (S.cupFam c false).comp ((S.crossingInvFam (c, false) (c, true)).comp
      ((S.curlInvFam c).whiskerLeft [(c, false)]))
  /-- The reversed cup with a positive crossing and a positive curl. -/
  cupRev_eq' (c : P) :
    S.cupFam c true = (S.cupFam c false).comp ((S.crossingFam (c, true) (c, false)).comp
      ((S.curlFam c).whiskerLeft [(c, false)]))
  /-- The reversed cap with a positive crossing and a positive curl. -/
  capRev_eq (c : P) :
    S.capFam c false = ((S.curlFam c).whiskerRight [(c, false)]).comp
      ((S.crossingFam (c, true) (c, false)).comp (S.capFam c true))
  /-- The reversed cap with a negative crossing and a negative curl. -/
  capRev_eq' (c : P) :
    S.capFam c false = ((S.curlInvFam c).whiskerRight [(c, false)]).comp
      ((S.crossingInvFam (c, false) (c, true)).comp (S.capFam c true))

end FloerLinks.Webster.SliceValues
