/-
The inverted state sum of quantum sl(2) on a homogeneous braid word.
-/
import Canon.Lemmas.MelvinMorton.StateSum
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The inverted state sum of a homogeneous word of crossings

On a word of crossings in which every column has one sign, the Verma-type state sum of
`MelvinMorton.stateSum` has a second expansion, in powers of `t`: the labels at the strand
positions on the right of a negative column run over the negative integers, the others over the
natural numbers.  Every state then has a weight that is a power series in `t` over the ring of
`Q`, divisible by a power of `t` that bounds all its labels.

The uniform rule: at a crossing with source `src` and target `tgt`, `n` is the number of units
moved, `l` the label at `tgt` before and `u` after the crossing, and `a = l + n` the label at
`src` after it.  The order of the weight in `t` is `l` at a positive crossing and `-a` at a
negative one.

## Main definitions

* `HomogeneousBraid.IsInvertedSet`: the positions with negative labels fit the word.
* `HomogeneousBraid.label`: the integer label of a natural number at a position.
* `HomogeneousBraid.weight`: the weight of a crossing.
* `HomogeneousBraid.IsState`, `HomogeneousBraid.stateWeight`, `HomogeneousBraid.stateSum`: the states and their sum.

Lemma-level file: no notion of the library is defined here.
-/

namespace HomogeneousBraid

open MelvinMorton PowerSeries

universe u v

variable {ι : Type u} {S : Type v} [CommRing S]

/-- The set `inv` of inverted positions fits the word `w` cut at `o`: the cut position is not
inverted and the right position of a crossing is inverted exactly if the crossing is negative. -/
structure IsInvertedSet (inv : ι → Bool) (w : List (Crossing ι)) (o : ι) : Prop where
  /-- the cut position is not inverted -/
  base : inv o = false
  /-- the right position of a crossing is inverted exactly for a negative crossing -/
  right_eq : ∀ c ∈ w, inv c.right = !c.pos

/-- The integer labels of natural numbers at the positions: `r` stands for `r` at a position
that is not inverted and for `-1 - r` at an inverted one. -/
def label (inv : ι → Bool) (r : ι → ℕ) : ι → ℤ :=
  fun j => if inv j then -1 - (r j : ℤ) else r j

/-- The position that loses units at a crossing: `left` for a positive one. -/
def src (c : Crossing ι) : ι := if c.pos then c.left else c.right

/-- The position that gains units at a crossing: `right` for a positive one. -/
def tgt (c : Crossing ι) : ι := if c.pos then c.right else c.left

/-- The number of units that a crossing moves between the labels `x` below and `y` above. -/
def units (c : Crossing ι) (x y : ι → ℤ) : ℤ := y (src c) - x (tgt c)

/-- The order in `t` of the weight of a crossing: the label of `tgt` below it for a positive
crossing, minus the label of `src` above it for a negative one. -/
def order (c : Crossing ι) (x y : ι → ℤ) : ℕ :=
  if c.pos then (x (tgt c)).toNat else (-y (src c)).toNat

/-- The labels `x` below and `y` above a crossing may occur in a state: units are conserved and
a negative number of units moves only from an inverted source to a target that is not. -/
structure Admissible (inv : ι → Bool) (c : Crossing ι) (x y : ι → ℤ) : Prop where
  /-- the other positions keep their labels -/
  off : ∀ j, j ≠ src c → j ≠ tgt c → y j = x j
  /-- units are conserved -/
  conserved : y (src c) + y (tgt c) = x (src c) + x (tgt c)
  /-- the direction of the move -/
  dir : 0 ≤ units c x y ∨ (inv (src c) = true ∧ inv (tgt c) = false)

/-- The product `∏ f z` over `0 ≤ z < n`, continued to negative `n` as the inverse of the
product over `n ≤ z < 0`. -/
def zprod {G : Type*} [CommGroup G] (f : ℤ → G) : ℤ → G
  | Int.ofNat n => ∏ z ∈ Finset.range n, f z
  | Int.negSucc n => (∏ z ∈ Finset.range (n + 1), f (-1 - (z : ℤ)))⁻¹

/-- The Gaussian binomial coefficient with an integer upper and a natural lower argument. -/
def qChoose (Q : Sˣ) (a : ℤ) (k : ℕ) : S :=
  if 0 ≤ a then gaussBinom (Q : S) a.toNat k
  else (-1) ^ k * ((Q ^ (a * k - (k.choose 2 : ℤ)) : Sˣ) : S) *
    gaussBinom (Q : S) ((-a).toNat + k - 1) k

/-- The Gaussian binomial coefficient of a crossing: `[a choose n]` if `n` is not negative and
`[a choose l]` otherwise, where `a = l + n`. -/
def moveChoose (Q : Sˣ) (n l : ℤ) : S :=
  if 0 ≤ n then qChoose Q (l + n) n.toNat else qChoose Q (l + n) l.toNat

/-- The power of `Q` in the weight of a crossing: `-l (u + 1) - l n` at a positive crossing and
`l (u + 1)` at a negative one. -/
def weightExponent (c : Crossing ι) (n l u : ℤ) : ℤ :=
  if c.pos then -(l * (u + 1)) - l * n else l * (u + 1)

/-- The factor of the weight of a crossing with exponent `e`: `1 - t Q ^ e` at a positive
crossing, `t - Q ^ e` at a negative one. -/
noncomputable def factor (Q : Sˣ) (c : Crossing ι) (e : ℤ) : (PowerSeries S)ˣ :=
  IsUnit.unit (a := if c.pos then 1 - PowerSeries.C ((Q ^ e : Sˣ) : S) * PowerSeries.X
      else PowerSeries.X - PowerSeries.C ((Q ^ e : Sˣ) : S))
    (isUnit_iff_constantCoeff.2 (by split_ifs <;> simp))

/-- The weight of a crossing between the labels `x` below and `y` above, a power series in
`t`. -/
noncomputable def weight (Q : Sˣ) (c : Crossing ι) (x y : ι → ℤ) : PowerSeries S :=
  PowerSeries.C (((Q ^ weightExponent c (units c x y) (x (tgt c)) (y (tgt c)) : Sˣ) : S) *
      moveChoose Q (units c x y) (x (tgt c))) *
    PowerSeries.X ^ order c x y *
    ((zprod (fun z => factor Q c ((if c.pos then -1 else 1) * (y (tgt c) + 1 + z)))
      (units c x y) : (PowerSeries S)ˣ) : PowerSeries S)

/-- The quotient `τ / (1 - τ)` of a crossing as a power series in `t`: `t / (1 - t)` at a
positive crossing and `1 / (t - 1)` at a negative one. -/
noncomputable def gamma (c : Crossing ι) : PowerSeries ℚ :=
  (if c.pos then PowerSeries.X else 1) * (((factor (1 : ℚˣ) c 0)⁻¹ : (PowerSeries ℚ)ˣ) :
    PowerSeries ℚ)

variable [Fintype ι]

/-- The natural numbers `r i j`, which stand for the labels at the positions `j` below the
`i`-th crossing of the word, form a state: the labels on top are those at the bottom, the cut
position has label `0` there and every crossing is admissible. -/
def IsState (inv : ι → Bool) (w : List (Crossing ι)) (o : ι)
    (r : Fin (w.length + 1) → ι → ℕ) : Prop :=
  r (Fin.last w.length) = r 0 ∧ r 0 o = 0 ∧ ∀ i : Fin w.length,
    Admissible inv (w.get i) (label inv (r i.castSucc)) (label inv (r i.succ))

/-- The sum of the orders of the crossings in a state. -/
def stateOrder (inv : ι → Bool) (w : List (Crossing ι)) (r : Fin (w.length + 1) → ι → ℕ) : ℕ :=
  ∑ i : Fin w.length, order (w.get i) (label inv (r i.castSucc)) (label inv (r i.succ))

open Classical in
/-- The weight of a state. -/
noncomputable def stateWeight (Q : Sˣ) (inv : ι → Bool) (w : List (Crossing ι)) (o : ι)
    (r : Fin (w.length + 1) → ι → ℕ) : PowerSeries S :=
  if IsState inv w o r then
    PowerSeries.C ((Q ^ (∑ j, label inv (r 0) j) : Sˣ) : S) *
      ∏ i : Fin w.length, weight Q (w.get i) (label inv (r i.castSucc)) (label inv (r i.succ))
  else 0

/-- The states with all natural numbers at most `M`. -/
def stateBox [DecidableEq ι] (w : List (Crossing ι)) (M : ℕ) :
    Finset (Fin (w.length + 1) → ι → ℕ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.range (M + 1)

/-- The inverted state sum over the states with all natural numbers at most `M`. -/
noncomputable def stateSum [DecidableEq ι] (Q : Sˣ) (inv : ι → Bool) (w : List (Crossing ι))
    (o : ι) (M : ℕ) : PowerSeries S :=
  ∑ r ∈ stateBox w M, stateWeight Q inv w o r

end HomogeneousBraid
