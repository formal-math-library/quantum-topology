/-
Signs of turns at a node of the lattice, coded by numbers.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.Defs

/-!
# Coded signs

Six vectors are numbered `0` to `5`: the three ends of a node, two vectors into plaquettes and
the vector towards the viewer. The signs of their twenty determinants are the digits of one
number to the base four, `0`, `1` and `2` standing for zero, positive and negative. The passages
of two loops at the node and their order are computed from this number alone.

## Main definitions

* `FurtherTheory.WalkerWang.SignTable.chi`: the sign of a determinant.
* `FurtherTheory.WalkerWang.SignTable.passage`: a passage of a loop.
* `FurtherTheory.WalkerWang.SignTable.isGood`: the two passages can be made disjoint.
-/

namespace FurtherTheory.WalkerWang.SignTable

open HigherFusion.WalkerWang

/-- A digit of a number to the base four. -/
def digit (Z i : ℕ) : ℕ := Z / 4 ^ i % 4

/-- The code of the opposite sign. -/
def opposite (a : ℕ) : ℕ := (3 - a) % 3

/-- The code of the product of two signs. -/
def signMul (a b : ℕ) : ℕ := a * b % 3

/-- The place of a pair `x < y` among the ten pairs of numbers below five. -/
def pairIndex (x y : ℕ) : ℕ := x * (9 - x) / 2 + (y - x - 1)

/-- The digit of a triple `x < y < z`: the triples below five, then the pairs with five. -/
def tripleIndex (x y z : ℕ) : ℕ :=
  bif z == 5 then 10 + pairIndex x y
  else
    let s := bif x != 0 then 0 else bif y != 1 then 1 else bif z != 2 then 2 else 3
    9 - pairIndex s (10 - x - y - z - s)

/-- The sign of the determinant of three of the vectors. -/
def chi (Z x y z : ℕ) : ℕ :=
  bif x == y || y == z || x == z then 0
  else bif x.blt y then
    bif y.blt z then digit Z (tripleIndex x y z)
    else bif x.blt z then opposite (digit Z (tripleIndex x z y))
    else digit Z (tripleIndex z x y)
  else
    bif x.blt z then opposite (digit Z (tripleIndex y x z))
    else bif y.blt z then digit Z (tripleIndex y z x)
    else opposite (digit Z (tripleIndex z y x))

/-- The three-term relation between the determinants with the vector `x` of the four vectors
`a`, `b`, `c`, `d`: among the three signs there is a positive one exactly when there is a negative
one. -/
def holdsRelation (Z : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ → Bool
  | (x, a, b, c, d) =>
    let s := signMul (chi Z x a b) (chi Z x c d)
    let t := signMul (opposite (chi Z x a c)) (chi Z x b d)
    let u := signMul (chi Z x a d) (chi Z x b c)
    ((s == 1) || (t == 1) || (u == 1)) == ((s == 2) || (t == 2) || (u == 2))

/-- The vector `q` lies inside the cone of `x`, `y`, `z`. -/
def inCone (Z q x y z : ℕ) : Bool :=
  let D := chi Z x y z
  (signMul (chi Z q y z) D == 1) && (signMul (chi Z x q z) D == 1) &&
    (signMul (chi Z x y q) D == 1)

/-- Three vectors follow each other counterclockwise for the viewer. -/
def ccw (Z x y z : ℕ) : Bool :=
  let a := chi Z x y 5 == 1
  let b := chi Z y z 5 == 1
  let c := chi Z z x 5 == 1
  (a && b) || (b && c) || (c && a)

/-- What a loop from `a` by `m` to `b` passes under, the leg being `l`. -/
def route (Z a b l m : ℕ) : Option (Fin 3 × Bool) :=
  let c := chi Z a m 5 == 1
  let c' := chi Z m b 5 == 1
  let A := inCone Z b a m 5
  let L₁ := inCone Z l a m 5
  let B := inCone Z a m b 5
  let L₂ := inCone Z l m b 5
  bif A && L₁ then some (0, !c) else bif A then some (1, c) else bif L₁ then some (2, c)
  else bif B && L₂ then some (1, !c') else bif B then some (0, c')
  else bif L₂ then some (2, c') else none

/-- The slot off a passage from `a` to `b`. -/
def thirdSlot (a b : Fin 3) : Fin 3 := ⟨(3 - a.1 - b.1) % 3, Nat.mod_lt _ (by decide)⟩

/-- The passage from the slot `a` to the slot `b` with the vector `m` into the plaquette. -/
def passage (Z : ℕ) (a b : Fin 3) (m : ℕ) : NodeLoop :=
  let l := thirdSlot a b
  (a, b, (Patch.dips (ccw Z a b l) (route Z a b l m)).map
    (Prod.map ![a, b, l] ![a, b, l]))

/-- A passage run backwards. -/
def backwards : NodeLoop → NodeLoop
  | (a, b, d) => (b, a, d.map Prod.swap)

/-- The order of the loops of the vectors `3` and `4` on the sides. -/
def first (Z : ℕ) (corner : Fin 3 → Bool) : NodeSide → Bool := fun p =>
  bif p.2 then corner p.1
  else
    let u := chi Z p.1 3 5 == 1
    bif u == (chi Z p.1 4 5 == 1) then !(chi Z p.1 3 4 == 1) else !u

/-- The chord between `a` and `b` has `x` between its ends. -/
def isBetween (a b x : ℕ) : Bool := (a.blt x && x.blt b) || (b.blt x && x.blt a)

/-- No chord of one passage separates the ends of one of the other. -/
def isDisjoint (f : NodeSide → Bool) (L L' : NodeLoop) : Bool :=
  [true, false].all fun t => (L.chords t).all fun a =>
    let p := sidePlace a.1 (f a.1)
    let q := sidePlace a.2 (f a.2)
    (L'.chords t).all fun b =>
      isBetween p q (sidePlace b.1 (!f b.1)) == isBetween p q (sidePlace b.2 (!f b.2))

/-- The orders on three corners. -/
def cornerOrders : List (Bool × Bool × Bool) :=
  [(false, false, false), (true, true, true), (true, false, false), (false, true, false),
    (false, false, true), (true, true, false), (true, false, true), (false, true, true)]

/-- The passages from `a` to `b` and from `c` to `d` can be made disjoint and are the same
backwards. -/
def isGood (Z : ℕ) (a b c d : Fin 3) : Bool :=
  let L := passage Z a b 3
  let L' := passage Z c d 4
  (cornerOrders.any fun w => isDisjoint (first Z ![w.1, w.2.1, w.2.2]) L L') &&
    (passage Z b a 3 == backwards L) && (passage Z d c 4 == backwards L')

end FurtherTheory.WalkerWang.SignTable
