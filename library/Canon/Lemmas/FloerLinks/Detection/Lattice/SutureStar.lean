/-
Lemmas only: the faces of a sector that sees both signs are fed round their vertex, on all stars.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.StarCheck

/-!
# Feeding the faces round a vertex

At an edge a square is lone when every other square there turns against it; tongues pass from the
lone squares.  In the star of a vertex where every edge with three squares has two of them in one
plane and the third is not lone, where that third is on no edge of the curve, and where some square
is between two sectors of one sign, or all sectors see both signs if the curve goes through, every
face of a sector that sees both signs is fed within two steps among the faces of its sign, from the
curve or from a lone square that meets that sector at an edge only and has faces of it on both
sides.

The check runs as the one on the parity of free vertices: over the masks of present squares, for
all masks of negative upper sides at once.

## Main results

* `FloerLinks.Detection.Star.fanTable_eq_true`: the check, for every state.
-/

namespace FloerLinks.Detection.Star

/-- The entries of an edge, each with the one across it in the same plane. -/
def facing : Round → List ((ℕ × Bool × ℕ) × (ℕ × Bool × ℕ))
  | (a, b, c, d) => [(a, c), (b, d), (c, a), (d, b)]

/-- The squares out of the plane of the other two where three meet. -/
def fins (pres : ℕ) (r : Round) : List (ℕ × Bool × ℕ) :=
  if (Ops.presentList pres r).length == 3 then
    ((facing r).filter fun e => pres.testBit e.1.1 && !pres.testBit e.2.1).map Prod.fst
  else []

/-- The square is a face of the set of octants. -/
def isFaceIn (pres R i : ℕ) : Bool :=
  sides.any fun s => s.1 == i && pres.testBit i && (R.testBit s.2.1 != R.testBit s.2.2)

/-- No present square has both sides in the set. -/
def isSeparated (pres R : ℕ) : Bool :=
  sides.all fun s => !(pres.testBit s.1 && R.testBit s.2.1 && R.testBit s.2.2)

/-- Both sides of the square are across faces of the set at the edge. -/
def isBeyond (pres R : ℕ) (r : Round) (i : ℕ) : Bool :=
  sides.all fun s => s.1 != i || [s.2.1, s.2.2].all fun o =>
    (Ops.presentList pres r).any fun e => sides.any fun s' => s'.1 == e.1 &&
      ((R.testBit s'.2.1 && (sector pres o).testBit s'.2.2) ||
        (R.testBit s'.2.2 && (sector pres o).testBit s'.2.1))

namespace Ops

variable {α : Type} (A : Ops α) (pres : ℕ) (u : ℕ → α)

/-- Every other square at the edge turns against the one. -/
def loneValue (r : Round) (e : ℕ × Bool × ℕ) : α :=
  A.every (((presentList pres r).filter fun f => f.1 != e.1).map fun f =>
    A.differ (A.turnValue u e) (A.turnValue u f))

/-- The sign that a square shows to the set. -/
def signValue (R i : ℕ) : α :=
  if sides.any (fun s => s.1 == i && R.testBit s.2.1) then u i else A.neg (u i)

/-- The square is on the curve at the edge or gets a pass there from a square beyond the set. -/
def entryValue (R i : ℕ) : α :=
  A.some' (rounds.map fun r =>
    if (presentList pres r).any (fun e => e.1 == i) then
      A.either (A.curveValue pres u r) (A.some' (((presentList pres r).filter fun e =>
        e.1 != i && !isFaceIn pres R e.1 && isBeyond pres R r e.1).map (A.loneValue pres u r)))
    else A.bot)

/-- The square gets a pass from a face of the set that shows it the same sign and has the value. -/
def passValue (R : ℕ) (F : ℕ → α) (i : ℕ) : α :=
  A.some' (rounds.map fun r =>
    if (presentList pres r).any (fun e => e.1 == i) then
      A.some' (((presentList pres r).filter fun e => e.1 != i && isFaceIn pres R e.1).map fun e =>
        A.both (A.both (A.same (A.signValue u R e.1) (A.signValue u R i))
          (A.loneValue pres u r e)) (F e.1))
    else A.bot)

/-- The square is fed within two steps. -/
def fedValue (R i : ℕ) : α :=
  A.either (A.entryValue pres u R i) (A.passValue pres u R
    (fun j => A.either (A.entryValue pres u R j)
      (A.passValue pres u R (A.entryValue pres u R) j)) i)

/-- The edges are valid, the third squares are not lone and off the curve, and the vertex is free,
or on the curve and seen both signs. -/
def fanPremise : α :=
  A.every [A.every (rounds.map (A.validValue pres u)),
    A.every (rounds.map fun r => A.every ((fins pres r).map fun e =>
      A.both (A.neg (A.loneValue pres u r e))
        (A.every ((rounds.filter fun r' => (presentList pres r').any fun f => f.1 == e.1).map
          fun r' => A.neg (A.curveValue pres u r'))))),
    A.either
      (A.both (A.some' (rounds.map (A.curveValue pres u))) (A.every
        ((leastOctants pres).map fun o => A.neg (A.oneValue pres u (sector pres o)))))
      (A.both (A.neg (A.some' (rounds.map (A.curveValue pres u))))
        (A.some' ((sides.filter fun s => pres.testBit s.1).map fun s =>
          A.both (A.oneValue pres u (sector pres s.2.1)) (A.oneValue pres u (sector pres s.2.2)))))]

/-- Every face of each separated sector that sees both signs is fed. -/
def fanValue : α :=
  A.either (A.neg (A.fanPremise pres u))
    (A.every (((leastOctants pres).filter fun o => isSeparated pres (sector pres o)).map fun o =>
      A.either (A.oneValue pres u (sector pres o))
        (A.every (((List.range 12).filter (isFaceIn pres (sector pres o))).map
          (A.fedValue pres u (sector pres o))))))

end Ops

/-- All signs of one set of present squares pass. -/
def fanPasses (pres : ℕ) : Bool :=
  !hasValence pres || tableOps.fanValue pres (column 12) == allBits 12

/-- All masks that agree with `pres` below `n` pass, for masks of `n + k` squares. -/
def allFansPass : ℕ → ℕ → ℕ → Bool
  | 0, _, pres => fanPasses pres
  | k + 1, n, pres => allFansPass k (n + 1) pres && allFansPass k (n + 1) (pres ||| 1 <<< n)

private theorem allFansPass_part0 : allFansPass 8 4 0 = true := by decide +kernel
private theorem allFansPass_part1 : allFansPass 8 4 1 = true := by decide +kernel
private theorem allFansPass_part2 : allFansPass 8 4 2 = true := by decide +kernel
private theorem allFansPass_part3 : allFansPass 8 4 3 = true := by decide +kernel
private theorem allFansPass_part4 : allFansPass 8 4 4 = true := by decide +kernel
private theorem allFansPass_part5 : allFansPass 8 4 5 = true := by decide +kernel
private theorem allFansPass_part6 : allFansPass 8 4 6 = true := by decide +kernel
private theorem allFansPass_part7 : allFansPass 8 4 7 = true := by decide +kernel
private theorem allFansPass_part8 : allFansPass 8 4 8 = true := by decide +kernel
private theorem allFansPass_part9 : allFansPass 8 4 9 = true := by decide +kernel
private theorem allFansPass_part10 : allFansPass 8 4 10 = true := by decide +kernel
private theorem allFansPass_part11 : allFansPass 8 4 11 = true := by decide +kernel
private theorem allFansPass_part12 : allFansPass 8 4 12 = true := by decide +kernel
private theorem allFansPass_part13 : allFansPass 8 4 13 = true := by decide +kernel
private theorem allFansPass_part14 : allFansPass 8 4 14 = true := by decide +kernel
private theorem allFansPass_part15 : allFansPass 8 4 15 = true := by decide +kernel

/-- A mask passes if both of its next extensions do. -/
theorem allFansPass_succ (k n pres : ℕ) (h₀ : allFansPass k (n + 1) pres = true)
    (h₁ : allFansPass k (n + 1) (pres ||| 1 <<< n) = true) :
    allFansPass (k + 1) n pres = true := by
  rw [allFansPass, h₀, h₁, Bool.and_self]

/-- Every state passes. -/
theorem fanTable_eq_true : allFansPass 12 0 0 = true := by
  refine allFansPass_succ _ _ _ (allFansPass_succ _ _ _ (allFansPass_succ _ _ _
    (allFansPass_succ _ _ _ ?_ ?_) (allFansPass_succ _ _ _ ?_ ?_)) (allFansPass_succ _ _ _
    (allFansPass_succ _ _ _ ?_ ?_) (allFansPass_succ _ _ _ ?_ ?_))) (allFansPass_succ _ _ _
    (allFansPass_succ _ _ _ (allFansPass_succ _ _ _ ?_ ?_) (allFansPass_succ _ _ _ ?_ ?_))
    (allFansPass_succ _ _ _ (allFansPass_succ _ _ _ ?_ ?_) (allFansPass_succ _ _ _ ?_ ?_)))
  exacts [allFansPass_part0, allFansPass_part8, allFansPass_part4, allFansPass_part12,
    allFansPass_part2, allFansPass_part10, allFansPass_part6, allFansPass_part14,
    allFansPass_part1, allFansPass_part9, allFansPass_part5, allFansPass_part13,
    allFansPass_part3, allFansPass_part11, allFansPass_part7, allFansPass_part15]

end FloerLinks.Detection.Star
