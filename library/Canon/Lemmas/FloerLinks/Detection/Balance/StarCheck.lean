/-
The parity of the sectors at a lattice vertex, checked on all stars of squares.
-/
import Mathlib.Data.Nat.Bitwise


/-!
# Stars of squares at a vertex

At a vertex twelve squares separate eight octants, and a state of the star says which squares are
present and which of them have their upper side negative.  Call a corner of a sector at an edge
mixed when the two squares there show it opposite signs.  In the stars that signed sheets make
(every edge has none, two or three squares, two along each other only on the curve, and the
sectors that see one sign are those beside a free square) every sector has weight zero modulo
four, the weight being the mixed corners and twice the octants, free squares, free edges and
sides of the free square in it.  Summed over the vertices this gives the parity of free vertices
on a closed surface of squares.

The states are numbered by two bit masks; octants by `4 x + 2 y + z`.  The check runs over the
masks of present squares; for each it evaluates the conditions for all `2 ^ 12` masks of negative
upper sides at once, as truth tables held in numbers.

## Main results

* `FloerLinks.Detection.Star.table_eq_true`: the check, for every state.
-/

namespace FloerLinks.Detection.Star

/-- An edge: its four squares in cyclic order, each with whether its upper side is the later one
and with the octant after it. -/
abbrev Round := (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ)

/-- The six edges; the first two are along the first axis and so on. -/
def rounds : List Round :=
  [((0, false, 1), (1, false, 0), (2, true, 2), (3, true, 3)),
    ((4, false, 5), (5, false, 4), (6, true, 6), (7, true, 7)),
    ((5, false, 4), (8, false, 0), (1, true, 1), (9, true, 5)),
    ((7, false, 6), (10, false, 2), (3, true, 3), (11, true, 7)),
    ((10, false, 2), (2, false, 0), (8, true, 4), (6, true, 6)),
    ((11, false, 3), (0, false, 1), (9, true, 5), (4, true, 7))]

/-- The lower and upper octant of each square, by the number of the square. -/
def sides : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 3), (1, 0, 1), (2, 0, 2), (3, 2, 3), (4, 5, 7), (5, 4, 5), (6, 4, 6), (7, 6, 7),
    (8, 0, 4), (9, 1, 5), (10, 2, 6), (11, 3, 7)]

/-- The number one or zero of a Boolean in a set of octants. -/
def countIn (b : Bool) (R o : ℕ) : ℕ :=
  if b && R.testBit o then 1 else 0

/-- No square is present at the edge. -/
def isEmptyEdge (pres : ℕ) : Round → Bool
  | (a, b, c, d) =>
    !pres.testBit a.1 && !pres.testBit b.1 && !pres.testBit c.1 && !pres.testBit d.1

/-- One sweep of closing a set of octants under the absent squares. -/
def sweep (pres R : ℕ) : ℕ :=
  sides.foldl (fun R s =>
    if !pres.testBit s.1 && (R.testBit s.2.1 || R.testBit s.2.2) then
      R ||| (1 <<< s.2.1) ||| (1 <<< s.2.2) else R) R

/-- The sector of an octant. -/
def sector (pres o : ℕ) : ℕ :=
  sweep pres (sweep pres (sweep pres (sweep pres (1 <<< o))))

/-- The sides of a square in a set of octants. -/
def sidesIn (R : ℕ) (s : ℕ × ℕ × ℕ) : ℕ :=
  countIn true R s.2.1 + countIn true R s.2.2

/-- Operations for evaluating Boolean formulas, on one truth value or on many at once. -/
structure Ops (α : Type) where
  /-- Conjunction. -/
  both : α → α → α
  /-- Exclusive disjunction. -/
  differ : α → α → α
  /-- Truth. -/
  full : α

namespace Ops

variable {α : Type} (A : Ops α)

/-- Falsity. -/
def bot : α := A.differ A.full A.full

/-- Negation. -/
def neg (a : α) : α := A.differ A.full a

/-- Disjunction. -/
def either (a b : α) : α := A.differ (A.differ a b) (A.both a b)

/-- Equality. -/
def same (a b : α) : α := A.neg (A.differ a b)

/-- Conjunction of a list. -/
def every : List α → α
  | [] => A.full
  | a :: l => A.both a (every l)

/-- Disjunction of a list. -/
def some' : List α → α
  | [] => A.bot
  | a :: l => A.either a (some' l)

/-- The last two binary digits of the number of true entries. -/
def tally : List α → α × α
  | [] => (A.bot, A.bot)
  | a :: l => (A.differ a (tally l).1, A.differ (A.both a (tally l).1) (tally l).2)

/-- No true entry; exactly one; exactly two. -/
def upToTwo : List α → α × α × α
  | [] => (A.full, A.bot, A.bot)
  | a :: l =>
    (A.both (A.neg a) (upToTwo l).1,
      A.either (A.both (A.neg a) (upToTwo l).2.1) (A.both a (upToTwo l).1),
      A.either (A.both (A.neg a) (upToTwo l).2.2) (A.both a (upToTwo l).2.1))

variable (pres : ℕ) (u : ℕ → α)

/-- The sense of turning of a square at an edge. -/
def turnValue (e : ℕ × Bool × ℕ) : α := if e.2.1 then A.neg (u e.1) else u e.1

/-- The squares present at an edge. -/
def presentList : Round → List (ℕ × Bool × ℕ)
  | (a, b, c, d) => [a, b, c, d].filter fun e => pres.testBit e.1

/-- The next present square after the first. -/
def nextPresent (a b c d : ℕ × Bool × ℕ) : ℕ × Bool × ℕ :=
  if pres.testBit b.1 then b else if pres.testBit c.1 then c else if pres.testBit d.1 then d else a

/-- The mixed corner after the first square of four, if it starts in `R`. -/
def cornerValue (R : ℕ) (a b c d : ℕ × Bool × ℕ) : α :=
  if pres.testBit a.1 && R.testBit a.2.2 then
    A.same (A.turnValue u a) (A.turnValue u (nextPresent pres a b c d))
  else A.bot

/-- The mixed corners at an edge that start in `R`. -/
def cornerValues (R : ℕ) : Round → List α
  | (a, b, c, d) => [A.cornerValue pres u R a b c d, A.cornerValue pres u R b c d a,
      A.cornerValue pres u R c d a b, A.cornerValue pres u R d a b c]

/-- An edge with three squares does not turn one way only. -/
def validValue (r : Round) : α :=
  match presentList pres r with
  | [a, b, c] => A.neg (A.both (A.same (A.turnValue u a) (A.turnValue u b))
      (A.same (A.turnValue u b) (A.turnValue u c)))
  | _ => A.full

/-- An edge of the curve. -/
def curveValue (r : Round) : α :=
  match presentList pres r with
  | [a, b] => A.same (A.turnValue u a) (A.turnValue u b)
  | _ => A.bot

/-- The octants of `R` are shown the sign `pos`. -/
def shownValue (pos : Bool) (R : ℕ) : α :=
  A.some' (sides.flatMap fun s =>
    if pres.testBit s.1 then
      (if R.testBit s.2.1 then [if pos then u s.1 else A.neg (u s.1)] else []) ++
        (if R.testBit s.2.2 then [if pos then A.neg (u s.1) else u s.1] else [])
    else [])

/-- The octants of `R` are shown one sign only. -/
def oneValue (R : ℕ) : α :=
  A.differ (A.shownValue pres u true R) (A.shownValue pres u false R)

/-- The two sectors at a present square see one sign, and no others. -/
def freeValue (s : ℕ × ℕ × ℕ) : α :=
  if pres.testBit s.1 then
    A.both (A.both (A.oneValue pres u (sector pres s.2.1)) (A.oneValue pres u (sector pres s.2.2)))
      (A.every (((List.range 8).filter fun o => !(sector pres o).testBit s.2.1 &&
        !(sector pres o).testBit s.2.2).map fun o => A.neg (A.oneValue pres u (sector pres o))))
  else A.bot

/-- The sum of the mixed corners in `R` and of `extra` is zero modulo four. -/
def fourValue (R extra : ℕ) : α :=
  A.both (A.neg (A.tally (rounds.flatMap (A.cornerValues pres u R))).1)
    (A.same (A.tally (rounds.flatMap (A.cornerValues pres u R))).2
      (if extra % 4 == 0 then A.bot else A.full))

end Ops

/-- Twice the octants, free squares and free edges of a set. -/
def fixedPart (pres R : ℕ) : ℕ :=
  2 * (((List.range 8).map (countIn true R)).sum +
    (sides.map fun s => countIn (!pres.testBit s.1) R s.2.1).sum +
    (rounds.map fun r => countIn (isEmptyEdge pres r) R r.2.2.2.2.2).sum)

/-- The least octants of the sectors. -/
def leastOctants (pres : ℕ) : List ℕ :=
  (List.range 8).filter fun o => sector pres o % 2 ^ o == 0

namespace Ops

variable {α : Type} (A : Ops α)

/-- What is checked of the signs of one set of present squares. -/
def starValue (pres : ℕ) (u : ℕ → α) : α :=
  let count := A.upToTwo (rounds.map (A.curveValue pres u))
  A.either (A.neg (A.every (rounds.map (A.validValue pres u))))
    (A.both
      (A.either (A.neg count.2.2)
        (A.either (A.some' ((leastOctants pres).map fun o => A.oneValue pres u (sector pres o)))
          (A.every ((leastOctants pres).map fun o =>
            A.fourValue pres u (sector pres o) (fixedPart pres (sector pres o))))))
      (A.either (A.neg count.1)
        (A.every (sides.map fun s =>
          A.either (A.neg (A.freeValue pres u s))
            (A.every ((leastOctants pres).map fun o =>
              A.fourValue pres u (sector pres o)
                (fixedPart pres (sector pres o) + 2 * sidesIn (sector pres o) s)))))))

end Ops

/-- All of the first `2 ^ n` bits. -/
def allBits (n : ℕ) : ℕ := 2 ^ 2 ^ n - 1

/-- The truth table of the binary digit `i` on the numbers below `2 ^ n`. -/
def column : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i => if i == n then allBits n <<< 2 ^ n else column n i ||| column n i <<< 2 ^ n

/-- The operations on truth tables. -/
def tableOps : Ops ℕ := ⟨(· &&& ·), (· ^^^ ·), allBits 12⟩

/-- No edge has one or four squares present. -/
def hasValence (pres : ℕ) : Bool :=
  rounds.all fun r => decide ((Ops.presentList pres r).length ≠ 1 ∧
    (Ops.presentList pres r).length ≠ 4)

/-- The sectors are closed, without squares their weights vanish, and the signs pass. -/
def presPasses (pres : ℕ) : Bool :=
  !hasValence pres ||
    ((List.range 8).all (fun o => sweep pres (sector pres o) == sector pres o) &&
      (pres != 0 || (leastOctants pres).all fun o => fixedPart pres (sector pres o) % 4 == 0) &&
      tableOps.starValue pres (column 12) == allBits 12)

/-- All masks that agree with `pres` below `n` pass, for masks of `n + k` squares. -/
def allPass : ℕ → ℕ → ℕ → Bool
  | 0, _, pres => presPasses pres
  | k + 1, n, pres => allPass k (n + 1) pres && allPass k (n + 1) (pres ||| 1 <<< n)

private theorem allPass_part0 : allPass 8 4 0 = true := by decide +kernel
private theorem allPass_part1 : allPass 8 4 1 = true := by decide +kernel
private theorem allPass_part2 : allPass 8 4 2 = true := by decide +kernel
private theorem allPass_part3 : allPass 8 4 3 = true := by decide +kernel
private theorem allPass_part4 : allPass 8 4 4 = true := by decide +kernel
private theorem allPass_part5 : allPass 8 4 5 = true := by decide +kernel
private theorem allPass_part6 : allPass 8 4 6 = true := by decide +kernel
private theorem allPass_part7 : allPass 8 4 7 = true := by decide +kernel
private theorem allPass_part8 : allPass 8 4 8 = true := by decide +kernel
private theorem allPass_part9 : allPass 8 4 9 = true := by decide +kernel
private theorem allPass_part10 : allPass 8 4 10 = true := by decide +kernel
private theorem allPass_part11 : allPass 8 4 11 = true := by decide +kernel
private theorem allPass_part12 : allPass 8 4 12 = true := by decide +kernel
private theorem allPass_part13 : allPass 8 4 13 = true := by decide +kernel
private theorem allPass_part14 : allPass 8 4 14 = true := by decide +kernel
private theorem allPass_part15 : allPass 8 4 15 = true := by decide +kernel

/-- A mask passes if both of its next extensions do. -/
theorem allPass_succ (k n pres : ℕ) (h₀ : allPass k (n + 1) pres = true)
    (h₁ : allPass k (n + 1) (pres ||| 1 <<< n) = true) : allPass (k + 1) n pres = true := by
  rw [allPass, h₀, h₁, Bool.and_self]

/-- Every state passes. -/
theorem table_eq_true : allPass 12 0 0 = true :=
  (allPass_succ _ _ _ (allPass_succ _ _ _ (allPass_succ _ _ _ (allPass_succ _ _ _ allPass_part0
    allPass_part8) (allPass_succ _ _ _ allPass_part4 allPass_part12)) (allPass_succ _ _ _
    (allPass_succ _ _ _ allPass_part2 allPass_part10) (allPass_succ _ _ _ allPass_part6
    allPass_part14))) (allPass_succ _ _ _ (allPass_succ _ _ _ (allPass_succ _ _ _ allPass_part1
    allPass_part9) (allPass_succ _ _ _ allPass_part5 allPass_part13)) (allPass_succ _ _ _
    (allPass_succ _ _ _ allPass_part3 allPass_part11) (allPass_succ _ _ _ allPass_part7
    allPass_part15))))

end FloerLinks.Detection.Star
