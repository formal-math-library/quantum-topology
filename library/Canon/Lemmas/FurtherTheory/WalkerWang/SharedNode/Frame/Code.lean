/-
The nodes of a lattice in the frame of its splitting, for computation.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.SignTable.Configurations

/-!
# Nodes in the frame of the splitting

In the frame whose axes are ordered by the splitting, with all three components positive, the
ends at the nodes of a vertex only depend on whether an axis is missing and which one. Vectors
at a node are integer combinations of the three axes and of the splitting vector, so the sign of
each of their determinants is that of a linear form in the components.

## Main definitions

* `FurtherTheory.WalkerWang.Frame.nodeIndex`: the node at which an axis attaches.
* `FurtherTheory.WalkerWang.Frame.formSign`: the sign of a linear form in the components.
* `FurtherTheory.WalkerWang.Frame.checkVertex`: all pairs of visits at the nodes of a vertex are
  in the table.
-/

namespace FurtherTheory.WalkerWang.Frame

open HigherFusion.WalkerWang SignTable

/-- A direction of an axis of the frame. -/
abbrev Dir : Type := Fin 3 × Bool

/-- The six directions. -/
def dirs : List Dir :=
  [(0, true), (0, false), (1, true), (1, false), (2, true), (2, false)]

/-- The rank of a direction along the splitting. -/
def dirRank (d : Dir) : ℕ := bif d.2 then 3 + d.1 else 2 - d.1

/-- Whether a direction is present at a vertex with the missing direction `miss`. -/
def isPresent (miss : Option Dir) (d : Dir) : Bool := decide (miss ≠ some d)

/-- The number of nodes of the vertex. -/
def nodeNumber (miss : Option Dir) : ℕ := bif miss.isSome then 3 else 4

/-- The node at which a direction attaches. -/
def nodeIndex (miss : Option Dir) (d : Dir) : ℕ :=
  min ((dirs.filter fun d' => isPresent miss d' && (dirRank d').blt (dirRank d)).length - 1)
    (nodeNumber miss - 1)

/-- Whether an end is at the node `q`. -/
def isEnd (miss : Option Dir) (q : ℕ) : End → Bool
  | Sum.inl d => isPresent miss d && nodeIndex miss d == q
  | Sum.inr true => (q + 1).blt (nodeNumber miss)
  | Sum.inr false => Nat.blt 0 q

/-- All ends. -/
def allEnds : List End := dirs.map Sum.inl ++ [Sum.inr true, Sum.inr false]

/-- Whether an end leaves along the splitting. -/
def leavesNode : End → Bool
  | Sum.inl d => d.2
  | Sum.inr s => s

/-- The end at the node `q` towards the attachment of a direction. -/
def endToward (miss : Option Dir) (q : ℕ) (d : Dir) : End :=
  bif nodeIndex miss d == q then Sum.inl d else Sum.inr (q.blt (nodeIndex miss d))

/-- The ordered pairs of directions whose corner runs through the node `q`. -/
def cornersAt (miss : Option Dir) (q : ℕ) : List (Dir × Dir) :=
  (dirs.flatMap fun u => dirs.map fun w => (u, w)).filter fun c =>
    isPresent miss c.1 && isPresent miss c.2 && decide (c.1.1 ≠ c.2.1) &&
      Nat.ble (min (nodeIndex miss c.1) (nodeIndex miss c.2)) q &&
      Nat.ble q (max (nodeIndex miss c.1) (nodeIndex miss c.2))

/-- A combination of the splitting vector, with the first coefficient, and the three axes. -/
abbrev FrameVector : Type := ℤ × ℤ × ℤ × ℤ

/-- The coefficient of a direction at an axis. -/
def dirCoeff (d : Dir) (i : Fin 3) : ℤ :=
  bif decide (d.1 = i) then (bif d.2 then 1 else -1) else 0

/-- The vector of an end or of a corner. -/
def nodeVector : End ⊕ Dir × Dir → FrameVector
  | Sum.inl (Sum.inl d) => (0, dirCoeff d 0, dirCoeff d 1, dirCoeff d 2)
  | Sum.inl (Sum.inr s) => (bif s then 1 else -1, 0, 0, 0)
  | Sum.inr (u, w) =>
    (0, dirCoeff u 0 + dirCoeff w 0, dirCoeff u 1 + dirCoeff w 1, dirCoeff u 2 + dirCoeff w 2)

/-- The determinant of three integer vectors. -/
def intDet : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℤ
  | (a, b, c), (d, e, f), (g, h, i) => a * (e * i - f * h) - b * (d * i - f * g) +
    c * (d * h - e * g)

/-- The constant part and the linear part of the determinant of three frame vectors. -/
def detForm : FrameVector → FrameVector → FrameVector → ℤ × ℤ × ℤ × ℤ
  | (k, a), (l, b), (m, c) =>
    let part := fun e : ℤ × ℤ × ℤ =>
      k * intDet e b c + l * intDet a e c + m * intDet a b e
    (intDet a b c, part (1, 0, 0), part (0, 1, 0), part (0, 0, 1))

/-- The code of the sign of an integer. -/
def intSign (a : ℤ) : ℕ := if 0 < a then 1 else if a < 0 then 2 else 0

/-- The sign of a constant or a linear form in components `0 < r₀ < r₁ < r₂`, with `s` that of
`r₀ + r₁ - r₂`; `3` where these do not fix it. -/
def formSign (s : ℕ) : ℤ × ℤ × ℤ × ℤ → ℕ
  | (k, a, b, c) =>
    if a = 0 ∧ b = 0 ∧ c = 0 then intSign k
    else if k ≠ 0 then 3
    else if 0 ≤ a + b + c ∧ 0 ≤ b + c ∧ 0 ≤ c then 1
    else if a + b + c ≤ 0 ∧ b + c ≤ 0 ∧ c ≤ 0 then 2
    else if a = b ∧ c = -a then signMul s (intSign a)
    else 3

/-- The five vectors at a node. -/
def vectorAt (V : List FrameVector) (i : ℕ) : FrameVector := V.getD i (0, 0, 0, 0)

/-- The ten triples among the five vectors. -/
def innerTriples : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (0, 3, 4), (1, 2, 3), (1, 2, 4),
    (1, 3, 4), (2, 3, 4)]

/-- The forms of the ten determinants. -/
def forms (V : List FrameVector) : List (ℤ × ℤ × ℤ × ℤ) :=
  innerTriples.map fun t => detForm (vectorAt V t.1) (vectorAt V t.2.1) (vectorAt V t.2.2)

/-- The code of the signs of the forms, for an orientation `e` and the sign `s`. -/
def formsCode (e s : ℕ) : List (ℤ × ℤ × ℤ × ℤ) → ℕ
  | [] => 0
  | F :: Fs => signMul e (formSign s F) + 4 * formsCode e s Fs

/-- The ten pairs among the five vectors. -/
def innerPairs : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- Whether two frame vectors are opposite. -/
def isOpposite (a b : FrameVector) : Bool :=
  decide (a.1 = -b.1 ∧ a.2.1 = -b.2.1 ∧ a.2.2.1 = -b.2.2.1 ∧ a.2.2.2 = -b.2.2.2)

/-- Whether two frame vectors span a plane without the direction of projection: both are integral
and independent, or one is along the splitting and the other is integral. -/
def isTransverse (a b : FrameVector) : Bool :=
  decide ((a.1 = 0 ∧ b.1 = 0 ∧ (a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 ≠ 0 ∨
      a.2.1 * b.2.2.2 - a.2.2.2 * b.2.1 ≠ 0 ∨ a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1 ≠ 0)) ∨
    (a.1 = 0 ∧ b.1 ≠ 0) ∨ (a.1 ≠ 0 ∧ b.1 = 0))

/-- The mask of the opposite pairs. -/
def oppositeMask (V : List FrameVector) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => (bif isOpposite (vectorAt V p.1) (vectorAt V p.2) then 1 else 0) +
      2 * oppositeMask V ps

/-- The slot of an end in a numbering. -/
def slotIn (E : End × End × End) (e : End) : ℕ :=
  bif decide (e = E.1) then 0 else bif decide (e = E.2.1) then 1 else 2

/-- The number of a pair of passages. -/
def passageNumber (a b c d : ℕ) : ℕ := min a b + 3 * max a b + 9 * min c d + 27 * max c d

/-- Whether an entry of the table has the given code, mask and pair of passages. -/
def isListed (c par r : ℕ) : Bool :=
  (configurationGroups.getD (groupNumber c par) []).any fun e =>
    e.1 == c && e.2.1 == par && e.2.2.any (· == r)

/-- The five vectors at a node for a numbering of its ends and two corners. -/
def nodeVectors (E : End × End × End) (C C' : Dir × Dir) : List FrameVector :=
  [nodeVector (Sum.inl E.1), nodeVector (Sum.inl E.2.1), nodeVector (Sum.inl E.2.2),
    nodeVector (Sum.inr C), nodeVector (Sum.inr C')]

/-- The test of two corners at the node `q`. -/
def checkPair (miss : Option Dir) (q : ℕ) (E : End × End × End) (C C' : Dir × Dir) : Bool :=
  let V := nodeVectors E C C'
  let F := forms V
  let par := oppositeMask V innerPairs
  let r := passageNumber (slotIn E (endToward miss q C.1)) (slotIn E (endToward miss q C.2))
    (slotIn E (endToward miss q C'.1)) (slotIn E (endToward miss q C'.2))
  ([1, 2].all fun e => [0, 1, 2].all fun s => isListed (formsCode e s F) par r) &&
    (F.all fun G => formSign 1 G != 3) &&
    innerPairs.all fun p =>
      isOpposite (vectorAt V p.1) (vectorAt V p.2) ||
        isTransverse (vectorAt V p.1) (vectorAt V p.2)

/-- The numberings of the ends at the node `q` that start from the odd one. -/
def numberings (miss : Option Dir) (q : ℕ) : List (End × End × End) :=
  let l := allEnds.filter (isEnd miss q)
  (l.flatMap fun a => l.flatMap fun b => l.map fun c => (a, b, c)).filter fun E =>
    decide (E.1 ≠ E.2.1 ∧ E.1 ≠ E.2.2 ∧ E.2.1 ≠ E.2.2) &&
      (leavesNode E.2.1 == leavesNode E.2.2) && (leavesNode E.1 != leavesNode E.2.1)

/-- The corners at the node `q`, each from its lower direction. -/
def sortedCornersAt (miss : Option Dir) (q : ℕ) : List (Dir × Dir) :=
  (cornersAt miss q).filter fun C => (dirRank C.1).blt (dirRank C.2)

/-- The test of a vertex with the missing direction `miss`. -/
def checkVertex (miss : Option Dir) : Bool :=
  (List.range (nodeNumber miss)).all fun q =>
    (numberings miss q).all fun E =>
      (sortedCornersAt miss q).all fun C => (sortedCornersAt miss q).all fun C' =>
        decide (C' = C) || checkPair miss q E C C'

end FurtherTheory.WalkerWang.Frame
