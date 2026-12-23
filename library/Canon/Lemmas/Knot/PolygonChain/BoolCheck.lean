/-
Long runs checked on translated natural numbers.
-/
import Canon.Lemmas.Knot.PolygonChain.Check
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Long runs on natural numbers

The kernel evaluates products, sums, truncated differences and comparisons of natural numbers
much faster than those of integers.  A run is therefore replayed on the coordinates translated by
`K`, a vector being kept as the difference of two vectors of natural numbers.

The definitions are small and branch with `Bool.casesOn`, since the cost of unfolding in the
kernel grows with the size of the body.

## Main definitions and results

* `Knot.PolygonChain.runsToB`: a run checked on natural numbers.
* `Knot.PolygonChain.eq_some_of_runsToB`: such a run is a checked run.
-/

namespace Knot.PolygonChain

/-- A point with natural coordinates. -/
abbrev NatPoint : Type := ℕ × ℕ × ℕ

/-- The point whose translate by `(K, K, K)` is `P`. -/
def fromNat (K : ℕ) (P : NatPoint) : Point :=
  ((P.1 : ℤ) - K, (P.2.1 : ℤ) - K, (P.2.2 : ℤ) - K)

/-- The translate of a point, cut off at zero. -/
def toNatPoint (K : ℕ) (p : Point) : NatPoint :=
  ((p.1 + K).toNat, (p.2.1 + K).toNat, (p.2.2 + K).toNat)

/-- The state whose translate is `S`. -/
def fromNatState (K : ℕ) (S : List (List NatPoint)) : List (List Point) :=
  S.map (List.map (fromNat K))

/-- The conjunction, with the second value looked at only if the first holds. -/
def andCase (x y : Bool) : Bool := Bool.casesOn x false y

/-- The disjunction, with the second value looked at only if the first fails. -/
def orCase (x y : Bool) : Bool := Bool.casesOn x y true

/-- The first value is less than the second, values being differences `p - p'` and `q - q'`. -/
def ltDiff (p p' q q' : ℕ) : Bool := Nat.blt (Nat.add p q') (Nat.add q p')

/-- The values `a`, `b`, `c` are all smaller than `p` and `q`, or all larger. -/
def besideNat (a b c p q : ℕ) : Bool :=
  Bool.casesOn (Nat.blt a p)
    (andCase (Nat.blt p a) (andCase (Nat.blt p b) (andCase (Nat.blt p c)
      (andCase (Nat.blt q a) (andCase (Nat.blt q b) (Nat.blt q c))))))
    (andCase (Nat.blt b p) (andCase (Nat.blt c p) (andCase (Nat.blt a q)
      (andCase (Nat.blt b q) (Nat.blt c q)))))

/-- `Knot.PolygonChain.besideNat` for values given as differences. -/
def besideDiff (a a' b b' c c' p p' q q' : ℕ) : Bool :=
  Bool.casesOn (ltDiff a a' p p')
    (andCase (ltDiff p p' a a') (andCase (ltDiff p p' b b') (andCase (ltDiff p p' c c')
      (andCase (ltDiff q q' a a') (andCase (ltDiff q q' b b') (ltDiff q q' c c'))))))
    (andCase (ltDiff b b' p p') (andCase (ltDiff c c' p p') (andCase (ltDiff a a' q q')
      (andCase (ltDiff b b' q q') (ltDiff c c' q q')))))

/-- For values given as differences: `a`, `b`, `c` are at most `p` and `p` is less than `q`, or they
are at least `p` and `p` is greater than `q`.  So `p` is extreme for `a`, `b`, `c`, and `q` lies
beyond it. -/
def extremeDiff (a a' b b' c c' p p' q q' : ℕ) : Bool :=
  orCase
    (andCase (!ltDiff p p' a a') (andCase (!ltDiff p p' b b')
      (andCase (!ltDiff p p' c c') (ltDiff p p' q q'))))
    (andCase (!ltDiff a a' p p') (andCase (!ltDiff b b' p p')
      (andCase (!ltDiff c c' p p') (ltDiff q q' p p'))))

/-- The value of the linear form with coefficients `u`, `v`, `w` at the point `(x, y, z)`. -/
def formAt (u v w x y z : ℕ) : ℕ := Nat.add (Nat.add (Nat.mul u x) (Nat.mul v y)) (Nat.mul w z)

/-- The entry `a b - c d` of a vector product of differences, its positive part. -/
def crossPlus (a a' b b' c c' d d' : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul a b) (Nat.mul a' b')) (Nat.add (Nat.mul c d') (Nat.mul c' d))

/-- The equality of two points given by coordinates. -/
def sameCoords (x y z x' y' z' : ℕ) : Bool :=
  andCase (Nat.beq x x') (andCase (Nat.beq y y') (Nat.beq z z'))

/-- `Knot.PolygonChain.besideDiff` at the values of the functional `(u - u', v - v', w - w')`, the
next nine numbers being the vertices of a triangle, the last six the ends of a segment. -/
def besideAt (u u' v v' w w' a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ) : Bool :=
  besideDiff (formAt u v w a₁ a₂ a₃) (formAt u' v' w' a₁ a₂ a₃)
    (formAt u v w b₁ b₂ b₃) (formAt u' v' w' b₁ b₂ b₃)
    (formAt u v w c₁ c₂ c₃) (formAt u' v' w' c₁ c₂ c₃)
    (formAt u v w p₁ p₂ p₃) (formAt u' v' w' p₁ p₂ p₃)
    (formAt u v w q₁ q₂ q₃) (formAt u' v' w' q₁ q₂ q₃)

/-- `Knot.PolygonChain.extremeDiff` at the values of the functional `(u - u', v - v', w - w')`. -/
def extremeAt (u u' v v' w w' a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ) : Bool :=
  extremeDiff (formAt u v w a₁ a₂ a₃) (formAt u' v' w' a₁ a₂ a₃)
    (formAt u v w b₁ b₂ b₃) (formAt u' v' w' b₁ b₂ b₃)
    (formAt u v w c₁ c₂ c₃) (formAt u' v' w' c₁ c₂ c₃)
    (formAt u v w p₁ p₂ p₃) (formAt u' v' w' p₁ p₂ p₃)
    (formAt u v w q₁ q₂ q₃) (formAt u' v' w' q₁ q₂ q₃)

/-- The point `(p₁, p₂, p₃)` is one of the ends of the base of the triangle. -/
def atBaseEnd (a₁ a₂ a₃ b₁ b₂ b₃ p₁ p₂ p₃ : ℕ) : Bool :=
  orCase (sameCoords p₁ p₂ p₃ a₁ a₂ a₃) (sameCoords p₁ p₂ p₃ b₁ b₂ b₃)

/-- One end of the segment is an end of the base of the triangle, the functional is extreme there on
the triangle, and its value at the other end of the segment is beyond that. -/
def extremeEnd (u u' v v' w w' a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ) : Bool :=
  orCase
    (andCase (atBaseEnd a₁ a₂ a₃ b₁ b₂ b₃ p₁ p₂ p₃)
      (extremeAt u u' v v' w w' a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃))
    (andCase (atBaseEnd a₁ a₂ a₃ b₁ b₂ b₃ q₁ q₂ q₃)
      (extremeAt u u' v v' w w' a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ q₁ q₂ q₃ p₁ p₂ p₃))

/-- The functional `(u - u', v - v', w - w')` separates the segment from the triangle, except
perhaps at an end of the segment which is an end of the base. -/
def separatedAt (u u' v v' w w' a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ) : Bool :=
  orCase (besideAt u u' v v' w w' a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃)
    (extremeEnd u u' v v' w w' a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃)

/-- The vector product of the vectors from `s` to `t` and from `e` to `f` separates the segment
from the triangle. -/
def separatedByCross (s₁ s₂ s₃ t₁ t₂ t₃ e₁ e₂ e₃ f₁ f₂ f₃
    a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ) : Bool :=
  separatedAt
    (crossPlus (Nat.sub t₂ s₂) (Nat.sub s₂ t₂) (Nat.sub f₃ e₃) (Nat.sub e₃ f₃)
      (Nat.sub t₃ s₃) (Nat.sub s₃ t₃) (Nat.sub f₂ e₂) (Nat.sub e₂ f₂))
    (crossPlus (Nat.sub t₃ s₃) (Nat.sub s₃ t₃) (Nat.sub f₂ e₂) (Nat.sub e₂ f₂)
      (Nat.sub t₂ s₂) (Nat.sub s₂ t₂) (Nat.sub f₃ e₃) (Nat.sub e₃ f₃))
    (crossPlus (Nat.sub t₃ s₃) (Nat.sub s₃ t₃) (Nat.sub f₁ e₁) (Nat.sub e₁ f₁)
      (Nat.sub t₁ s₁) (Nat.sub s₁ t₁) (Nat.sub f₃ e₃) (Nat.sub e₃ f₃))
    (crossPlus (Nat.sub t₁ s₁) (Nat.sub s₁ t₁) (Nat.sub f₃ e₃) (Nat.sub e₃ f₃)
      (Nat.sub t₃ s₃) (Nat.sub s₃ t₃) (Nat.sub f₁ e₁) (Nat.sub e₁ f₁))
    (crossPlus (Nat.sub t₁ s₁) (Nat.sub s₁ t₁) (Nat.sub f₂ e₂) (Nat.sub e₂ f₂)
      (Nat.sub t₂ s₂) (Nat.sub s₂ t₂) (Nat.sub f₁ e₁) (Nat.sub e₁ f₁))
    (crossPlus (Nat.sub t₂ s₂) (Nat.sub s₂ t₂) (Nat.sub f₁ e₁) (Nat.sub e₁ f₁)
      (Nat.sub t₁ s₁) (Nat.sub s₁ t₁) (Nat.sub f₂ e₂) (Nat.sub e₂ f₂))
    a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃

/-- The segment is the base of the triangle. -/
def isBase (a₁ a₂ a₃ b₁ b₂ b₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ) : Bool :=
  andCase (sameCoords p₁ p₂ p₃ a₁ a₂ a₃) (sameCoords q₁ q₂ q₃ b₁ b₂ b₃)

/-- The product of the base and the segment, or the normal, separates them. -/
def baseApart (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ) : Bool :=
  orCase
    (separatedByCross a₁ a₂ a₃ b₁ b₂ b₃ p₁ p₂ p₃ q₁ q₂ q₃
      a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃)
    (separatedByCross a₁ a₂ a₃ b₁ b₂ b₃ a₁ a₂ a₃ c₁ c₂ c₃
      a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃)

/-- The product of another side and the segment separates them. -/
def sideApart (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ) : Bool :=
  orCase
    (separatedByCross a₁ a₂ a₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃
      a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃)
    (separatedByCross b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃
      a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃)

/-- The full test on integers, for the segments which pass no quick test. -/
def decidedApart (K a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ) : Bool :=
  decide (Apart (fromNat K (a₁, a₂, a₃)) (fromNat K (b₁, b₂, b₃)) (fromNat K (c₁, c₂, c₃))
    (fromNat K (p₁, p₂, p₃)) (fromNat K (q₁, q₂, q₃)))

/-- The segment is the base or is separated by a functional which is not a coordinate. -/
def crossApart (K a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ) : Bool :=
  orCase (isBase a₁ a₂ a₃ b₁ b₂ b₃ p₁ p₂ p₃ q₁ q₂ q₃)
    (orCase (baseApart a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃)
      (orCase (sideApart a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃)
        (decidedApart K a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃)))

/-- The segment is apart from the triangle, coordinates being tried first. -/
def apartB (K a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ) : Bool :=
  orCase (besideNat a₁ b₁ c₁ p₁ q₁)
    (orCase (besideNat a₂ b₂ c₂ p₂ q₂)
      (orCase (besideNat a₃ b₃ c₃ p₃ q₃)
        (crossApart K a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃)))

/-- Every listed segment is apart from the triangle. -/
def allApartB (K a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℕ) : List (NatPoint × NatPoint) → Bool
  | [] => true
  | e :: es =>
    andCase (apartB K a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ e.1.1 e.1.2.1 e.1.2.2 e.2.1 e.2.2.1 e.2.2.2)
      (allApartB K a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ es)

/-- The edges of a closed vertex list of natural numbers. -/
def natEdges (S : List (List NatPoint)) : List (NatPoint × NatPoint) :=
  S.flatMap fun l => l.zip (l.rotate 1)

/-- The third entry of the vector product of `A B` and `A C` is not zero. -/
def crossNonzero (a₁ a₂ b₁ b₂ c₁ c₂ : ℕ) : Bool :=
  !Nat.beq
    (crossPlus (Nat.sub b₁ a₁) (Nat.sub a₁ b₁) (Nat.sub c₂ a₂) (Nat.sub a₂ c₂)
      (Nat.sub b₂ a₂) (Nat.sub a₂ b₂) (Nat.sub c₁ a₁) (Nat.sub a₁ c₁))
    (crossPlus (Nat.sub b₂ a₂) (Nat.sub a₂ b₂) (Nat.sub c₁ a₁) (Nat.sub a₁ c₁)
      (Nat.sub b₁ a₁) (Nat.sub a₁ b₁) (Nat.sub c₂ a₂) (Nat.sub a₂ c₂))

/-- The three points span a triangle, or the last is between the first two. -/
def spansB (K : ℕ) (A B C : NatPoint) : Bool :=
  orCase (crossNonzero A.1 A.2.1 B.1 B.2.1 C.1 C.2.1)
    (decide (vecProd (diff (fromNat K B) (fromNat K A)) (diff (fromNat K C) (fromNat K A)) ≠
        (0, 0, 0) ∨
      (0 < dot (diff (fromNat K C) (fromNat K A)) (diff (fromNat K B) (fromNat K A)) ∧
        dot (diff (fromNat K C) (fromNat K A)) (diff (fromNat K B) (fromNat K A)) <
          dot (diff (fromNat K B) (fromNat K A)) (diff (fromNat K B) (fromNat K A)))))

/-- The vertex `C` may be put into the edge from `A` to `B` of the translated state. -/
def canInsertB (K : ℕ) (S : List (List NatPoint)) (A B C : NatPoint) : Bool :=
  andCase (spansB K A B C)
    (allApartB K A.1 A.2.1 A.2.2 B.1 B.2.1 B.2.2 C.1 C.2.1 C.2.2 (natEdges S))

/-- A step checked on the translated state. -/
def stepB (K : ℕ) (S : List (List NatPoint)) : Step → Option (List (List NatPoint))
  | .insert i k C =>
    match (S.getD i []).rotate k with
    | A :: B :: l =>
      bif decide (fromNat K (toNatPoint K C) = C) && canInsertB K S A B (toNatPoint K C) then
        some (S.set i (A :: toNatPoint K C :: B :: l))
      else none
    | _ => none
  | .delete i k =>
    match (S.getD i []).rotate k with
    | A :: C :: B :: D :: l =>
      bif canInsertB K (S.set i (A :: B :: D :: l)) A B C then some (S.set i (A :: B :: D :: l))
      else none
    | _ => none

/-- A run checked on translated states. -/
def runB (K : ℕ) : List Step → List (List NatPoint) → Option (List (List NatPoint))
  | [], S => some S
  | s :: steps, S =>
    match stepB K S s with
    | some T => runB K steps T
    | none => none

/-- The run from `S` ends in the state `T`, as checked with translated coordinates. -/
def runsToB (K : ℕ) (steps : List Step) (S T : List (List Point)) : Bool :=
  decide (fromNatState K (S.map (List.map (toNatPoint K))) = S) &&
    match runB K steps (S.map (List.map (toNatPoint K))) with
    | some U => decide (fromNatState K U = T)
    | none => false

/-- The branching conjunction is the conjunction. -/
theorem andCase_eq (x y : Bool) : andCase x y = (x && y) := by cases x <;> rfl

/-- The branching disjunction is the disjunction. -/
theorem orCase_eq (x y : Bool) : orCase x y = (x || y) := by cases x <;> rfl

/-- A truncated difference and its opposite make up the difference. -/
theorem cast_sub_sub_cast_sub (a b : ℕ) :
    ((Nat.sub a b : ℕ) : ℤ) - (Nat.sub b a : ℕ) = (a : ℤ) - b := by
  simp only [Nat.sub_eq]
  omega

/-- The comparison of integers is their order. -/
theorem ltB_eq_decide (a b : ℤ) : ltB a b = decide (a < b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases a <;> cases b <;> simp [ltB] <;> omega

/-- The comparison of natural numbers is that of their translates. -/
theorem blt_eq_ltB (K a b : ℕ) : Nat.blt a b = ltB ((a : ℤ) - K) ((b : ℤ) - K) := by
  rw [ltB_eq_decide, Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]
  omega

/-- The comparison of differences is that of their values, translated. -/
theorem ltDiff_eq_ltB (r : ℤ) (p p' q q' : ℕ) :
    ltDiff p p' q q' = ltB ((p : ℤ) - p' - r) ((q : ℤ) - q' - r) := by
  rw [ltB_eq_decide, ltDiff, Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq,
    Nat.add_eq, Nat.add_eq]
  omega

/-- The test on natural numbers is the test on their translates. -/
theorem besideNat_eq (K a b c p q : ℕ) : besideNat a b c p q =
    beside ((a : ℤ) - K) ((b : ℤ) - K) ((c : ℤ) - K) ((p : ℤ) - K) ((q : ℤ) - K) := by
  simp only [besideNat, beside, andCase_eq, ← blt_eq_ltB K]
  cases Nat.blt a p <;> simp [Bool.and_assoc]

/-- The test on differences is the test on their values, translated. -/
theorem besideDiff_eq (r : ℤ) (a a' b b' c c' p p' q q' : ℕ) :
    besideDiff a a' b b' c c' p p' q q' = beside ((a : ℤ) - a' - r) ((b : ℤ) - b' - r)
      ((c : ℤ) - c' - r) ((p : ℤ) - p' - r) ((q : ℤ) - q' - r) := by
  simp only [besideDiff, beside, andCase_eq, ← ltDiff_eq_ltB r]
  cases ltDiff a a' p p' <;> simp [Bool.and_assoc]

/-- The test on differences, written with their values, translated. -/
theorem extremeDiff_iff (r : ℤ) {a a' b b' c c' p p' q q' : ℕ} :
    extremeDiff a a' b b' c c' p p' q q' = true ↔
      ((a : ℤ) - a' - r ≤ (p : ℤ) - p' - r ∧ (b : ℤ) - b' - r ≤ (p : ℤ) - p' - r ∧
          (c : ℤ) - c' - r ≤ (p : ℤ) - p' - r ∧ (p : ℤ) - p' - r < (q : ℤ) - q' - r) ∨
        ((p : ℤ) - p' - r ≤ (a : ℤ) - a' - r ∧ (p : ℤ) - p' - r ≤ (b : ℤ) - b' - r ∧
          (p : ℤ) - p' - r ≤ (c : ℤ) - c' - r ∧ (q : ℤ) - q' - r < (p : ℤ) - p' - r) := by
  simp only [extremeDiff, andCase_eq, orCase_eq, ltDiff_eq_ltB r, ltB_eq_decide,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_iff, not_lt]

/-- An end on the base of the triangle is one of its two ends. -/
theorem atBaseEnd_iff (K : ℕ) {a₁ a₂ a₃ b₁ b₂ b₃ p₁ p₂ p₃ : ℕ} :
    atBaseEnd a₁ a₂ a₃ b₁ b₂ b₃ p₁ p₂ p₃ = true ↔
      fromNat K (p₁, p₂, p₃) = fromNat K (a₁, a₂, a₃) ∨
        fromNat K (p₁, p₂, p₃) = fromNat K (b₁, b₂, b₃) := by
  simp [atBaseEnd, sameCoords, andCase_eq, orCase_eq, fromNat]

/-- The functional with parts `(u, v, w)` and `(u', v', w')`, read on translated points. -/
theorem dot_fromNat {K : ℕ} {W : Point} {u u' v v' w w' x y z : ℕ}
    (h : W = ((u : ℤ) - u', (v : ℤ) - v', (w : ℤ) - w')) :
    dot W (fromNat K (x, y, z)) =
      ((formAt u v w x y z : ℕ) : ℤ) - (formAt u' v' w' x y z : ℕ) -
        (K : ℤ) * (W.1 + W.2.1 + W.2.2) := by
  subst h
  simp only [dot, fromNat, formAt, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- A separation found on natural numbers separates. -/
theorem separatedBy_of_separatedAt {K : ℕ} {W : Point}
    {u u' v v' w w' a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ}
    (hW : W = ((u : ℤ) - u', (v : ℤ) - v', (w : ℤ) - w'))
    (h : separatedAt u u' v v' w w' a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ = true) :
    SeparatedBy W (fromNat K (a₁, a₂, a₃)) (fromNat K (b₁, b₂, b₃)) (fromNat K (c₁, c₂, c₃))
      (fromNat K (p₁, p₂, p₃)) (fromNat K (q₁, q₂, q₃)) := by
  simp only [separatedAt, besideAt, extremeEnd, extremeAt, orCase_eq, andCase_eq,
    Bool.or_eq_true, Bool.and_eq_true, atBaseEnd_iff K,
    besideDiff_eq ((K : ℤ) * (W.1 + W.2.1 + W.2.2)),
    extremeDiff_iff ((K : ℤ) * (W.1 + W.2.1 + W.2.2))] at h
  simp only [SeparatedBy, dot_fromNat hW]
  exact h

/-- A separation by a vector product found on natural numbers separates. -/
theorem separatedBy_of_separatedByCross {K : ℕ}
    {s₁ s₂ s₃ t₁ t₂ t₃ e₁ e₂ e₃ f₁ f₂ f₃ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ}
    (h : separatedByCross s₁ s₂ s₃ t₁ t₂ t₃ e₁ e₂ e₃ f₁ f₂ f₃
      a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ = true) :
    SeparatedBy (vecProd (diff (fromNat K (t₁, t₂, t₃)) (fromNat K (s₁, s₂, s₃)))
        (diff (fromNat K (f₁, f₂, f₃)) (fromNat K (e₁, e₂, e₃))))
      (fromNat K (a₁, a₂, a₃)) (fromNat K (b₁, b₂, b₃)) (fromNat K (c₁, c₂, c₃))
      (fromNat K (p₁, p₂, p₃)) (fromNat K (q₁, q₂, q₃)) := by
  refine separatedBy_of_separatedAt ?_ h
  simp only [vecProd, diff, fromNat, crossPlus, Nat.add_eq, Nat.mul_eq, sub_sub_sub_cancel_right]
  push_cast
  rw [← cast_sub_sub_cast_sub t₁ s₁, ← cast_sub_sub_cast_sub t₂ s₂, ← cast_sub_sub_cast_sub t₃ s₃,
    ← cast_sub_sub_cast_sub f₁ e₁, ← cast_sub_sub_cast_sub f₂ e₂, ← cast_sub_sub_cast_sub f₃ e₃]
  simp only [Prod.mk.injEq, Nat.sub_eq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- A test passed on natural numbers proves that the segment is apart. -/
theorem apart_of_apartB {K a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ}
    (h : apartB K a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ = true) :
    Apart (fromNat K (a₁, a₂, a₃)) (fromNat K (b₁, b₂, b₃)) (fromNat K (c₁, c₂, c₃))
      (fromNat K (p₁, p₂, p₃)) (fromNat K (q₁, q₂, q₃)) := by
  simp only [apartB, crossApart, baseApart, sideApart, decidedApart, orCase_eq,
    Bool.or_eq_true, decide_eq_true_eq, besideNat_eq K] at h
  rcases h with h | h | h | h | (h | h) | (h | h) | h
  · exact Or.inl (by simp [boxApart, fromNat, h])
  · exact Or.inl (by simp [boxApart, fromNat, h])
  · exact Or.inl (by simp [boxApart, fromNat, h])
  · simp only [isBase, sameCoords, andCase_eq, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := h
    exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨_, by simp [candidates], separatedBy_of_separatedByCross h⟩)
  · exact Or.inr (Or.inr ⟨_, by simp [candidates], separatedBy_of_separatedByCross h⟩)
  · exact Or.inr (Or.inr ⟨_, by simp [candidates], separatedBy_of_separatedByCross h⟩)
  · exact Or.inr (Or.inr ⟨_, by simp [candidates], separatedBy_of_separatedByCross h⟩)
  · exact h

/-- A check on the translated edges proves that the edges are apart. -/
theorem apart_of_allApartB {K a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℕ} :
    ∀ {es : List (NatPoint × NatPoint)}, allApartB K a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ es = true →
      ∀ e ∈ es, Apart (fromNat K (a₁, a₂, a₃)) (fromNat K (b₁, b₂, b₃))
        (fromNat K (c₁, c₂, c₃)) (fromNat K e.1) (fromNat K e.2)
  | [], _ => by simp
  | _ :: es, h => by
    simp only [allApartB, andCase_eq, Bool.and_eq_true] at h
    exact List.forall_mem_cons.2 ⟨apart_of_apartB h.1, apart_of_allApartB h.2⟩

/-- The edges of the state of a translated state. -/
theorem allEdges_fromNatState (K : ℕ) (S : List (List NatPoint)) :
    allEdges (fromNatState K S) = (natEdges S).map (Prod.map (fromNat K) (fromNat K)) := by
  induction S with
  | nil => rfl
  | cons l S ih =>
    simp only [allEdges, fromNatState, natEdges, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih, List.map_append, edgesOf, ← List.map_rotate, List.zip_map]

/-- A nonzero third entry makes the vector product nonzero. -/
theorem vecProd_ne_zero_of_crossNonzero {K : ℕ} {A B C : NatPoint}
    (h : crossNonzero A.1 A.2.1 B.1 B.2.1 C.1 C.2.1 = true) :
    vecProd (diff (fromNat K B) (fromNat K A)) (diff (fromNat K C) (fromNat K A)) ≠ (0, 0, 0) := by
  intro h0
  have hz := congrArg (fun p : Point => p.2.2) h0
  simp only [vecProd, diff, fromNat, sub_sub_sub_cancel_right] at hz
  simp only [crossNonzero, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at h
  refine h (Int.ofNat_inj.1 ?_)
  simp only [crossPlus, Nat.add_eq, Nat.mul_eq]
  rw [← cast_sub_sub_cast_sub B.1 A.1, ← cast_sub_sub_cast_sub B.2.1 A.2.1,
    ← cast_sub_sub_cast_sub C.1 A.1, ← cast_sub_sub_cast_sub C.2.1 A.2.1] at hz
  push_cast
  refine sub_eq_zero.1 (Eq.trans ?_ hz)
  ring

/-- An insertion allowed on the translated state is allowed. -/
theorem canInsert_of_canInsertB {K : ℕ} {S : List (List NatPoint)} {A B C : NatPoint}
    (h : canInsertB K S A B C = true) :
    CanInsert (fromNatState K S) (fromNat K A) (fromNat K B) (fromNat K C) := by
  simp only [canInsertB, spansB, andCase_eq, orCase_eq, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  refine ⟨h.1.elim (fun h' => Or.inl (vecProd_ne_zero_of_crossNonzero h')) id, fun e he => ?_⟩
  rw [allEdges_fromNatState, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact apart_of_allApartB h.2 e' he'

/-- A step checked on the translated state is a checked step. -/
theorem applyStep_eq_some_of_stepB {K : ℕ} {S T : List (List NatPoint)} {s : Step}
    (h : stepB K S s = some T) : applyStep (fromNatState K S) s = some (fromNatState K T) := by
  have hget : ∀ i k, ((fromNatState K S).getD i []).rotate k =
      ((S.getD i []).rotate k).map (fromNat K) := by
    intro i k
    rw [List.map_rotate, fromNatState, ← List.getD_map (f := List.map (fromNat K))]
    rfl
  cases s with
  | insert i k C =>
    simp only [stepB] at h
    split at h
    · rename_i A B l heq
      rw [cond_eq_ite] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [Option.some.injEq] at h
        have hins := canInsert_of_canInsertB hc.2
        rw [hc.1] at hins
        simp only [applyStep, hget, heq, List.map_cons]
        rw [if_pos hins, ← h]
        simp only [fromNatState, List.map_set, List.map_cons, hc.1]
      · simp at h
    · simp at h
  | delete i k =>
    simp only [stepB] at h
    split at h
    · rename_i A C B D l heq
      rw [cond_eq_ite] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        have hins := canInsert_of_canInsertB hc
        have hset : fromNatState K (S.set i (A :: B :: D :: l)) = (fromNatState K S).set i
            (fromNat K A :: fromNat K B :: fromNat K D :: l.map (fromNat K)) := by
          simp only [fromNatState, List.map_set, List.map_cons]
        rw [hset] at hins
        simp only [applyStep, hget, heq, List.map_cons]
        rw [if_pos hins, ← h, hset]
      · simp at h
    · simp at h

/-- A run checked on translated states is a checked run. -/
theorem eq_some_of_runB {K : ℕ} : ∀ {steps : List Step} {S T : List (List NatPoint)},
    runB K steps S = some T → run steps (fromNatState K S) = some (fromNatState K T)
  | [], _, _, h => by
    simp only [runB, Option.some.injEq] at h
    rw [run, h]
  | s :: steps, S, T, h => by
    simp only [runB] at h
    split at h
    · rename_i U hU
      rw [run, applyStep_eq_some_of_stepB hU, Option.bind_some]
      exact eq_some_of_runB h
    · simp at h

/-- **A run checked with translated coordinates is a checked run.** -/
theorem eq_some_of_runsToB {K : ℕ} {steps : List Step} {S T : List (List Point)}
    (h : runsToB K steps S T = true) : run steps S = some T := by
  simp only [runsToB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hS, h⟩ := h
  split at h
  · rename_i U hU
    rw [decide_eq_true_eq] at h
    rw [← hS, ← h]
    exact eq_some_of_runB hU
  · simp at h

end Knot.PolygonChain
