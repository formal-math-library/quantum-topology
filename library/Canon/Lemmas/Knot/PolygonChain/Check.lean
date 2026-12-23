/-
Integer certificates of triangle moves.
-/
import Mathlib.Data.List.Rotate

/-!
# Checking chains of triangle moves with integers

A state is a list of vertex lists with integer coordinates, one for each component.  A segment
misses a triangle, except perhaps in a shared end point of the base, if one of finitely many
integer functionals separates the two; the candidates are the axes of the separating axis test.

## Main definitions

* `Knot.PolygonChain.IsValid`: the state is checked to be embedded.
* `Knot.PolygonChain.Step`: insertion or deletion of a vertex.
* `Knot.PolygonChain.applyStep`, `Knot.PolygonChain.run`: checked steps and chains of steps.
-/

namespace Knot.PolygonChain

/-- A point with integer coordinates. -/
abbrev Point : Type := ℤ × ℤ × ℤ

/-- The scalar product. -/
def dot (w p : Point) : ℤ := w.1 * p.1 + w.2.1 * p.2.1 + w.2.2 * p.2.2

/-- The vector from `q` to `p`. -/
def diff (p q : Point) : Point := (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2)

/-- The vector product. -/
def vecProd (u v : Point) : Point :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

/-- The order of the integers, evaluated in the kernel by the order of the natural numbers. -/
def ltB : ℤ → ℤ → Bool
  | .ofNat a, .ofNat b => Nat.blt a b
  | .negSucc a, .negSucc b => Nat.blt b a
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false

/-- The values `a`, `b`, `c` are all smaller than `p` and `q`, or all larger. -/
def beside (a b c p q : ℤ) : Bool :=
  bif ltB a p then ltB b p && ltB c p && ltB a q && ltB b q && ltB c q
  else ltB p a && ltB p b && ltB p c && ltB q a && ltB q b && ltB q c

/-- A coordinate separates the segment from the triangle. -/
def boxApart (A B C P Q : Point) : Bool :=
  beside A.1 B.1 C.1 P.1 Q.1 || beside A.2.1 B.2.1 C.2.1 P.2.1 Q.2.1 ||
    beside A.2.2 B.2.2 C.2.2 P.2.2 Q.2.2

/-- The functional `w` separates the segment from `P` to `Q` from the triangle `A B C`, except
perhaps at an end of the segment which is an end of the base `A B`. -/
abbrev SeparatedBy (w A B C P Q : Point) : Prop :=
  beside (dot w A) (dot w B) (dot w C) (dot w P) (dot w Q) = true ∨
    ((P = A ∨ P = B) ∧
      ((dot w A ≤ dot w P ∧ dot w B ≤ dot w P ∧ dot w C ≤ dot w P ∧ dot w P < dot w Q) ∨
        (dot w P ≤ dot w A ∧ dot w P ≤ dot w B ∧ dot w P ≤ dot w C ∧ dot w Q < dot w P))) ∨
    ((Q = A ∨ Q = B) ∧
      ((dot w A ≤ dot w Q ∧ dot w B ≤ dot w Q ∧ dot w C ≤ dot w Q ∧ dot w Q < dot w P) ∨
        (dot w Q ≤ dot w A ∧ dot w Q ≤ dot w B ∧ dot w Q ≤ dot w C ∧ dot w P < dot w Q)))

/-- The functionals that are tried. -/
def candidates (A B C P Q : Point) : List Point :=
  let a := diff B A
  let b := diff C A
  let c := diff C B
  let d := diff Q P
  let N := vecProd a b
  [N, vecProd a d, (1, 0, 0), (0, 1, 0), (0, 0, 1), a, d, vecProd b d, vecProd c d, vecProd N a,
    vecProd N b, vecProd N c, vecProd N d, vecProd (vecProd a (diff P A)) a,
    vecProd (vecProd a d) a, vecProd (vecProd a d) d]

/-- The segment from `P` to `Q` is the base `A B` or is separated from the triangle. -/
abbrev Apart (A B C P Q : Point) : Prop :=
  boxApart A B C P Q = true ∨ (P, Q) = (A, B) ∨
    ∃ w ∈ candidates A B C P Q, SeparatedBy w A B C P Q

/-- The edges of a closed vertex list. -/
def edgesOf (l : List Point) : List (Point × Point) := l.zip (l.rotate 1)

/-- The edges of a state. -/
def allEdges (S : List (List Point)) : List (Point × Point) := S.flatMap edgesOf

/-- The edge `e` is apart from the other edges of the state. -/
def EdgeApart (S : List (List Point)) (e : Point × Point) : Prop :=
  ∀ e' ∈ allEdges S, Apart e.1 e.2 e.2 e'.1 e'.2

instance (S : List (List Point)) : DecidablePred (EdgeApart S) := fun e =>
  inferInstanceAs (Decidable (∀ e' ∈ allEdges S, Apart e.1 e.2 e.2 e'.1 e'.2))

/-- Every component has three vertices, no vertex is repeated and two edges are apart. -/
abbrev IsValid (S : List (List Point)) : Prop :=
  (∀ l ∈ S, 3 ≤ l.length) ∧ S.flatten.Nodup ∧
    ∀ e ∈ allEdges S, EdgeApart S e

/-- The vertex `C` may be put into the edge from `A` to `B` of the state: it subdivides the edge
or spans a triangle with it, and the other edges are apart from the three points. -/
def CanInsert (S : List (List Point)) (A B C : Point) : Prop :=
  (vecProd (diff B A) (diff C A) ≠ (0, 0, 0) ∨
      (0 < dot (diff C A) (diff B A) ∧
        dot (diff C A) (diff B A) < dot (diff B A) (diff B A))) ∧
    ∀ e ∈ allEdges S, Apart A B C e.1 e.2

instance (S : List (List Point)) (A B C : Point) : Decidable (CanInsert S A B C) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A step at the vertex of number `k` of the component `i`: `insert` puts the vertex `C` after
it, `delete` removes the vertex after it.  The changed component then starts at that vertex. -/
inductive Step
  | insert (i k : ℕ) (C : Point)
  | delete (i k : ℕ)

/-- A checked step. -/
def applyStep (S : List (List Point)) : Step → Option (List (List Point))
  | .insert i k C =>
    match (S.getD i []).rotate k with
    | A :: B :: l => if CanInsert S A B C then some (S.set i (A :: C :: B :: l)) else none
    | _ => none
  | .delete i k =>
    match (S.getD i []).rotate k with
    | A :: C :: B :: D :: l =>
      if CanInsert (S.set i (A :: B :: D :: l)) A B C then some (S.set i (A :: B :: D :: l))
      else none
    | _ => none

/-- A checked chain of steps. -/
def run : List Step → List (List Point) → Option (List (List Point))
  | [], S => some S
  | s :: steps, S => (applyStep S s).bind (run steps)

end Knot.PolygonChain
