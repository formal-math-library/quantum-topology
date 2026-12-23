/-
Coloured words: the pictures of the seams of left-directed foams, cut into layers.
-/
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Logic.Relation

/-!
# Pictures of seams as words

A left-directed foam is read as `N` sheets over a square, numbered from the back to the front, an
`a`-labelled facet being `a` sheets that lie on each other.  The *cut* `k` is open at a point of the
square when the sheets `k - 1` and `k` are apart there.  Along the seams some cut opens or closes,
so the seams are drawn in the square as curves coloured by the numbers `0 < k < N` of the cuts.

This file treats such pictures cut into layers: a level of the picture is the list of the colours
met from left to right, and a layer is a single node between vertical strands.

## Main definitions

* `FoamCat.SpaceFoam.Node`: the minima, maxima and crossings of the seams, and the dots.
* `FoamCat.SpaceFoam.IsPath`: the lists of layers that fit on each other.
* `FoamCat.SpaceFoam.openAt`: the cuts that are open on the left of a word.
* `FoamCat.SpaceFoam.Fit`: the pictures of foams with a given number of sheets.
* `FoamCat.SpaceFoam.Move`, `FoamCat.SpaceFoam.Equivalent`: the moves of pictures.
-/

namespace FoamCat.SpaceFoam

/-- The nodes of the picture of the seams of a foam. -/
inductive Node : Type
  /-- A minimum of a seam of the colour `k`. -/
  | cup (k : ℕ)
  /-- A maximum of a seam of the colour `k`. -/
  | cap (k : ℕ)
  /-- The seam of the colour `k`, on the left below, crosses the seam of the colour `l`. -/
  | cross (k l : ℕ)
  /-- The decoration `e_{j+1}` on a facet made of the sheets `b, …, b + a - 1`. -/
  | dot (b a j : ℕ)
  deriving DecidableEq

namespace Node

/-- The colours of the strands below a node, from left to right. -/
def dom : Node → List ℕ
  | cup _ => []
  | cap k => [k, k]
  | cross k l => [k, l]
  | dot _ _ _ => []

/-- The colours of the strands above a node, from left to right. -/
def cod : Node → List ℕ
  | cup k => [k, k]
  | cap _ => []
  | cross k l => [l, k]
  | dot _ _ _ => []

end Node

/-- A layer of a picture: a node with the colours of the strands to its left and to its right. -/
abbrev Layer : Type := List ℕ × Node × List ℕ

/-- The layers `D` lead from the word `x` at the bottom to the word `y` at the top. -/
def IsPath : List ℕ → List Layer → List ℕ → Prop
  | x, [], y => x = y
  | x, l :: D, y => x = l.1 ++ l.2.1.dom ++ l.2.2 ∧ IsPath (l.1 ++ l.2.1.cod ++ l.2.2) D y

/-- The cuts that are open on the left of the word `v`, when those of `O` are open on its right:
every letter opens or closes its cut. -/
def openAt (O : Finset ℕ) : List ℕ → Finset ℕ
  | [] => O
  | k :: v => symmDiff (openAt O v) {k}

/-- The node `g` fits into a foam with `N` sheets, where the cuts of `O` are open on its right: the
colours of the seams are cuts between the sheets, and a dot sits on a facet. -/
def Node.Fits (N : ℕ) (O : Finset ℕ) : Node → Prop
  | .cup k => 0 < k ∧ k < N
  | .cap k => 0 < k ∧ k < N
  | .cross k l => (0 < k ∧ k < N) ∧ (0 < l ∧ l < N) ∧ k ≠ l
  | .dot b a j => j < a ∧ b + a ≤ N ∧ (b = 0 ∨ b ∈ O) ∧ (b + a = N ∨ b + a ∈ O) ∧
      ∀ k, b < k → k < b + a → k ∉ O

/-- All layers of the picture `D` fit into a foam with `N` sheets. -/
def Fit (N : ℕ) (O : Finset ℕ) (D : List Layer) : Prop :=
  ∀ l ∈ D, (∀ k ∈ l.1 ++ l.2.2, 0 < k ∧ k < N) ∧ l.2.1.Fits N (openAt O l.2.2)

/-- The cut `m` separates the colours of `l`: it is none of them, and lies between two of them. -/
def Separates (m : ℕ) (l : List ℕ) : Prop :=
  m ∉ l ∧ (∃ i ∈ l, i < m) ∧ ∃ i ∈ l, m < i

/-- The moves of pictures, for which the cuts of `O` are open on the right.  They are

* the exchange of the heights of two nodes side by side,
* the two zigzags,
* the turning of a crossing: a seam crosses the left or the right leg of a minimum or a maximum,
* the removal of two crossings of the same seams and the passage of a seam over the crossing of two
  others, when some open cut separates the seams, so that they are not all in the same place,
* the passage of a dot to the other side of a seam that does not bound its facet. -/
inductive Move (O : Finset ℕ) : List Layer → List Layer → Prop
  | exchange (u q v : List ℕ) (g h : Node) : Move O
      [(u, g, q ++ h.dom ++ v), (u ++ g.cod ++ q, h, v)]
      [(u ++ g.dom ++ q, h, v), (u, g, q ++ h.cod ++ v)]
  | zigzagLeft (u v : List ℕ) (k : ℕ) : Move O
      [(u, .cup k, k :: v), (u ++ [k], .cap k, v)] []
  | zigzagRight (u v : List ℕ) (k : ℕ) : Move O
      [(u ++ [k], .cup k, v), (u, .cap k, k :: v)] []
  | turnCup (u v : List ℕ) {k l : ℕ} (h : k ≠ l) : Move O
      [(u, .cup k, l :: v), (u ++ [k], .cross k l, v)]
      [(u ++ [l], .cup k, v), (u, .cross l k, k :: v)]
  | turnCap (u v : List ℕ) {k l : ℕ} (h : k ≠ l) : Move O
      [(u, .cross k l, k :: v), (u ++ [l], .cap k, v)]
      [(u ++ [k], .cross l k, v), (u, .cap k, l :: v)]
  | bigon (u v : List ℕ) {k l m : ℕ} (hm : m ∈ openAt O v) (h : Separates m [k, l]) : Move O
      [(u, .cross k l, v), (u, .cross l k, v)] []
  | triple (u v : List ℕ) {i j k m : ℕ} (hd : [i, j, k].Nodup) (hm : m ∈ openAt O v)
      (h : Separates m [i, j, k]) : Move O
      [(u, .cross i j, k :: v), (u ++ [j], .cross i k, v), (u, .cross j k, i :: v)]
      [(u ++ [i], .cross j k, v), (u, .cross i k, j :: v), (u ++ [k], .cross i j, v)]
  | slideDot (u v : List ℕ) {b a c : ℕ} (j : ℕ) (h : c < b ∨ b + a < c) : Move O
      [(u ++ [c], .dot b a j, v)] [(u, .dot b a j, c :: v)]

/-- The picture `D` with the strands `u` on its left and `v` on its right. -/
def beside (u : List ℕ) (D : List Layer) (v : List ℕ) : List Layer :=
  D.map fun l => (u ++ l.1, l.2.1, l.2.2 ++ v)

/-- A move inside a picture that leads from the word `x` to the word `y`. -/
def Step (O : Finset ℕ) (x y : List ℕ) (D E : List Layer) : Prop :=
  IsPath x D y ∧ IsPath x E y ∧ ∃ P A B S, Move O A B ∧ D = P ++ A ++ S ∧ E = P ++ B ++ S

/-- Two pictures from the word `x` to the word `y` are equivalent when moves lead from one to the
other. -/
def Equivalent (O : Finset ℕ) (x y : List ℕ) : List Layer → List Layer → Prop :=
  Relation.EqvGen (Step O x y)

/-! ### Pictures above each other and beside strands -/

variable {O : Finset ℕ} {x y z : List ℕ} {D D' E E' : List Layer}

@[simp]
theorem isPath_nil : IsPath x [] y ↔ x = y := Iff.rfl

@[simp]
theorem isPath_cons {l : Layer} : IsPath x (l :: D) y ↔
    x = l.1 ++ l.2.1.dom ++ l.2.2 ∧ IsPath (l.1 ++ l.2.1.cod ++ l.2.2) D y := Iff.rfl

theorem isPath_append : IsPath x (D ++ E) z ↔ ∃ y, IsPath x D y ∧ IsPath y E z := by
  induction D generalizing x with
  | nil => simp
  | cons l D ih => simp [ih, and_assoc]

theorem IsPath.append (h : IsPath x D y) (h' : IsPath y E z) : IsPath x (D ++ E) z :=
  isPath_append.2 ⟨y, h, h'⟩

theorem IsPath.right_unique (h : IsPath x D y) (h' : IsPath x D z) : y = z := by
  induction D generalizing x with
  | nil => exact h.symm.trans h'
  | cons l D ih => exact ih h.2 h'.2

theorem IsPath.left_unique (h : IsPath x D z) (h' : IsPath y D z) : x = y := by
  cases D with
  | nil => exact h.trans h'.symm
  | cons l D => exact h.1.trans h'.1.symm

@[simp]
theorem beside_nil_right (u v : List ℕ) : beside u [] v = [] := rfl

@[simp]
theorem beside_cons (u v : List ℕ) (l : Layer) :
    beside u (l :: D) v = (u ++ l.1, l.2.1, l.2.2 ++ v) :: beside u D v := rfl

@[simp]
theorem beside_append (u v : List ℕ) : beside u (D ++ E) v = beside u D v ++ beside u E v :=
  List.map_append

@[simp]
theorem beside_nil_nil : beside [] D [] = D := by
  simp [beside]

theorem beside_beside (u u' v v' : List ℕ) :
    beside u (beside u' D v') v = beside (u ++ u') D (v' ++ v) := by
  simp [beside, Function.comp_def]

theorem IsPath.beside (h : IsPath x D y) (u v : List ℕ) :
    IsPath (u ++ x ++ v) (beside u D v) (u ++ y ++ v) := by
  induction D generalizing x with
  | nil => exact congrArg (fun w => u ++ w ++ v) h
  | cons l D ih =>
    obtain ⟨rfl, h⟩ := h
    rw [beside_cons, isPath_cons]
    exact ⟨by simp, by simpa using ih h⟩

/-! ### The open cuts -/

@[simp]
theorem openAt_nil : openAt O [] = O := rfl

@[simp]
theorem openAt_cons (k : ℕ) (v : List ℕ) : openAt O (k :: v) = symmDiff (openAt O v) {k} := rfl

theorem openAt_append (u v : List ℕ) : openAt O (u ++ v) = openAt (openAt O v) u := by
  induction u with
  | nil => rfl
  | cons k u ih => simp [ih]

/-- The open cuts on the left of a picture do not depend on the height. -/
theorem IsPath.openAt_eq (h : IsPath x D y) : openAt O x = openAt O y := by
  induction D generalizing x with
  | nil => rw [isPath_nil.1 h]
  | cons l D ih =>
    obtain ⟨rfl, h⟩ := h
    rw [← ih h]
    obtain ⟨u, g, v⟩ := l
    simp only [openAt_append]
    congr 1
    cases g <;> simp [Node.dom, Node.cod, symmDiff_right_comm]

/-! ### Moves in context -/

theorem Move.beside {A B : List Layer} (v : List ℕ) (h : Move (openAt O v) A B) (u : List ℕ) :
    Move O (beside u A v) (beside u B v) := by
  cases h with
  | exchange u' q v' g h =>
    have := Move.exchange (O := O) (u ++ u') q (v' ++ v) g h
    simpa [SpaceFoam.beside] using this
  | zigzagLeft u' v' k =>
    have := Move.zigzagLeft (O := O) (u ++ u') (v' ++ v) k
    simpa [SpaceFoam.beside] using this
  | zigzagRight u' v' k =>
    have := Move.zigzagRight (O := O) (u ++ u') (v' ++ v) k
    simpa [SpaceFoam.beside] using this
  | turnCup u' v' h =>
    have := Move.turnCup (O := O) (u ++ u') (v' ++ v) h
    simpa [SpaceFoam.beside] using this
  | turnCap u' v' h =>
    have := Move.turnCap (O := O) (u ++ u') (v' ++ v) h
    simpa [SpaceFoam.beside] using this
  | bigon u' v' hm h =>
    have := Move.bigon (O := O) (u ++ u') (v' ++ v) (by rwa [openAt_append]) h
    simpa [SpaceFoam.beside] using this
  | triple u' v' hd hm h =>
    have := Move.triple (O := O) (u ++ u') (v' ++ v) hd (by rwa [openAt_append]) h
    simpa [SpaceFoam.beside] using this
  | slideDot u' v' j h =>
    have := Move.slideDot (O := O) (u ++ u') (v' ++ v) j h
    simpa [SpaceFoam.beside] using this

theorem Step.beside (v : List ℕ) (h : Step (openAt O v) x y D E) (u : List ℕ) :
    Step O (u ++ x ++ v) (u ++ y ++ v) (beside u D v) (beside u E v) := by
  obtain ⟨hD, hE, P, A, B, S, hm, rfl, rfl⟩ := h
  exact ⟨hD.beside u v, hE.beside u v, SpaceFoam.beside u P v, SpaceFoam.beside u A v,
    SpaceFoam.beside u B v, SpaceFoam.beside u S v, hm.beside v u, by simp, by simp⟩

theorem Step.append_left (hP : IsPath x D y) (h : Step O y z E E') :
    Step O x z (D ++ E) (D ++ E') := by
  obtain ⟨hE, hE', P, A, B, S, hm, rfl, rfl⟩ := h
  exact ⟨hP.append hE, hP.append hE', D ++ P, A, B, S, hm, by simp, by simp⟩

theorem Step.append_right (h : Step O x y D D') (hE : IsPath y E z) :
    Step O x z (D ++ E) (D' ++ E) := by
  obtain ⟨hD, hD', P, A, B, S, hm, rfl, rfl⟩ := h
  exact ⟨hD.append hE, hD'.append hE, P, A, B, S ++ E, hm, by simp, by simp⟩

namespace Equivalent

theorem refl (D : List Layer) : Equivalent O x y D D := Relation.EqvGen.refl D

theorem symm (h : Equivalent O x y D E) : Equivalent O x y E D := Relation.EqvGen.symm _ _ h

theorem trans {F : List Layer} (h : Equivalent O x y D E) (h' : Equivalent O x y E F) :
    Equivalent O x y D F := Relation.EqvGen.trans _ _ _ h h'

/-- Moves lead from pictures to pictures. -/
theorem isPath_iff (h : Equivalent O x y D E) : IsPath x D y ↔ IsPath x E y := by
  induction h with
  | rel D E h => exact ⟨fun _ => h.2.1, fun _ => h.1⟩
  | refl D => rfl
  | symm D E _ ih => exact ih.symm
  | trans D E F _ _ ih ih' => exact ih.trans ih'

/-- A move as an equivalence. -/
theorem of_move {A B : List Layer} (h : Move O A B) (hA : IsPath x A y) (hB : IsPath x B y) :
    Equivalent O x y A B :=
  .rel _ _ ⟨hA, hB, [], A, B, [], h, by simp, by simp⟩

theorem beside (v : List ℕ) (h : Equivalent (openAt O v) x y D E) (u : List ℕ) :
    Equivalent O (u ++ x ++ v) (u ++ y ++ v) (beside u D v) (beside u E v) := by
  induction h with
  | rel D E h => exact .rel _ _ (h.beside v u)
  | refl D => exact .refl _
  | symm D E _ ih => exact ih.symm
  | trans D E F _ _ ih ih' => exact ih.trans ih'

theorem append_left (hD : IsPath x D y) (h : Equivalent O y z E E') :
    Equivalent O x z (D ++ E) (D ++ E') := by
  induction h with
  | rel E E' h => exact .rel _ _ (h.append_left hD)
  | refl E => exact .refl _
  | symm E E' _ ih => exact ih.symm
  | trans E E' F _ _ ih ih' => exact ih.trans ih'

theorem append_right (h : Equivalent O x y D D') (hE : IsPath y E z) :
    Equivalent O x z (D ++ E) (D' ++ E) := by
  induction h with
  | rel D D' h => exact .rel _ _ (h.append_right hE)
  | refl D => exact .refl _
  | symm D D' _ ih => exact ih.symm
  | trans D D' F _ _ ih ih' => exact ih.trans ih'

/-- Pictures above each other. -/
theorem append (h : Equivalent O x y D D') (h' : Equivalent O y z E E') (hD : IsPath x D y)
    (hE : IsPath y E z) : Equivalent O x z (D ++ E) (D' ++ E') :=
  (h.append_right hE).trans (h'.append_left (h.isPath_iff.1 hD))

/-- A move between two pictures. -/
theorem of_move_between {A B : List Layer} (h : Move O A B) (S T : List Layer)
    (hA : IsPath x (S ++ (A ++ T)) y) (hB : IsPath x (S ++ (B ++ T)) y) :
    Equivalent O x y (S ++ (A ++ T)) (S ++ (B ++ T)) :=
  .rel _ _ ⟨hA, hB, S, A, B, T, h, by simp, by simp⟩

/-- A part of a picture may be replaced. -/
theorem within {x' y' : List ℕ} {A B : List Layer} (h : Equivalent O x' y' A B)
    (S T : List Layer) (hS : IsPath x S x') (hT : IsPath y' T y) :
    Equivalent O x y (S ++ (A ++ T)) (S ++ (B ++ T)) :=
  (h.append_right hT).append_left hS

end Equivalent

end FoamCat.SpaceFoam
