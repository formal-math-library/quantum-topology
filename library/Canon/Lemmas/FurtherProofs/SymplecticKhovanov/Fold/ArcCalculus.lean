/-
Small arcs and half twists: every crossing of a braid word gets points of its own.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.ArcWord

/-!
# Folding a braid

Lagrangian submanifolds of the fibres over the points of a line are moved by half twists of
neighbouring points, and a small arc in a gap gives one over two more points.  From the relations
between arcs and half twists and from one snake it follows that the value of a pair does not change
when every half twist of a word gets points of its own.

## Main definitions

* `SeidelSmith.ArcCalculus`: arcs, half twists and a value of pairs, with their relations.
* `SymplecticKhovanov.ArcWord.crossed`: the arcs and half twists of a folded braid word below the
  line.

## Main results

* `SeidelSmith.ArcCalculus.pairing_cup_arcs`: a snake round a block of arcs.
* `SeidelSmith.ArcCalculus.pairing_twists`: folding.
-/

namespace SymplecticKhovanov.ArcWord

/-- The arcs and half twists that the folded braid word `w` adds to `u` below the line: for a letter
at the strands `i` and `i + 1`, nested arcs that bend all strands from `i` on, and a half twist of
the two innermost ends on the right. -/
def crossed {n : ℕ} (u : List (ℕ ⊕ ℕ × Bool)) (w : List (Fin (n - 1) × Bool)) :
    List (ℕ ⊕ ℕ × Bool) :=
  w.foldl (fun u x => .inr (2 * n - x.1, x.2) :: ((nest (n - x.1) n).map .inl ++ u)) u

theorem upper_append {n : ℕ} (u v : List ℕ) (w : List (Fin (n - 1) × Bool)) :
    upper (u ++ v) w = upper u w ++ v := by
  induction w generalizing u with
  | nil => rfl
  | cons x w ih =>
    change upper (_ ++ (u ++ v)) w = upper (_ ++ u) w ++ v
    rw [← ih, List.append_assoc]

theorem crossed_append {n : ℕ} (u v : List (ℕ ⊕ ℕ × Bool)) (w : List (Fin (n - 1) × Bool)) :
    crossed (u ++ v) w = crossed u w ++ v := by
  induction w generalizing u with
  | nil => rfl
  | cons x w ih =>
    change crossed (_ :: (_ ++ (u ++ v))) w = crossed (_ :: (_ ++ u)) w ++ v
    rw [← ih, List.cons_append, List.append_assoc]

end SymplecticKhovanov.ArcWord

open SymplecticKhovanov.ArcWord

namespace SeidelSmith

/-- A calculus of small arcs and half twists.  An object of size `m` has `2 * m` points on a line;
`cup i` puts a small arc into the gap after the first `i` points, `twist j b` exchanges the points
`j` and `j + 1`, in the direction `b`.  Two objects of one size have a value, which half twists and
snakes keep. -/
structure ArcCalculus (Obj V : Type*) where
  /-- Half the number of points. -/
  size : Obj → ℕ
  /-- A small arc after the first points. -/
  cup : ℕ → Obj → Obj
  /-- A half twist of two neighbouring points. -/
  twist : ℕ → Bool → Obj → Obj
  /-- The value of a pair. -/
  pairing : Obj → Obj → V
  size_cup : ∀ i A, size (cup i A) = size A + 1
  size_twist : ∀ j b A, size (twist j b A) = size A
  twist_not : ∀ {j b A}, j + 2 ≤ 2 * size A → twist j (!b) (twist j b A) = A
  twist_comm : ∀ {i j b c A}, i + 2 ≤ j → j + 2 ≤ 2 * size A →
    twist i b (twist j c A) = twist j c (twist i b A)
  cup_twist_left : ∀ {i j b A}, j + 2 ≤ i → i ≤ 2 * size A →
    cup i (twist j b A) = twist j b (cup i A)
  cup_twist_right : ∀ {i j b A}, i ≤ j → j + 2 ≤ 2 * size A →
    cup i (twist j b A) = twist (j + 2) b (cup i A)
  cup_succ : ∀ {i A} (b), i < 2 * size A → cup (i + 1) A = twist i b (twist (i + 1) b (cup i A))
  cup_cup : ∀ {i j A}, i ≤ j → j ≤ 2 * size A → cup i (cup j A) = cup (j + 2) (cup i A)
  pairing_twist : ∀ {j b A B}, size A = size B → j + 2 ≤ 2 * size A →
    pairing (twist j b A) (twist j b B) = pairing A B
  pairing_cup : ∀ {i A B}, size A = size B → i < 2 * size A →
    pairing (cup i A) (cup (i + 1) B) = pairing A B

namespace ArcCalculus

variable {Obj V : Type*} (S : ArcCalculus Obj V) {A B : Obj} {i j l r : ℕ} {b c : Bool}
  {u : List ℕ}

attribute [simp] size_cup size_twist

attribute [local simp] length_nest

/-- The point `r + l` moves to the place `r`, past the `l` points between. -/
def pull (r : ℕ) (b : Bool) : ℕ → Obj → Obj
  | 0, A => A
  | l + 1, A => pull r b l (S.twist (r + l) b A)

@[simp]
theorem size_pull (A : Obj) : S.size (S.pull r b l A) = S.size A := by
  induction l generalizing A with
  | zero => rfl
  | succ l ih => rw [pull, ih, size_twist]

theorem pull_add (l' : ℕ) (A : Obj) :
    S.pull r b (l + l') A = S.pull r b l (S.pull (r + l) b l' A) := by
  induction l' generalizing A with
  | zero => rfl
  | succ l' ih => rw [← Nat.add_assoc, pull, ih, pull, Nat.add_assoc]

theorem twist_pull (h : r + l + 1 ≤ j) (hj : j + 2 ≤ 2 * S.size A) :
    S.twist j c (S.pull r b l A) = S.pull r b l (S.twist j c A) := by
  induction l generalizing A with
  | zero => rfl
  | succ l ih =>
    rw [pull, ih (by omega) (by simpa using hj), pull, S.twist_comm (by omega) hj]

theorem cup_pull_left (h : r + l + 1 ≤ i) (hi : i ≤ 2 * S.size A) :
    S.cup i (S.pull r b l A) = S.pull r b l (S.cup i A) := by
  induction l generalizing A with
  | zero => rfl
  | succ l ih =>
    rw [pull, ih (by omega) (by simpa using hi), pull, S.cup_twist_left (by omega) hi]

theorem cup_pull_right (h : i ≤ r) (hr : r + l + 1 ≤ 2 * S.size A) :
    S.cup i (S.pull r b l A) = S.pull (r + 2) b l (S.cup i A) := by
  induction l generalizing A with
  | zero => rfl
  | succ l ih =>
    rw [pull, ih (by simp; omega), pull, S.cup_twist_right (by omega) (by omega),
      Nat.add_right_comm]

/-- A small arc between two points that a third one passes. -/
theorem cup_pull_succ (hi : i ≤ l) (hr : r + l + 1 ≤ 2 * S.size A) :
    S.cup (r + i + 1) (S.pull r b l A) = S.pull r b (l + 2) (S.cup (r + i) A) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pull_add, S.cup_pull_left le_rfl (by simp; omega), S.cup_succ b (by simp; omega),
    S.cup_pull_right le_rfl (by omega), show i + k + 2 = i + (1 + 1 + k) by omega, pull_add,
    pull_add, pull_add]
  rfl

/-- The arcs of a word, the last one first. -/
def arcs (u : List ℕ) (A : Obj) : Obj := u.foldr S.cup A

@[simp]
theorem size_arcs (u : List ℕ) (A : Obj) : S.size (S.arcs u A) = S.size A + u.length := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.length_cons, ← Nat.add_assoc, ← ih]; exact S.size_cup _ _

/-- The arcs of the word lie between the points after the first `r` ones that the word puts in. -/
def IsBlock (r : ℕ) : List ℕ → Prop
  | [] => True
  | i :: u => r ≤ i ∧ i ≤ r + 2 * u.length ∧ IsBlock r u

/-- **A point passes a block.** -/
theorem arcs_succ (hu : IsBlock r u) (b : Bool) (hr : r < 2 * S.size A) :
    S.arcs (u.map (· + 1)) A = S.pull r b (2 * u.length) (S.arcs u A) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    obtain ⟨h, h', hu⟩ := hu
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    change S.cup (r + k + 1) (S.arcs _ A) = S.pull r b _ (S.cup _ (S.arcs u A))
    rw [ih hu, S.cup_pull_succ (by omega) (by simp; omega)]
    rfl

/-- An arc on the right of a block. -/
theorem arcs_cup (hu : IsBlock r u) (h : r ≤ i) (hi : i ≤ 2 * S.size A) :
    S.arcs u (S.cup i A) = S.cup (i + 2 * u.length) (S.arcs u A) := by
  induction u with
  | nil => rfl
  | cons k u ih =>
    change S.cup k (S.arcs u _) = S.cup _ (S.cup k (S.arcs u A))
    rw [ih hu.2.2, S.cup_cup (by have := hu.2.1; omega) (by simp; omega)]
    rfl

/-- A half twist on the left of a block. -/
theorem arcs_twist_left (hu : IsBlock r u) (hj : j + 2 ≤ r) (hr : r ≤ 2 * S.size A) :
    S.arcs u (S.twist j b A) = S.twist j b (S.arcs u A) := by
  induction u with
  | nil => rfl
  | cons k u ih =>
    obtain ⟨h, h', hu⟩ := hu
    change S.cup k (S.arcs u _) = S.twist j b (S.cup k (S.arcs u A))
    rw [ih hu, S.cup_twist_left (by omega) (by simp; omega)]

/-- A half twist on the right of a block. -/
theorem arcs_twist_right (hu : IsBlock r u) (hj : r ≤ j) (hr : j + 2 ≤ 2 * S.size A) :
    S.arcs u (S.twist j b A) = S.twist (j + 2 * u.length) b (S.arcs u A) := by
  induction u with
  | nil => rfl
  | cons k u ih =>
    obtain ⟨h, h', hu⟩ := hu
    change S.cup k (S.arcs u _) = S.twist _ b (S.cup k (S.arcs u A))
    rw [ih hu, S.cup_twist_right (by omega) (by simp; omega)]
    rfl

/-- A small arc on the one side passes the points that two points pass on the other side. -/
theorem pairing_cup_pull (hs : S.size B = S.size A + 1) (hl : j + l ≤ 2 * S.size A) :
    S.pairing (S.cup j A) (S.pull (j + 1) b l (S.pull j b l B)) =
      S.pairing (S.cup (j + l) A) B := by
  induction l generalizing B with
  | zero => rfl
  | succ l ih =>
    have h : S.cup (j + l) A = S.twist (j + l + 1) b (S.twist (j + l) b (S.cup (j + l + 1) A)) := by
      rw [S.cup_succ (!b) (by omega)]
      have h1 := S.twist_not (j := j + l) (b := !b)
        (A := S.twist (j + l + 1) (!b) (S.cup (j + l) A)) (by simp; omega)
      have h2 := S.twist_not (j := j + l + 1) (b := !b) (A := S.cup (j + l) A) (by simp; omega)
      rw [Bool.not_not] at h1 h2
      rw [h1, h2]
    rw [pull, pull, S.twist_pull (by omega) (by simp; omega), ih (by simpa using hs) (by omega), h,
      show j + 1 + l = j + l + 1 by omega, S.pairing_twist (by simp [hs]) (by simp; omega),
      S.pairing_twist (by simp [hs]) (by simp; omega), Nat.add_assoc]

/-- **A snake round a block.** -/
theorem pairing_cup_arcs (hu : IsBlock j u) (hs : S.size A = S.size B + u.length)
    (hj : j < 2 * S.size B) :
    S.pairing (S.cup j A) (S.arcs (u.map (· + 2)) (S.cup (j + 1) B)) =
      S.pairing A (S.arcs u B) := by
  have hu' : ∀ {v : List ℕ}, IsBlock j v → IsBlock (j + 1) (v.map (· + 1)) := fun {v} hv => by
    induction v with
    | nil => trivial
    | cons i v ih => exact ⟨Nat.succ_le_succ hv.1, by have := hv.2.1; simp; omega, ih hv.2.2⟩
  rw [show u.map (· + 2) = (u.map (· + 1)).map (· + 1) by simp, S.arcs_succ (hu' hu) true
    (by simp; omega), S.arcs_succ hu true (by simp; omega), List.length_map,
    S.pairing_cup_pull (by simp; omega) (by omega), S.arcs_cup hu (by omega) (by omega),
    Nat.add_right_comm, S.pairing_cup (by simpa using hs) (by omega)]

theorem isBlock_nest (q r : ℕ) : IsBlock r (nest q r) := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨by omega, by rw [length_nest]; omega, ih⟩

theorem map_nest (q r k : ℕ) : (nest q r).map (· + k) = nest q (r + k) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [nest, List.map_cons, ih, Nat.add_right_comm, nest]

/-- The outermost arc of a nest may come first. -/
theorem arcs_nest_succ (q r : ℕ) (A : Obj) :
    S.arcs (nest (q + 1) r) A = S.arcs (nest q (r + 1)) (S.cup r A) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change S.cup (r + (q + 1)) (S.arcs (nest (q + 1) r) A) =
      S.cup (r + 1 + q) (S.arcs (nest q (r + 1)) _)
    rw [ih, Nat.add_right_comm, Nat.add_assoc]

/-- **The snake of several strands.** -/
theorem pairing_arcs_nest (q : ℕ) (hs : S.size A = S.size B) (hr : r + q ≤ 2 * S.size A) :
    S.pairing (S.arcs (nest q r) A) (S.arcs (nest q (r + q)) B) = S.pairing A B := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [← Nat.add_assoc, S.arcs_nest_succ q (r + q + 1), ← map_nest q (r + q) 2]
    exact (S.pairing_cup_arcs (isBlock_nest q _) ((S.size_arcs _ _).trans (by simp [hs]))
      (by omega)).trans (ih (by omega))

/-- A half twist on the one side is the opposite one on the other. -/
theorem pairing_twist_right (b : Bool) (hs : S.size A = S.size B) (hj : j + 2 ≤ 2 * S.size A) :
    S.pairing A (S.twist j b B) = S.pairing (S.twist j (!b) A) B := by
  rw [← S.pairing_twist (b := !b) (by simpa using hs) hj, S.twist_not (hs ▸ hj)]

/-- **A half twist gets points of its own.** -/
theorem pairing_twist_eq {n : ℕ} (b : Bool) (hs : S.size A = S.size B) (hi : i + 2 ≤ n)
    (hn : n ≤ 2 * S.size A) : S.pairing A (S.twist i b B) = S.pairing
      (S.arcs (nest (n - i) i) A) (S.twist (2 * n - i) b (S.arcs (nest (n - i) n) B)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ n by omega)
  rw [Nat.add_sub_cancel_left, S.pairing_twist_right b hs (by omega),
    S.pairing_twist_right b (by simp [hs]) (by simp; omega), ← S.pairing_arcs_nest q (r := i)
    (by simpa using hs) (by simpa using hn),
    S.arcs_twist_right (isBlock_nest q i) le_rfl (by omega), length_nest,
    show i + 2 * q = 2 * (i + q) - i by omega]

/-- One step: a small arc or a half twist. -/
def step : ℕ ⊕ ℕ × Bool → Obj → Obj
  | .inl i => S.cup i
  | .inr x => S.twist x.1 x.2

/-- The steps of a word, the last one first. -/
def steps (u : List (ℕ ⊕ ℕ × Bool)) (A : Obj) : Obj := u.foldr S.step A

theorem steps_append (u v : List (ℕ ⊕ ℕ × Bool)) (A : Obj) :
    S.steps (u ++ v) A = S.steps u (S.steps v A) := List.foldr_append

theorem steps_inl (u : List ℕ) (A : Obj) : S.steps (u.map .inl) A = S.arcs u A := List.foldr_map

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The half twists of a braid word. -/
def twists (w : List (Fin (n - 1) × Bool)) (B : Obj) : Obj := w.foldr (fun x => S.twist x.1 x.2) B

@[simp]
theorem size_twists (B : Obj) : S.size (S.twists w B) = S.size B := by
  induction w with
  | nil => rfl
  | cons x w ih => exact (S.size_twist _ _ _).trans ih

/-- A braid word and nested arcs with a half twist on its right. -/
theorem twist_arcs_twists {q k : ℕ} (hn : n ≤ 2 * S.size B) (hk : n ≤ k)
    (hq : k + 2 ≤ 2 * (S.size B + q)) : S.twist k b (S.arcs (nest q n) (S.twists w B)) =
      S.twists w (S.twist k b (S.arcs (nest q n) B)) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx := x.1.2
    change S.twist _ _ (S.arcs _ (S.twist _ _ (S.twists w B))) = S.twist _ _ (S.twists w _)
    rw [← ih, S.arcs_twist_left (isBlock_nest q n) (by omega) (by simpa using hn),
      ← S.twist_comm (by omega) (by simpa using hq)]

/-- **Folding.**  Every half twist of a braid word gets points of its own. -/
theorem pairing_twists (hs : S.size A = S.size B) (hn : n ≤ 2 * S.size A) :
    S.pairing A (S.twists w B) = S.pairing (S.arcs (upper [] w) A) (S.steps (crossed [] w) B) := by
  induction w generalizing A B with
  | nil => rfl
  | cons x w ih =>
    have hx := x.1.2
    have h1 : upper [] (x :: w) = upper [] w ++ nest (n - x.1) x.1 := by
      rw [← upper_append, List.nil_append]
      exact congrArg (upper · w) (List.append_nil _)
    have h2 : crossed [] (x :: w) =
        crossed [] w ++ .inr (2 * n - x.1, x.2) :: (nest (n - x.1) n).map .inl := by
      rw [← crossed_append, List.nil_append]
      exact congrArg (fun v => crossed (_ :: v) w) (List.append_nil _)
    change S.pairing A (S.twist _ _ (S.twists w B)) = _
    rw [S.pairing_twist_eq _ (by simpa using hs) (by omega) hn,
      S.twist_arcs_twists (hs ▸ hn) (by omega) (by omega), ih (by simp [hs]) (by simp; omega), h1,
      h2, steps_append, ← steps_inl S (nest (n - x.1) n)]
    exact congrArg (S.pairing · _) List.foldr_append.symm

end ArcCalculus

end SeidelSmith
