/-
Pairs of strings grown from two twos.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairs of strings grown from two twos

The pairs of strings grown from `([2], [2])` by putting a `2` before one string while adding one
to the first entry of the other are the pairs of strings whose continued fractions `x` and `y`
satisfy `1 / x + 1 / y = 1`.  They can equally be grown at their far ends.

## Main results

* `Knot.SliceRibbon.Lisca.GrowPair.excess`: the total excess over three is `-2`.
* `Knot.SliceRibbon.Lisca.GrowPair.far_induction`: growth at the far ends.
* `Knot.SliceRibbon.Lisca.GrowPair.reverse`: the reversed strings form a pair.
* `Knot.SliceRibbon.Lisca.GrowPair.eq_replicate`: the partner of a single entry.
-/

namespace Knot.SliceRibbon.Lisca

/-- Pairs of strings grown from `([2], [2])` at their near ends. -/
inductive GrowPair : List ℤ → List ℤ → Prop
  | base : GrowPair [2] [2]
  | left {X Y : List ℤ} {b : ℤ} : GrowPair X (b :: Y) → GrowPair (2 :: X) ((b + 1) :: Y)
  | right {X Y : List ℤ} {a : ℤ} : GrowPair (a :: X) Y → GrowPair ((a + 1) :: X) (2 :: Y)

/-- The sum of the excesses of a string over three. -/
def excess (a : List ℤ) : ℤ :=
  (a.map (· - 3)).sum

/-- The excess of a string with a further first entry. -/
@[simp] theorem excess_cons (x : ℤ) (l : List ℤ) : excess (x :: l) = x - 3 + excess l := by
  simp [excess]

/-- The excess of the empty string. -/
@[simp] theorem excess_nil : excess [] = 0 := rfl

/-- The excess of a concatenation. -/
@[simp] theorem excess_append (l m : List ℤ) : excess (l ++ m) = excess l + excess m := by
  simp [excess]

/-- The excess of a reversed string. -/
@[simp] theorem excess_reverse (l : List ℤ) : excess l.reverse = excess l := by
  simp [excess, List.sum_reverse]

/-- Adds one to the last entry of a string. -/
def bumpLast : List ℤ → List ℤ
  | [] => []
  | [a] => [a + 1]
  | a :: b :: l => a :: bumpLast (b :: l)

namespace GrowPair

variable {X Y : List ℤ}

/-- The two strings can be exchanged. -/
theorem symm (h : GrowPair X Y) : GrowPair Y X := by
  induction h with
  | base => exact .base
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih

/-- The total excess over three is `-2`. -/
theorem excess_add (h : GrowPair X Y) : excess X + excess Y = -2 := by
  induction h <;> simp_all <;> linarith

/-- All entries are at least two. -/
theorem two_le (h : GrowPair X Y) : (∀ a ∈ X, 2 ≤ a) ∧ ∀ a ∈ Y, 2 ≤ a := by
  induction h with
  | base => simp
  | left _ ih =>
    refine ⟨by simpa using ih.1, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · linarith [ih.2 _ List.mem_cons_self]
    · exact ih.2 _ (List.mem_cons_of_mem _ ha)
  | right _ ih =>
    refine ⟨fun a ha => ?_, by simpa using ih.2⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · linarith [ih.1 _ List.mem_cons_self]
    · exact ih.1 _ (List.mem_cons_of_mem _ ha)

/-- Neither string is empty. -/
theorem ne_nil (h : GrowPair X Y) : X ≠ [] ∧ Y ≠ [] := by
  induction h <;> simp_all

/-- The partner of a single entry `a` consists of `a - 1` twos. -/
theorem eq_replicate {a : ℤ} (h : GrowPair [a] Y) : Y = List.replicate (a - 1).toNat 2 := by
  generalize hX : [a] = X at h
  induction h generalizing a with
  | base => obtain rfl : a = 2 := (List.cons.inj hX).1; rfl
  | left hp _ =>
    exact absurd (List.cons.inj hX).2.symm hp.ne_nil.1
  | @right X Y b hp ih =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hX
    rw [ih rfl, show (b + 1 - 1).toNat = (b - 1).toNat + 1 by
      have := hp.two_le.1 b List.mem_cons_self; omega, List.replicate_succ]

/-- The partner of a string of two entries ending in `2`: twos followed by a `3`. -/
theorem eq_replicate_three {a : ℤ} (h : GrowPair [a, 2] Y) :
    Y = List.replicate (a - 2).toNat 2 ++ [3] := by
  generalize hX : [a, 2] = X at h
  induction h generalizing a with
  | base => simp at hX
  | @left X Y b hp ih =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hX
    have := hp.eq_replicate
    simp at this
    simp [this.1, this.2]
  | @right X Y b hp ih =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hX
    rw [ih rfl, show (b + 1 - 2).toNat = (b - 2).toNat + 1 by
      have := hp.two_le.1 b List.mem_cons_self; omega, List.replicate_succ, List.cons_append]

/-- Growth at the far ends. -/
theorem far (h : GrowPair X Y) :
    GrowPair (X ++ [2]) (bumpLast Y) ∧ GrowPair (bumpLast X) (Y ++ [2]) := by
  induction h with
  | base => exact ⟨.left .base, .right .base⟩
  | @left X Y b hp ih =>
    refine ⟨?_, ?_⟩
    · cases Y with
      | nil => simpa [bumpLast] using GrowPair.left ih.1
      | cons c Y => simpa [bumpLast] using GrowPair.left ih.1
    · cases X with
      | nil => exact absurd rfl hp.ne_nil.1
      | cons c X => simpa [bumpLast] using GrowPair.left ih.2
  | @right X Y a hp ih =>
    refine ⟨?_, ?_⟩
    · cases Y with
      | nil => exact absurd rfl hp.ne_nil.2
      | cons c Y => simpa [bumpLast] using GrowPair.right ih.1
    · cases X with
      | nil => simpa [bumpLast] using GrowPair.right ih.2
      | cons c X => simpa [bumpLast] using GrowPair.right ih.2

/-- A property of the base pair that passes to growth at the far ends holds of every pair. -/
theorem far_induction {motive : List ℤ → List ℤ → Prop} (base : motive [2] [2])
    (left : ∀ {X Y}, GrowPair X Y → motive X Y → motive (X ++ [2]) (bumpLast Y))
    (right : ∀ {X Y}, GrowPair X Y → motive X Y → motive (bumpLast X) (Y ++ [2]))
    (h : GrowPair X Y) : motive X Y := by
  suffices hs : ∀ n, ∀ {X Y}, GrowPair X Y → X.length + Y.length ≤ n → motive X Y from
    hs _ h le_rfl
  intro n
  induction n with
  | zero =>
    intro X Y h hn
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) h.ne_nil.1
  | succ n ih =>
    have key : ∀ {X Y}, GrowPair X Y → (X = [2] ∧ Y = [2]) ∨
        (∃ X' Y', GrowPair X' Y' ∧ X = X' ++ [2] ∧ Y = bumpLast Y') ∨
        ∃ X' Y', GrowPair X' Y' ∧ X = bumpLast X' ∧ Y = Y' ++ [2] := by
      intro X Y h
      induction h with
      | base => exact .inl ⟨rfl, rfl⟩
      | @left X Y b hp ih' =>
        rcases ih' with ⟨rfl, e⟩ | ⟨X', Y', h', rfl, e⟩ | ⟨X', Y', h', rfl, e⟩
        · obtain ⟨rfl, rfl⟩ := List.cons.inj e
          exact .inr (.inl ⟨[2], [2], .base, rfl, rfl⟩)
        · refine .inr (.inl ?_)
          match Y', h', e with
          | [], h', _ => exact absurd rfl h'.ne_nil.2
          | [c], h', e =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj e
            exact ⟨2 :: X', [c + 1], .left h', rfl, rfl⟩
          | c :: d :: l, h', e =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj e
            exact ⟨2 :: X', (b + 1) :: d :: l, .left h', rfl, rfl⟩
        · match X', Y', h', e with
          | [], _, h', _ => exact absurd rfl h'.ne_nil.1
          | _ :: _, [], h', _ => exact absurd rfl h'.ne_nil.2
          | x :: xs, c :: cs, h', e =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj e
            exact .inr (.inr ⟨2 :: x :: xs, (b + 1) :: cs, .left h', rfl, rfl⟩)
      | @right X Y a hp ih' =>
        rcases ih' with ⟨e, rfl⟩ | ⟨X', Y', h', e, rfl⟩ | ⟨X', Y', h', e, rfl⟩
        · obtain ⟨rfl, rfl⟩ := List.cons.inj e
          exact .inr (.inr ⟨[2], [2], .base, rfl, rfl⟩)
        · match X', Y', h', e with
          | [], _, h', _ => exact absurd rfl h'.ne_nil.1
          | _ :: _, [], h', _ => exact absurd rfl h'.ne_nil.2
          | c :: cs, y :: ys, h', e =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj e
            exact .inr (.inl ⟨(a + 1) :: cs, 2 :: y :: ys, .right h', rfl, rfl⟩)
        · refine .inr (.inr ?_)
          match X', h', e with
          | [], h', _ => exact absurd rfl h'.ne_nil.1
          | [c], h', e =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj e
            exact ⟨[c + 1], 2 :: Y', .right h', rfl, rfl⟩
          | c :: d :: l, h', e =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj e
            exact ⟨(a + 1) :: d :: l, 2 :: Y', .right h', rfl, rfl⟩
    have hlen : ∀ l : List ℤ, (bumpLast l).length = l.length := by
      intro l
      induction l using bumpLast.induct <;> simp_all [bumpLast]
    intro X Y h hn
    rcases key h with ⟨rfl, rfl⟩ | ⟨X', Y', h', rfl, rfl⟩ | ⟨X', Y', h', rfl, rfl⟩
    · exact base
    · exact left h' (ih h' (by simp [hlen] at hn; omega))
    · exact right h' (ih h' (by simp [hlen] at hn; omega))

/-- The reversed strings form a pair too. -/
theorem reverse (h : GrowPair X Y) : GrowPair X.reverse Y.reverse := by
  have hrev : ∀ l : List ℤ, (bumpLast l).reverse =
      match l.reverse with | [] => [] | a :: m => (a + 1) :: m := by
    intro l
    induction l using bumpLast.induct with
    | case1 => rfl
    | case2 a => rfl
    | case3 a b l ih =>
      rw [bumpLast, List.reverse_cons, ih, List.reverse_cons (a := a)]
      cases hm : (b :: l).reverse with
      | nil => simp at hm
      | cons c m => rfl
  refine far_induction (motive := fun X Y => GrowPair X.reverse Y.reverse) .base
    (fun {X Y} _ ih => ?_) (fun {X Y} _ ih => ?_) h
  · rw [List.reverse_append, hrev]
    cases hY : Y.reverse with
    | nil => exact absurd hY (by simpa using ih.ne_nil.2)
    | cons c m => exact .left (hY ▸ ih)
  · rw [List.reverse_append, hrev]
    cases hX : X.reverse with
    | nil => exact absurd hX (by simpa using ih.ne_nil.1)
    | cons c m => exact .right (hX ▸ ih)

/-- The first entries are not both `2` unless both strings are `[2]`. -/
theorem eq_base (h : GrowPair (2 :: X) (2 :: Y)) : X = [] ∧ Y = [] := by
  generalize hA : (2 : ℤ) :: X = A, hB : (2 : ℤ) :: Y = B at h
  cases h with
  | base => exact ⟨(List.cons.inj hA).2, (List.cons.inj hB).2⟩
  | left hp => linarith [hp.two_le.2 _ List.mem_cons_self, (List.cons.inj hB).1]
  | right hp => linarith [hp.two_le.1 _ List.mem_cons_self, (List.cons.inj hA).1]

end GrowPair

end Knot.SliceRibbon.Lisca
