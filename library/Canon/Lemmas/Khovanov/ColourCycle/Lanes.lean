/-
Vectors of small integers packed into the lanes of one number.
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lanes

A list of `n` truth values is packed into a number, one value in the lowest bit of each lane of
`48` bits, so that bitwise operations act on all of them at once.  Weighted sums of such numbers
are packed lists of integers, and such a packed list of small integers vanishes only if every
entry does.

* `KhovanovB.ColourCycle.lanes`: packed truth values.
* `KhovanovB.ColourCycle.eq_zero_of_packed_eq_zero`: packed small integers are determined.
-/

namespace KhovanovB

namespace ColourCycle

/-- The weight of a lane. -/
def laneBase : ℕ := 281474976710656

/-- The weight of a lane is a power of two. -/
theorem laneBase_eq : laneBase = 2 ^ 48 := by norm_num [laneBase]

/-- Packed truth values. -/
def lanes : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, b => (b 0).toNat + laneBase * lanes n fun j => b (j + 1)

/-- Packed integers. -/
def packed : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => f 0 + (laneBase : ℤ) * packed n fun j => f (j + 1)

/-- A single truth value added below packed ones. -/
theorem lanes_succ (n : ℕ) (b : ℕ → Bool) :
    lanes (n + 1) b = 2 ^ 48 * lanes n (fun j => b (j + 1)) + (b 0).toNat := by
  rw [lanes, laneBase_eq, add_comm]

/-- A bitwise operation acts lane by lane. -/
theorem lanes_bitwise (op : Bool → Bool → Bool) (g : ℕ → ℕ → ℕ)
    (hg : ∀ x y i, (g x y).testBit i = op (x.testBit i) (y.testBit i))
    (h0 : op false false = false) : ∀ (n : ℕ) (a b : ℕ → Bool),
    g (lanes n a) (lanes n b) = lanes n fun j => op (a j) (b j) := by
  intro n
  induction n with
  | zero =>
    intro a b
    refine Nat.eq_of_testBit_eq fun i => ?_
    simp [lanes, hg, h0]
  | succ n ih =>
    intro a b
    refine Nat.eq_of_testBit_eq fun i => ?_
    have hb : ∀ c : Bool, c.toNat < 2 ^ 48 := fun c => by cases c <;> norm_num
    rw [hg, lanes_succ, lanes_succ, lanes_succ, Nat.testBit_two_pow_mul_add _ (hb _),
      Nat.testBit_two_pow_mul_add _ (hb _), Nat.testBit_two_pow_mul_add _ (hb _)]
    split_ifs
    · have key : ∀ x y : Bool, op (x.toNat.testBit i) (y.toNat.testBit i) =
          (op x y).toNat.testBit i := by
        intro x y
        have e : ∀ c : Bool, c.toNat.testBit i = (decide (i = 0) && c) := by
          intro c
          cases c <;> cases i <;> simp [Nat.testBit_succ]
        rw [e, e, e]
        cases i <;> simp [h0]
      exact key _ _
    · rw [← ih, hg]

/-- Conjunction lane by lane. -/
theorem land_lanes (n : ℕ) (a b : ℕ → Bool) :
    Nat.land (lanes n a) (lanes n b) = lanes n fun j => a j && b j :=
  lanes_bitwise (fun x y => x && y) Nat.land (fun x y i => Nat.testBit_and x y i) rfl n a b

/-- Exclusive disjunction lane by lane. -/
theorem xor_lanes (n : ℕ) (a b : ℕ → Bool) :
    Nat.xor (lanes n a) (lanes n b) = lanes n fun j => xor (a j) (b j) :=
  lanes_bitwise xor Nat.xor (fun x y i => Nat.testBit_xor x y i) rfl n a b

/-- No truth is zero. -/
theorem lanes_false : ∀ n, lanes n (fun _ => false) = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [lanes, ih]; simp

/-- A number with no truth in its lanes below another. -/
theorem lanes_append : ∀ (n m : ℕ) (a b : ℕ → Bool),
    lanes (n + m) (fun j => if j < n then a j else b (j - n)) =
      lanes n a + laneBase ^ n * lanes m b := by
  intro n
  induction n with
  | zero => intro m a b; simp [lanes]
  | succ n ih =>
    intro m a b
    rw [Nat.succ_add, lanes, lanes, pow_succ]
    have h := ih m (fun j => a (j + 1)) b
    have e : (fun j => if j + 1 < n + 1 then a (j + 1) else b (j + 1 - (n + 1))) =
        fun j => if j < n then a (j + 1) else b (j - n) := by
      funext j
      by_cases hj : j < n
      · simp [hj]
      · simp [hj]
    rw [e, h]
    simp
    ring

/-- Packed integers extend packed truth values. -/
theorem packed_toNat : ∀ (n : ℕ) (b : ℕ → Bool),
    packed n (fun j => ((b j).toNat : ℤ)) = (lanes n b : ℤ) := by
  intro n
  induction n with
  | zero => intro b; rfl
  | succ n ih =>
    intro b
    rw [packed, lanes, ih]
    push_cast
    ring

/-- Packing is linear. -/
theorem packed_add : ∀ (n : ℕ) (f g : ℕ → ℤ),
    packed n (fun j => f j + g j) = packed n f + packed n g := by
  intro n
  induction n with
  | zero => intro f g; rfl
  | succ n ih => intro f g; rw [packed, packed, packed, ih]; ring

/-- Packing commutes with multiples. -/
theorem packed_mul : ∀ (n : ℕ) (c : ℤ) (f : ℕ → ℤ),
    packed n (fun j => c * f j) = c * packed n f := by
  intro n
  induction n with
  | zero => intro c f; simp [packed]
  | succ n ih => intro c f; rw [packed, packed, ih]; ring

/-- Packed zeros. -/
theorem packed_zero : ∀ n, packed n (fun _ => 0) = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [packed, ih]; simp

/-- **Packed small integers are determined.** -/
theorem eq_zero_of_packed_eq_zero : ∀ (n : ℕ) (f : ℕ → ℤ),
    (∀ j < n, (f j).natAbs < laneBase) → packed n f = 0 → ∀ j < n, f j = 0 := by
  intro n
  induction n with
  | zero => intro f _ _ j hj; omega
  | succ n ih =>
    intro f hb h
    rw [packed] at h
    have h0 := hb 0 (Nat.succ_pos n)
    have hf : f 0 = 0 := by
      by_contra hne
      have hdvd : (laneBase : ℤ) ∣ f 0 := ⟨-packed n fun j => f (j + 1), by linarith⟩
      have := Int.natAbs_le_of_dvd_ne_zero hdvd hne
      rw [Int.natAbs_natCast] at this
      omega
    rw [hf, zero_add] at h
    have hne : (laneBase : ℤ) ≠ 0 := by norm_num [laneBase]
    have hrest := ih (fun j => f (j + 1)) (fun j hj => hb (j + 1) (by omega))
      ((mul_eq_zero.1 h).resolve_left hne)
    intro j hj
    cases j with
    | zero => exact hf
    | succ j => exact hrest j (by omega)

end ColourCycle

end KhovanovB
