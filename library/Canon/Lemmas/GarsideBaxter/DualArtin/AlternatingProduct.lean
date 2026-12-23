import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# Alternating products in a group

For two elements `x`, `y` of a group whose alternating products of length `m` agree, a signed
alternating product with `k` factors of exponent `1` followed by `m - k` of exponent `-1` equals
the one with the two elements exchanged and the signs in the reverse order.

* `GarsideBaxter.altProd x y i n`: the product of `n` alternating factors from position `i`.
* `GarsideBaxter.altProd_mul_inv_eq`: the signed braid relation.
-/

namespace GarsideBaxter

variable {G : Type*}

/-- The letter in position `i` of the alternating sequence `x, y, x, y, …`. -/
def altLetter (x y : G) (i : ℕ) : G :=
  if Even i then x else y

/-- The first letter of the alternating sequence. -/
@[simp] theorem altLetter_zero (x y : G) : altLetter x y 0 = x := by simp [altLetter]

/-- The second letter of the alternating sequence. -/
@[simp] theorem altLetter_one (x y : G) : altLetter x y 1 = y := by simp [altLetter]

/-- Shifting the alternating sequence exchanges its two letters. -/
theorem altLetter_succ (x y : G) (i : ℕ) : altLetter x y (i + 1) = altLetter y x i := by
  by_cases h : Even i <;> simp [altLetter, h, Nat.even_add_one]

/-- The alternating sequence has period two. -/
theorem altLetter_congr (x y : G) {i j : ℕ} (h : i % 2 = j % 2) :
    altLetter x y i = altLetter x y j := by
  simp [altLetter, Nat.even_iff, h]

/-- A map commutes with the letters of an alternating sequence. -/
theorem map_altLetter {H : Type*} (f : G → H) (x y : G) (i : ℕ) :
    f (altLetter x y i) = altLetter (f x) (f y) i := by
  by_cases h : Even i <;> simp [altLetter, h]

variable [Monoid G]

/-- The product of `n` consecutive letters of the alternating sequence, from position `i`. -/
def altProd (x y : G) : ℕ → ℕ → G
  | _, 0 => 1
  | i, n + 1 => altLetter x y i * altProd x y (i + 1) n

/-- The empty alternating product. -/
@[simp] theorem altProd_zero (x y : G) (i : ℕ) : altProd x y i 0 = 1 := rfl

/-- Splitting an alternating product. -/
theorem altProd_add (x y : G) (i a b : ℕ) :
    altProd x y i (a + b) = altProd x y i a * altProd x y (i + a) b := by
  induction a generalizing i with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, altProd, altProd, ih, mul_assoc, Nat.add_right_comm i 1 a]
    rfl

/-- An alternating product depends on the parity of its first position only. -/
theorem altProd_congr (x y : G) {i j : ℕ} (h : i % 2 = j % 2) (n : ℕ) :
    altProd x y i n = altProd x y j n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => rw [altProd, altProd, altLetter_congr x y h, ih (j := j + 1) (by omega)]

/-- Exchanging the letters shifts the position by one. -/
theorem altProd_swap (x y : G) (i n : ℕ) : altProd x y (i + 1) n = altProd y x i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [altProd, altProd, altLetter_succ, ih]

/-- The last factor of an alternating product can be split off. -/
theorem altProd_succ_right (x y : G) (i n : ℕ) :
    altProd x y i (n + 1) = altProd x y i n * altLetter x y (i + n) := by
  rw [altProd_add]; simp [altProd]

/-- The alternating products of length `m` from any two positions agree, if those from the first
two do. -/
theorem altProd_eq {x y : G} {m : ℕ} (h : altProd x y 0 m = altProd y x 0 m) (i j : ℕ) :
    altProd x y i m = altProd x y j m := by
  have key : ∀ i, altProd x y i m = altProd x y 0 m := fun i => by
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · exact altProd_congr x y hi m
    · rw [altProd_congr x y (j := 1) (by omega) m, altProd_swap, h]
  rw [key i, key j]

variable {G : Type*} [Group G] {x y : G} {m : ℕ}

/-- The product of inverses of an alternating product, taken from position `i`. -/
theorem altProd_inv (x y : G) (i n : ℕ) :
    altProd x⁻¹ y⁻¹ i n = (altProd x y (i + n + 1) n)⁻¹ := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [altProd, ih, altProd_succ_right x y (i + (n + 1) + 1) n, mul_inv_rev,
      ← map_altLetter (fun g : G => g⁻¹), altProd_congr x y (i := i + 1 + n + 1)
        (j := i + (n + 1) + 1) (by omega) n, altLetter_congr x y (i := i + (n + 1) + 1 + n)
        (j := i) (by omega)]

/-- **The signed braid relation**: if the two alternating products of length `k + n` agree, then
`k` positive letters followed by `n` negative ones give, after exchanging the two letters, `n`
negative letters followed by `k` positive ones. -/
theorem altProd_mul_inv_eq {k n : ℕ} (h : altProd x y 0 (k + n) = altProd y x 0 (k + n)) :
    altProd x y 0 k * altProd x⁻¹ y⁻¹ k n =
      altProd y⁻¹ x⁻¹ 0 n * altProd y x n k := by
  rw [altProd_inv, altProd_inv]
  have h1 : altProd y x (0 + n + 1) n * altProd x y 0 k = altProd x y n (k + n) := by
    rw [altProd_congr x y (i := n) (j := n + 2) (by omega), show k + n = n + k by omega,
      altProd_add, Nat.zero_add, ← altProd_swap x y (n + 1) n,
      altProd_congr x y (i := 0) (j := n + 2 + n) (by omega)]
  have h2 : altProd y x n k * altProd x y (k + n + 1) n = altProd x y (n + 1) (k + n) := by
    rw [altProd_add, ← altProd_swap x y n k,
      altProd_congr x y (i := n + 1 + k) (j := k + n + 1) (by omega)]
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq, h1, h2]
  exact altProd_eq h _ _

end GarsideBaxter
