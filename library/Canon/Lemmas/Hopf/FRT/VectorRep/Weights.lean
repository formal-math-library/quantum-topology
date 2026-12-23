/-
Matrices that shift the weights of the vector representations of types B, C and D.
-/
import Canon.Lemmas.Hopf.FRT.VectorRepBCD
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weights of the vector representations of types B, C and D

The basis vector `x` of `K ^ N` has the weight `ε_x` for `x < n`, the negative of the weight of
the opposite vector for the last `n` indices, and `0` in between.  A matrix shifts weights by `c`
if all its nonzero entries join vectors whose weights differ by `c`.  Differences of two weights
have absolute values of coordinates summing to at most `2`, so a matrix that shifts by more is
zero.

* `QuantumGroup.VectorRep.weight`, `QuantumGroup.VectorRep.IsShift`.
* `QuantumGroup.VectorRep.IsShift.eq_zero`: the vanishing.
* `QuantumGroup.VectorRep.torus_mul`: the commutation with diagonal matrices.
* `QuantumGroup.VectorRep.rootPair`: two opposite matrix units, and their commutator.
-/

open Matrix

namespace QuantumGroup

namespace VectorRep

variable {K : Type*} [Field K] {n N : ℕ}

/-- The coordinates of the weight of the basis vector `x` of the vector representation. -/
def weight (n : ℕ) (x : Fin N) (a : Fin n) : ℤ :=
  (if x.val = a.val then 1 else 0) - if x.val + a.val + 1 = N then 1 else 0

/-- Opposite basis vectors have opposite weights. -/
theorem weight_rev (x : Fin N) (a : Fin n) : weight n x.rev a = -weight n x a := by
  simp only [weight, Fin.val_rev]
  split_ifs <;> omega

/-- A weight has at most one nonzero coordinate, of absolute value `1`. -/
theorem abs_weight_add_le (hn : 2 * n ≤ N) (x : Fin N) {a b e : Fin n} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) : |weight n x a| + |weight n x b| + |weight n x e| ≤ 1 := by
  rw [Ne, Fin.ext_iff] at hab hae hbe
  have := a.isLt
  have := b.isLt
  have := e.isLt
  simp only [weight]
  split_ifs <;> norm_num <;> omega

/-- All nonzero entries of `A` join basis vectors whose weights differ by `c`. -/
def IsShift (n : ℕ) (A : Matrix (Fin N) (Fin N) K) (c : Fin n → ℤ) : Prop :=
  ∀ x y, A x y ≠ 0 → ∀ a, weight n x a - weight n y a = c a

/-- The shifts of a product add. -/
theorem IsShift.mul {A B : Matrix (Fin N) (Fin N) K} {c c' : Fin n → ℤ} (hA : IsShift n A c)
    (hB : IsShift n B c') : IsShift n (A * B) (c + c') := by
  intro x y hxy a
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (mul_apply (M := A) (N := B) ▸ hxy)
  rw [Pi.add_apply, ← hA x z (left_ne_zero_of_mul hz) a, ← hB z y (right_ne_zero_of_mul hz) a]
  ring

/-- The identity matrix shifts by `0`. -/
theorem isShift_one : IsShift n (1 : Matrix (Fin N) (Fin N) K) 0 := by
  intro x y hxy a
  obtain rfl : x = y := by_contra fun h => hxy (one_apply_ne h)
  simp

/-- The shift of a power. -/
theorem IsShift.pow {A : Matrix (Fin N) (Fin N) K} {c : Fin n → ℤ} (hA : IsShift n A c) :
    ∀ l : ℕ, IsShift n (A ^ l) (l • c)
  | 0 => by rw [pow_zero, zero_smul]; exact isShift_one
  | l + 1 => by rw [pow_succ, add_smul, one_smul]; exact (hA.pow l).mul hA

/-- A scalar multiple keeps the shift. -/
theorem IsShift.smul {A : Matrix (Fin N) (Fin N) K} {c : Fin n → ℤ} (hA : IsShift n A c) (t : K) :
    IsShift n (t • A) c :=
  fun x y hxy => hA x y fun h => hxy (by rw [Matrix.smul_apply, h, smul_zero])

/-- A matrix that shifts by more than the difference of two weights is zero. -/
theorem IsShift.eq_zero (hn : 2 * n ≤ N) {A : Matrix (Fin N) (Fin N) K} {c : Fin n → ℤ}
    (hA : IsShift n A c) {a b e : Fin n} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hc : 3 ≤ |c a| + |c b| + |c e|) : A = 0 := by
  ext x y
  by_contra hxy
  rw [← hA x y hxy a, ← hA x y hxy b, ← hA x y hxy e] at hc
  linarith [abs_weight_add_le hn x hab hae hbe, abs_weight_add_le hn y hab hae hbe,
    abs_sub (weight n x a) (weight n y a), abs_sub (weight n x b) (weight n y b),
    abs_sub (weight n x e) (weight n y e)]

/-- The version of `IsShift.eq_zero` for two coordinates, also in rank two. -/
theorem IsShift.eq_zero_of_pair (hn : 2 * n ≤ N) {A : Matrix (Fin N) (Fin N) K} {c : Fin n → ℤ}
    (hA : IsShift n A c) {a b : Fin n} (hab : a ≠ b) (hc : 3 ≤ |c a| + |c b|) : A = 0 := by
  ext x y
  by_contra hxy
  rw [← hA x y hxy a, ← hA x y hxy b] at hc
  rw [Ne, Fin.ext_iff] at hab
  have := a.isLt
  have := b.isLt
  have hbd : ∀ z : Fin N, |weight n z a| + |weight n z b| ≤ 1 := fun z => by
    simp only [weight]
    split_ifs <;> norm_num <;> omega
  linarith [hbd x, hbd y, abs_sub (weight n x a) (weight n y a),
    abs_sub (weight n x b) (weight n y b)]

/-- The linear form `γ` on the weight of `x`. -/
def dot (γ : Fin n → ℤ) (x : Fin N) : ℤ :=
  ∑ a, γ a * weight n x a

/-- The diagonal matrix with entries `p ^ (γ, weight x)`. -/
def torus (p : Kˣ) (γ : Fin n → ℤ) : Matrix (Fin N) (Fin N) K :=
  diagonal fun x => ((p ^ dot γ x : Kˣ) : K)

/-- The torus at `0`. -/
theorem torus_zero (p : Kˣ) : torus (n := n) (N := N) p 0 = 1 := by
  simp [torus, dot]

/-- The torus is multiplicative. -/
theorem torus_mul_torus (p : Kˣ) (γ δ : Fin n → ℤ) :
    torus (N := N) p γ * torus p δ = torus p (γ + δ) := by
  simp only [torus, diagonal_mul_diagonal, ← Units.val_mul, ← zpow_add]
  congr 1
  funext x
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- A matrix that shifts by `c` passes the torus up to `p ^ (γ, c)`. -/
theorem torus_mul {A : Matrix (Fin N) (Fin N) K} {c : Fin n → ℤ} (hA : IsShift n A c) (p : Kˣ)
    (γ : Fin n → ℤ) :
    torus p γ * A = ((p ^ ∑ a, γ a * c a : Kˣ) : K) • (A * torus p γ) := by
  ext x y
  rcases eq_or_ne (A x y) 0 with h | h
  · simp [torus, diagonal_mul, mul_diagonal, h]
  · simp only [torus, diagonal_mul, Matrix.smul_apply, mul_diagonal, smul_eq_mul]
    have e : dot γ x = (∑ a, γ a * c a) + dot γ y := by
      simp only [dot, ← Finset.sum_add_distrib, ← hA x y h]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e, zpow_add, Units.val_mul]
    ring

/-- The matrix units at `(a, b)` and at `(b', a')`, `a'` the index opposite to `a`, the second
one weighted by `w`. -/
def rootPair (a b : Fin N) (w : K) : Matrix (Fin N) (Fin N) K :=
  Matrix.of (BMW.twoEntry a b b.rev a.rev w)

/-- A root pair shifts by the difference of the weights of its indices. -/
theorem isShift_rootPair {a b : Fin N} {w : K} {c : Fin n → ℤ}
    (hc : ∀ e, weight n a e - weight n b e = c e) : IsShift n (rootPair a b w) c := by
  intro x y hxy e
  simp only [rootPair, of_apply, BMW.twoEntry] at hxy
  rw [← hc e]
  by_cases h : x = a ∧ y = b
  · rw [h.1, h.2]
  · obtain ⟨rfl, rfl⟩ : x = b.rev ∧ y = a.rev := by
      by_contra h'
      refine hxy ?_
      split_ifs <;> simp_all
    rw [weight_rev, weight_rev]
    ring

/-- The product of a root pair with the opposite one. -/
theorem rootPair_mul_rootPair {a b : Fin N} (hb' : b ≠ a.rev) {w w' : K} (hw : w * w' = 1) :
    rootPair a b w * rootPair b a w' =
      diagonal fun x => (if x = a then 1 else 0) + if x = b.rev then 1 else 0 := by
  ext x y
  rw [mul_apply]
  simp only [rootPair, of_apply]
  rw [BMW.sum_twoEntry_mul]
  simp only [BMW.twoEntry, if_neg hb', if_neg hb'.symm, if_true, add_zero, zero_add,
    diagonal_apply]
  rcases eq_or_ne x y with rfl | hxy
  · rw [if_pos rfl]
    congr 1 <;> split_ifs <;> simp [hw]
  · rw [if_neg hxy]
    split_ifs with h1 h2 h3 h4 <;> simp_all

/-- The commutator of a root pair with the opposite one, for four different indices. -/
theorem rootPair_mul_sub {a b : Fin N} (hab' : a ≠ b.rev) {w w' : K} (hw : w * w' = 1) :
    rootPair a b w * rootPair b a w' - rootPair b a w' * rootPair a b w =
      diagonal fun x => (((if x = a then 1 else 0) - (if x = b then 1 else 0) +
        (if x = b.rev then 1 else 0) - if x = a.rev then 1 else 0 : ℤ) : K) := by
  have hb' : b ≠ a.rev := fun h => hab' (by rw [h, Fin.rev_rev])
  rw [rootPair_mul_rootPair hb' hw, rootPair_mul_rootPair hab' (by rwa [mul_comm]), diagonal_sub]
  refine congrArg diagonal (funext fun x => ?_)
  push_cast
  ring

end VectorRep

end QuantumGroup
