/-
The number of letters of a kind in the elements of a conjugacy class of a free group.
-/
import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.Linarith

/-!
# Counting letters in a conjugacy class of a free group

The number of letters of a given kind in the reduced word of an element of a free group is
subadditive.  In a conjugacy class it is least at the cyclically reduced words: compare the powers
of two conjugate elements.

## Main definitions and results

* `Published3.letterCount P x`: the number of letters of `x` with a generator in `P`.
* `Published3.countP_le_letterCount`: cyclically reduced words have the least number.
-/

namespace Published3

open FreeGroup

variable {α : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P]

/-- The number of letters in the reduced word of `x` whose generator satisfies `P`. -/
def letterCount (x : FreeGroup α) : ℕ := x.toWord.countP fun l => P l.1

variable {P}

@[simp] theorem letterCount_one : letterCount P 1 = 0 := by simp [letterCount]

theorem letterCount_of (a : α) : letterCount P (of a) = if P a then 1 else 0 := by
  simp [letterCount, List.countP_cons]

theorem letterCount_mul_le (x y : FreeGroup α) :
    letterCount P (x * y) ≤ letterCount P x + letterCount P y :=
  (toWord_mul_sublist x y).countP_le.trans_eq List.countP_append

@[simp] theorem letterCount_inv (x : FreeGroup α) : letterCount P x⁻¹ = letterCount P x := by
  simp [letterCount, toWord_inv, invRev, List.countP_map, Function.comp_def]

theorem letterCount_pow_le (x : FreeGroup α) (n : ℕ) :
    letterCount P (x ^ n) ≤ n * letterCount P x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact (letterCount_mul_le _ _).trans (by linarith)

/-- **Cyclically reduced words have the fewest letters in their conjugacy class.**  An element that
is conjugate to a cyclically reduced word has at least as many letters of each kind. -/
theorem countP_le_letterCount {L : List (α × Bool)} (h : IsCyclicallyReduced L)
    (g : FreeGroup α) : L.countP (fun l => P l.1) ≤ letterCount P (g * mk L * g⁻¹) := by
  set m := L.countP fun l => P l.1
  set k := letterCount P (g * mk L * g⁻¹)
  have hpow (n : ℕ) : n * m ≤ n * k + 2 * letterCount P g := by
    have h1 : letterCount P (mk L ^ n) = n * m := by
      have h2 : mk L ^ n = mk (List.replicate n L).flatten := by
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', ih, List.replicate_succ, List.flatten_cons, mul_mk]
      rw [letterCount, h2, toWord_mk, (h.flatten_replicate n).isReduced.reduce_eq,
        List.countP_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    have h3 : mk L ^ n = g⁻¹ * (g * mk L * g⁻¹) ^ n * g := by
      rw [conj_pow]
      group
    rw [← h1, h3]
    have h4 := letterCount_mul_le (P := P) (g⁻¹ * (g * mk L * g⁻¹) ^ n) g
    have h5 := letterCount_mul_le (P := P) g⁻¹ ((g * mk L * g⁻¹) ^ n)
    have h6 : letterCount P ((g * mk L * g⁻¹) ^ n) ≤ n * k := letterCount_pow_le _ n
    rw [letterCount_inv] at h5
    omega
  by_contra! hlt
  have h7 := hpow (2 * letterCount P g + 1)
  have h8 : (2 * letterCount P g + 1) * (k + 1) ≤ (2 * letterCount P g + 1) * m :=
    Nat.mul_le_mul_left _ hlt
  linarith

end Published3
