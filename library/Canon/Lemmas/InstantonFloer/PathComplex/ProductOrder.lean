/-
The product of two determinant lines in terms of vectors and of functions in the opposite order.
-/
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# The order in products of determinant lines

An operator whose kernel has the basis `k` and whose cokernel has a dual basis `q` is oriented by
the product of the `k` and of the `q`, the latter in the opposite order.  In the product of the
orientations of two operators the vectors `q` of the first have to pass all vectors of the second.

## Main results

* `SingularInstanton.ιMulti_mul_comm`: products of vectors commute up to sign.
* `SingularInstanton.ιMulti_mul_rev_mul`: **the product of two orientations.**
-/

open ExteriorAlgebra

namespace SingularInstanton

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A vector passes a product of `n` vectors with the sign `(-1) ^ n`. -/
theorem ι_mul_ιMulti (x : V) {n : ℕ} (v : Fin n → V) :
    ι R x * ιMulti R n v = (-1 : ℤ) ^ n • (ιMulti R n v * ι R x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := R) x (v 0))
    rw [ιMulti_succ_apply, ← mul_assoc, h, neg_mul, mul_assoc, ih, mul_smul_comm, ← mul_assoc,
      pow_succ', neg_one_mul, neg_smul]

/-- **Products of vectors commute up to sign.** -/
theorem ιMulti_mul_comm {m n : ℕ} (v : Fin m → V) (w : Fin n → V) :
    ιMulti R m v * ιMulti R n w = (-1 : ℤ) ^ (m * n) • (ιMulti R n w * ιMulti R m v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ιMulti_succ_apply, mul_assoc, ih, mul_smul_comm, ← mul_assoc (ι R (v 0)), ι_mul_ιMulti,
      smul_mul_assoc, smul_smul, ← pow_add, ← Nat.succ_mul, mul_assoc]

/-- **The product of two orientations**: those with the vectors `k`, `q` and `k'`, `q'`, the `q` and
`q'` in the opposite order, multiply to the one with the vectors `k, k'` and `q, q'`, up to the sign
of moving the `q` past the vectors `k'` and `q'`. -/
theorem ιMulti_mul_rev_mul {n m n' m' : ℕ} (k : Fin n → V) (q : Fin m → V) (k' : Fin n' → V)
    (q' : Fin m' → V) :
    ιMulti R n k * ιMulti R m (q ∘ Fin.rev) * (ιMulti R n' k' * ιMulti R m' (q' ∘ Fin.rev)) =
      (-1 : ℤ) ^ (m * (m' + n')) •
        (ιMulti R (n + n') (Fin.append k k') * ιMulti R (m + m') (Fin.append q q' ∘ Fin.rev)) := by
  have h1 : ιMulti R (m + m') (Fin.append q q' ∘ Fin.rev) =
      ιMulti R m' (q' ∘ Fin.rev) * ιMulti R m (q ∘ Fin.rev) := by
    rw [ιMulti_mul_ιMulti, ιMulti_apply, ιMulti_apply, Fin.append_comp_rev]
    exact congrArg List.prod (List.ofFn_congr (add_comm m m') _)
  rw [h1, ← ιMulti_mul_ιMulti, mul_assoc, ← mul_assoc (ιMulti R m _), ιMulti_mul_comm,
    smul_mul_assoc, mul_assoc _ (ιMulti R m _), ιMulti_mul_comm (q ∘ Fin.rev), mul_smul_comm,
    mul_smul_comm, mul_smul_comm, smul_smul, ← pow_add, ← mul_add, add_comm n', mul_assoc]

end SingularInstanton
