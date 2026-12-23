/-
Shifted products of brackets are `q`-proper.
-/
import Canon.Lemmas.QHolonomic.Proper

/-!
# Shifted products of brackets are `q`-proper

Let `a` and `v` be units of a field with `a ^ i * v ^ j ≠ 1` unless `i = j = 0`.  The product of
the shifted brackets `a v ^ t - a⁻¹ v ^ (-t)` for `0 ≤ t < z`, extended by zero to negative `z`,
and its inverse, extended by zero in the same way, are `q`-proper functions of `z`.  With
`a = q ^ N` these are the products in the quantum dimensions of the symmetric powers of `sl_N`.
An offset `c` in the exponent is the replacement of `a` by `a v ^ c`, which keeps the hypothesis.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.isQProperOne_shiftProd`, `Homfly.SymColour.isQProperOne_shiftProdInv`;
* `Homfly.SymColour.independent_mul_zpow`: the hypothesis survives an offset.
-/

noncomputable section

open Finset QHolonomic

namespace Homfly.SymColour

variable {K : Type*} [Field K]

/-- The shifted bracket `a v ^ t - a⁻¹ v ^ (-t)`. -/
def shiftBrc (a v : Kˣ) (t : ℤ) : K :=
  ((a * v ^ t : Kˣ) : K) - (((a * v ^ t)⁻¹ : Kˣ) : K)

/-- The shifted bracket in the field operations. -/
theorem shiftBrc_eq (a v : Kˣ) (t : ℤ) :
    shiftBrc a v t = (a : K) * (v : K) ^ t - (a : K)⁻¹ * (v : K) ^ (-t) := by
  simp [shiftBrc, Units.val_zpow_eq_zpow_val, mul_comm]

/-- An offset in the exponent is a change of `a`. -/
theorem shiftBrc_mul_zpow (a v : Kˣ) (c t : ℤ) :
    shiftBrc (a * v ^ c) v t = shiftBrc a v (c + t) := by
  simp only [shiftBrc, mul_assoc, zpow_add]

/-- Independence of `a` and `v` passes to `a v ^ c` and `v`. -/
theorem independent_mul_zpow {a v : Kˣ}
    (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * v ^ j ≠ 1) (c : ℤ) :
    ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → (a * v ^ c) ^ i * v ^ j ≠ 1 := by
  intro i j hij
  rw [mul_zpow, ← zpow_mul, mul_assoc, ← zpow_add]
  refine h i (c * i + j) ?_
  by_cases hi : i = 0
  · subst hi
    simpa using hij
  · exact Or.inl hi

/-- Independence of `a` and `v` says in particular that `v` is not a root of unity. -/
theorem zpow_ne_one_of_independent {a v : Kˣ}
    (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * v ^ j ≠ 1) : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1 :=
  fun n hn => by simpa using h 0 n (Or.inr hn)

/-- A shifted bracket does not vanish when `a` and `v` are independent. -/
theorem shiftBrc_ne_zero {a v : Kˣ} (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * v ^ j ≠ 1)
    (t : ℤ) : shiftBrc a v t ≠ 0 := by
  intro h0
  rw [shiftBrc, sub_eq_zero] at h0
  have h1 : a * v ^ t = (a * v ^ t)⁻¹ := Units.ext h0
  refine h 2 (2 * t) (Or.inl two_ne_zero) ?_
  rw [mul_comm 2 t, zpow_mul, ← mul_zpow, zpow_two]
  nth_rewrite 1 [h1]
  exact inv_mul_cancel _

/-- The shifted bracket is a Laurent polynomial of degree at most one in `v ^ x`. -/
theorem shiftBrc_mem_polySpan (a v : Kˣ) :
    (fun x : Unit → ℤ => shiftBrc a v (x ())) ∈ polySpan v Unit 1 := by
  have h1 := qchar_unit_mem_polySpan v (N := 1) (a := 1) (by simp)
  have h2 := qchar_unit_mem_polySpan v (N := 1) (a := -1) (by simp)
  have h3 : (fun x : Unit → ℤ => shiftBrc a v (x ())) =
      (a : K) • (fun x : Unit → ℤ => ((v ^ (1 * x ()) : Kˣ) : K)) -
        ((a⁻¹ : Kˣ) : K) • fun x : Unit → ℤ => ((v ^ (-1 * x ()) : Kˣ) : K) := by
    funext x
    simp only [shiftBrc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_inv, one_mul, neg_mul,
      zpow_neg, Units.val_mul]
  rw [h3]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

/-- The product of the shifted brackets for `0 ≤ t < z`, zero for negative `z`. -/
def shiftProd (a v : Kˣ) (z : ℤ) : K :=
  if 0 ≤ z then ∏ t ∈ range z.toNat, shiftBrc a v t else 0

/-- The inverse of `shiftProd`, zero for negative arguments. -/
def shiftProdInv (a v : Kˣ) (z : ℤ) : K :=
  (shiftProd a v z)⁻¹

/-- `shiftProd` at a natural number. -/
theorem shiftProd_natCast (a v : Kˣ) (n : ℕ) :
    shiftProd a v n = ∏ t ∈ range n, shiftBrc a v t := by
  simp [shiftProd]

/-- `shiftProd` vanishes at the negative integers. -/
theorem shiftProd_of_neg (a v : Kˣ) {z : ℤ} (hz : z < 0) : shiftProd a v z = 0 := by
  simp [shiftProd, not_le.2 hz]

/-- The recursion of `shiftProd` on the non-negative integers. -/
theorem shiftProd_succ (a v : Kˣ) {z : ℤ} (hz : 0 ≤ z) :
    shiftProd a v (z + 1) = shiftBrc a v z * shiftProd a v z := by
  lift z to ℕ using hz
  rw [← Nat.cast_succ, shiftProd_natCast, shiftProd_natCast, prod_range_succ, mul_comm]

/-- The product of the shifted brackets is `q`-proper. -/
theorem isQProperOne_shiftProd {a v : Kˣ}
    (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * v ^ j ≠ 1) : IsQProperOne v (shiftProd a v) :=
  isQProperOne_of_forward v (zpow_ne_one_of_independent h) _ 1 _ (shiftBrc_mem_polySpan a v)
    (fun _ hx => shiftProd_of_neg a v hx) fun _ hx => shiftProd_succ a v hx

/-- The extension of the inverse product to all integers by its recursion. -/
private def shiftInvExt (a v : Kˣ) (z : ℤ) : K :=
  if 0 ≤ z then (shiftProd a v z)⁻¹ else ∏ t ∈ range (-z).toNat, shiftBrc a v (z + t)

private theorem shiftInvExt_rec {a v : Kˣ}
    (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * v ^ j ≠ 1) (z : ℤ) :
    shiftInvExt a v z = shiftBrc a v z * shiftInvExt a v (z + 1) := by
  rcases le_or_gt 0 z with hz | hz
  · rw [shiftInvExt, shiftInvExt, if_pos hz, if_pos (by omega), shiftProd_succ a v hz, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ (shiftBrc_ne_zero h z), one_mul]
  · have h1 : (-z).toNat = (-(z + 1)).toNat + 1 := by omega
    rw [shiftInvExt, if_neg (not_le.2 hz), h1, prod_range_succ', Nat.cast_zero, add_zero,
      mul_comm]
    congr 1
    rw [shiftInvExt]
    split_ifs with hz1
    · obtain rfl : z = -1 := by omega
      simp [shiftProd]
    · refine prod_congr rfl fun t _ => ?_
      rw [Nat.cast_succ, add_comm (t : ℤ), add_assoc]

/-- The inverse of the product of the shifted brackets is `q`-proper. -/
theorem isQProperOne_shiftProdInv {a v : Kˣ}
    (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * v ^ j ≠ 1) : IsQProperOne v (shiftProdInv a v) := by
  have h1 : IsQProperOne v (shiftInvExt a v) :=
    isQProperOne_of_backward v _ 1 _ (shiftBrc_mem_polySpan a v) (shiftInvExt_rec h)
  have h2 : (fun x : Unit → ℤ => shiftProdInv a v (x ())) =
      (fun x : Unit → ℤ => heav K (x ())) * fun x : Unit → ℤ => shiftInvExt a v (x ()) := by
    funext x
    by_cases hx : 0 ≤ x ()
    · simp [shiftProdInv, shiftInvExt, heav, hx]
    · simp [shiftProdInv, heav, hx, shiftProd_of_neg a v (not_le.1 hx)]
  rw [IsQProperOne, h2]
  exact IsQProper.mul (isQProperOne_heav v (zpow_ne_one_of_independent h)) h1

end Homfly.SymColour

end
