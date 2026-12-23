/-
The sums over covers along the flow, in a field with filtrations.
-/
import Canon.Lemmas.GromovWitten.AnyLift.FilteredFlow
import Canon.Lemmas.GromovWitten.AnyLift.TwoSidedFlow

/-!
# The induction along the flow

The weight `b` of the torus is a variable of the field `K`, which has filtrations `T 0`, `T 1`, …
such that an element of `T j` lies in the same step of `T (j + 1)` if its derivative is small
enough.  If the coefficients of the sums over covers lie in the steps of `T 0` given by their
marked points, and those of the terms of their derivatives one step lower, then the coefficients
of the sums lie in these steps of every `T j`.

## Main definitions

* `GromovWitten.AnyLift.zerothSteps`: the elements in step `0` of every filtration.

## Main results

* `GromovWitten.AnyLift.twoSidedSum_mem`: **the induction.**
-/

noncomputable section

open Finset HahnSeries

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K]

section Subalgebra

variable {O : Subalgebra ℚ K}

/-- The multiple from the edges. -/
theorem exists_mul_sum_eq {z : K} (hz : z ∈ O) (d M : ℕ) :
    ∃ s ∈ O, d * ∑ i ∈ range M, (-1) ^ i / (i + 1) * z ^ (i + 1) = s * z := by
  refine ⟨d * ∑ i ∈ range M, (-1) ^ i / (i + 1) * z ^ i, mul_mem (natCast_mem O d)
    (sum_mem fun i _ => ?_), ?_⟩
  · have h := mul_mem (O.algebraMap_mem ((-1) ^ i / (i + 1))) (pow_mem hz i)
    rwa [map_div₀, map_pow, map_neg, map_one, map_add, map_natCast, map_one] at h
  · rw [mul_assoc, sum_mul]
    simp only [pow_succ, mul_assoc]

/-- The inverse of a weight over another one. -/
theorem inv_one_add_mul_inv_mem {y : K} (hy : y ≠ 0) {s : ℚ} (hs : y + s ≠ 0)
    (h : (y + s)⁻¹ ∈ O) : (1 + s * y⁻¹)⁻¹ ∈ O := by
  have e : (1 + s * y⁻¹)⁻¹ = 1 - algebraMap ℚ K s * (y + s)⁻¹ := by
    have h1 : 1 + s * y⁻¹ = (y + s) * y⁻¹ := by rw [add_mul, mul_inv_cancel₀ hy]
    rw [h1, mul_inv, inv_inv, eq_ratCast, eq_sub_iff_add_eq, mul_comm, ← add_mul,
      mul_inv_cancel₀ hs]
  exact e ▸ sub_mem O.one_mem (mul_mem (O.algebraMap_mem s) h)

end Subalgebra

variable {T : ℕ → ℤ → AddSubgroup K} [∀ j, SetLike.GradedMul (T j)]

/-- The elements in step `0` of every filtration. -/
def zerothSteps (hq : ∀ j (q : ℚ), algebraMap ℚ K q ∈ T j 0) : Subalgebra ℚ K where
  carrier := {y | ∀ j, y ∈ T j 0}
  add_mem' hf hg j := add_mem (hf j) (hg j)
  mul_mem' hy hz j := add_zero (0 : ℤ) ▸ SetLike.GradedMul.mul_mem (hy j) (hz j)
  algebraMap_mem' q j := hq j q

/-- The condition on the elements. -/
theorem mem_zerothSteps (hq : ∀ j (q : ℚ), algebraMap ℚ K q ∈ T j 0) {y : K} :
    y ∈ zerothSteps hq ↔ ∀ j, y ∈ T j 0 :=
  Iff.rfl

/-- **The coefficients of the sums over covers** lie in the steps given by the marked points. -/
theorem twoSidedSum_mem {D : Derivation ℚ K K} {a b : K} (ha : D a = 0) (hb : D b = 1)
    (hT : ∀ j, Monotone (T j)) (hq : ∀ j (q : ℚ), algebraMap ℚ K q ∈ T j 0)
    (hab : ∀ j, a ∈ T j 1) (ha0 : a ≠ 0) (ha0' : ∀ j, a⁻¹ ∈ T j (-1)) (ha1 : a + 1 ≠ 0)
    (ha1' : ∀ j, (a + 1)⁻¹ ∈ T j (-1)) (hb0 : ∀ s : ℚ, b + s ≠ 0)
    (hb0' : ∀ (s : ℚ) j, (b + s)⁻¹ ∈ T j (-1))
    (hsucc : ∀ j m, ∀ y ∈ T j m, D y ∈ T j (if j = 0 then m - 1 else m) → y ∈ T (j + 1) m)
    (hA : ∀ d k k', twoSidedSum a b d k k' ∈
      coeffsIn (T 0 (k.sum + 2 * k.card + (k'.sum + 2 * k'.card))))
    (hF : ∀ d N k k', twoSidedFlow a b d N k k' ∈
      coeffsIn (T 0 (k.sum + 2 * k.card + (k'.sum + 2 * k'.card) - 1))) (j d : ℕ)
    (k k' : Multiset ℕ) :
    twoSidedSum a b d k k' ∈ coeffsIn (T j (k.sum + 2 * k.card + (k'.sum + 2 * k'.card))) := by
  induction j generalizing d k k' with
  | zero => exact hA d k k'
  | succ j ih =>
    refine mem_coeffsIn.2 fun n => hsucc j _ _ (mem_coeffsIn.1 (ih d k k') n) ?_
    have hbO (j : ℕ) : b⁻¹ ∈ T j (-1) := by simpa using hb0' 0 j
    have hb1 : (b + 1)⁻¹ ∈ T j (-1) := by simpa using hb0' 1 j
    have hO {z : K} (hz : ∀ j, z ∈ T j (-1)) : z ∈ zerothSteps hq := fun j => hT j (by omega) (hz j)
    obtain ⟨N, hN⟩ := exists_coeff_coeffDerivation_twoSidedSum ha hb ha0 ha1 (hO hbO)
      (fun j => SetLike.GradedMul.mul_mem (hab j) (hbO j)) hb0 (fun s => inv_one_add_mul_inv_mem
        (by simpa using hb0 0) (hb0 s) (hO (hb0' s))) d k k' n 1
    obtain ⟨c, hc, h⟩ := hN N le_rfl
    obtain ⟨s, hs, e⟩ := exists_mul_sum_eq (hO hbO) d (2 * N + 2)
    rw [e, coeff_sub, sub_eq_iff_eq_add', pow_one, coeff_coeffDerivation] at h
    rw [h]
    have hflow (d : ℕ) (k k' : Multiset ℕ) : twoSidedFlow a b d N k k' ∈ coeffsIn
        (T j (if j = 0 then k.sum + 2 * k.card + (k'.sum + 2 * k'.card) - 1 else
          k.sum + 2 * k.card + (k'.sum + 2 * k'.card))) := by
      split_ifs with hj
      · exact hj ▸ hF d N k k'
      · exact twoSidedFlow_mem (hT j) (hq j) (ha0' j) (ha1' j) (hbO j) hb1 (ih d) N k k'
    have hs' : C (s * b⁻¹) ∈ coeffsIn (T j (if j = 0 then -1 else 0)) := mem_coeffsIn.2 fun i => by
      rw [C_apply, coeff_single]
      split_ifs with h1 h2
      exacts [SetLike.GradedMul.mul_mem (hs j) (hbO j), zero_mem _,
        hT j (show (0 + -1 : ℤ) ≤ 0 by omega) (SetLike.GradedMul.mul_mem (hs j) (hbO j)),
        zero_mem _]
    refine add_mem (mem_coeffsIn.1 (add_mem (hflow d k k') (mul_mem_coeffsIn (hT j)
      (sub_mem hs' (by simpa using hflow 0 0 0)) (ih d k k') (by split_ifs <;> omega))) n)
      (hT j ?_ (SetLike.GradedMul.mul_mem (hc j) (hbO j)))
    split_ifs <;> omega

end GromovWitten.AnyLift
