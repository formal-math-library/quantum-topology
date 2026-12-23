/-
Finite families of numbers and their products.
-/
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Products of counts

Two finitely supported functions to the natural numbers have a product, the sum of the products of
their values.  If counts `a`, `b` of pieces of two manifolds and counts `a'`, `b'` of the reversed
pieces are added to a common count `z`, then the products show whether `a = b`.

## Main results

* `UniversalPairing.countProduct_sub`.
-/

noncomputable section

namespace UniversalPairing

variable {D : Type*}

/-- The sum of the products of the values of two counts. -/
def countProduct (u v : D →₀ ℕ) : ℝ := u.sum fun C k => (k : ℝ) * v C

theorem countProduct_add_left (u u' v : D →₀ ℕ) :
    countProduct (u + u') v = countProduct u v + countProduct u' v := by
  classical
  exact Finsupp.sum_add_index' (by simp) fun C k k' => by push_cast; ring

theorem countProduct_add_right (u v v' : D →₀ ℕ) :
    countProduct u (v + v') = countProduct u v + countProduct u v' := by
  simp [countProduct, mul_add, Finsupp.sum_add]

/-- A product as a sum over any set that contains the supports. -/
theorem countProduct_eq_sum {u v : D →₀ ℕ} {s : Finset D} (hu : u.support ⊆ s) :
    countProduct u v = ∑ C ∈ s, (u C : ℝ) * v C :=
  Finsupp.sum_of_support_subset u hu _ fun C _ => by simp

theorem countProduct_comm (u v : D →₀ ℕ) : countProduct u v = countProduct v u := by
  classical
  rw [countProduct_eq_sum (s := u.support ∪ v.support) Finset.subset_union_left,
    countProduct_eq_sum (s := u.support ∪ v.support) Finset.subset_union_right]
  exact Finset.sum_congr rfl fun C _ => mul_comm _ _

/-- The square of the difference of two counts. -/
theorem countProduct_sub (u v : D →₀ ℕ) :
    0 ≤ countProduct u u + countProduct v v - 2 * countProduct u v ∧
      (countProduct u u + countProduct v v - 2 * countProduct u v = 0 → u = v) := by
  classical
  have h : countProduct u u + countProduct v v - 2 * countProduct u v =
      ∑ C ∈ u.support ∪ v.support, ((u C : ℝ) - v C) ^ 2 := by
    rw [countProduct_eq_sum (u := u) (v := u) (s := u.support ∪ v.support) Finset.subset_union_left,
      countProduct_eq_sum (u := u) (v := v) (s := u.support ∪ v.support) Finset.subset_union_left,
      countProduct_eq_sum (u := v) (v := v) (s := u.support ∪ v.support) Finset.subset_union_right,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun C _ => by ring
  rw [h]
  refine ⟨Finset.sum_nonneg fun C _ => sq_nonneg _, fun h0 => Finsupp.ext fun C => ?_⟩
  by_cases hC : C ∈ u.support ∪ v.support
  · have := (Finset.sum_eq_zero_iff_of_nonneg fun C _ => sq_nonneg _).1 h0 C hC
    exact_mod_cast sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hC
    rw [hC.1, hC.2]

/-- **Counts of a union and of the two doubles.** -/
theorem countProduct_defect (z a a' b b' : D →₀ ℕ) :
    2 * countProduct (z + (a + b')) (z + (b + a')) -
        countProduct (z + (a + a')) (z + (a + a')) - countProduct (z + (b + b')) (z + (b + b')) =
      -(countProduct a a + countProduct b b - 2 * countProduct a b) -
        (countProduct a' a' + countProduct b' b' - 2 * countProduct a' b') := by
  simp only [countProduct_add_left, countProduct_add_right]
  rw [countProduct_comm a z, countProduct_comm b' z, countProduct_comm a' z, countProduct_comm b z,
    countProduct_comm a' a, countProduct_comm b' b, countProduct_comm b' a']
  ring

end UniversalPairing
