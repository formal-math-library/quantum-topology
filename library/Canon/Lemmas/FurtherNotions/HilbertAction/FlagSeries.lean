/-
The exponential series of a ray of the elliptic Hall algebra and its quotient by a dilation.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# Exponential series and dilations

If `H(x) = exp (∑ a_k x^k / k)` then `θ(x) = H(x) / H(x / Q)` is `exp (∑ (1 - Q^(-k)) a_k x^k / k)`.
Conversely the `a_k` are known from `θ`, and so are the coefficients `P_k` of `x H' / H`.

## Main results

* `FurtherNotions.HilbertAction.eq_of_exponentialSeries`: the `P_k` are the `a_k`.
-/

namespace FurtherNotions.HilbertAction

open Finset PowerSeries

open scoped IsMulCommutative

variable {K : Type*} [Field K]

/-- The series in a commutative algebra. -/
theorem eq_of_exponentialSeries_comm {C : Type*} [CommRing C] [Algebra K C] {p : K}
    (hp : ∀ k : ℕ, 0 < k → p ^ k ≠ 1) {a P θ H : ℕ → C} (hH0 : H 0 = 1)
    (h1 : ∀ k : ℕ, ((k : K) + 1) • θ (k + 1) =
      ∑ r ∈ range (k + 1), (1 - p ^ (r + 1)) • (a (r + 1) * θ (k - r)))
    (h2 : ∀ k : ℕ, H k = ∑ i ∈ range (k + 1), p ^ (k - i) • (θ i * H (k - i)))
    (h3 : ∀ k : ℕ, ((k : K) + 1) • H (k + 1) = ∑ r ∈ range (k + 1), P (r + 1) * H (k - r))
    (k : ℕ) : P (k + 1) = a (k + 1) := by
  set R := rescale (algebraMap K C p) with hR
  have hrec : ∀ (f g h : ℕ → C), (∀ k : ℕ, ((k : K) + 1) • h (k + 1) =
      ∑ r ∈ range (k + 1), f (r + 1) * g (k - r)) →
      derivative C (mk h) = mk (fun k => f (k + 1)) * mk g := fun f g h e => by
    ext k
    rw [coeff_derivative, coeff_mk, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
    rw [← e k, Algebra.smul_def, map_add, map_natCast, map_one, mul_comm]
  have e1 : derivative C (mk θ) = mk (fun k => (1 - p ^ (k + 1)) • a (k + 1)) * mk θ :=
    hrec (fun k => (1 - p ^ k) • a k) θ θ fun k => by simpa only [smul_mul_assoc] using h1 k
  have e3 : derivative C (mk H) = mk (fun k => P (k + 1)) * mk H := hrec P H H h3
  have e2 : mk H = mk θ * R (mk H) := by
    ext k
    rw [coeff_mk, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, h2 k]
    refine sum_congr rfl fun i _ => ?_
    rw [hR, coeff_rescale, coeff_mk, coeff_mk, Algebra.smul_def, map_pow]
    ring
  have e4 : ∀ f : C⟦X⟧, derivative C (R f) = algebraMap K C p • R (derivative C f) := fun f => by
    ext k
    rw [coeff_derivative, hR, coeff_rescale, coeff_smul, coeff_rescale, coeff_derivative,
      smul_eq_mul]
    ring
  have hunit : IsUnit (mk H) := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, hH0]
    exact isUnit_one
  have key : mk (fun k => P (k + 1)) = mk (fun k => (1 - p ^ (k + 1)) • a (k + 1)) +
      algebraMap K C p • R (mk fun k => P (k + 1)) := by
    refine hunit.mul_right_cancel ?_
    rw [← e3]
    conv_lhs => rw [e2]
    rw [Derivation.leibniz, e4, e3, map_mul, e1, smul_eq_mul, smul_eq_mul, Algebra.smul_def,
      Algebra.smul_def]
    linear_combination (-mk (fun k => (1 - p ^ (k + 1)) • a (k + 1)) -
      algebraMap C C⟦X⟧ (algebraMap K C p) * R (mk fun k => P (k + 1))) * e2
  have hk := congrArg (coeff k) key
  rw [map_add, coeff_mk, coeff_mk, coeff_smul, hR, coeff_rescale, coeff_mk, smul_eq_mul] at hk
  have h4 : (1 - p ^ (k + 1)) • (P (k + 1) - a (k + 1)) = 0 := by
    rw [smul_sub, sub_eq_zero, Algebra.smul_def, map_sub, map_one, map_pow]
    linear_combination hk
  exact sub_eq_zero.1 ((smul_eq_zero_iff_right (sub_ne_zero.2 (hp (k + 1) k.succ_pos).symm)).1 h4)

/-- **The coefficients of the logarithmic derivative**: let the `a_k` commute and let `θ` be the
exponential series of the `(1 - p^k) a_k / k`.  If `H(x) = θ(x) H(p x)` and `x H' = P H`, then the
coefficients of `P` are the `a_k`. -/
theorem eq_of_exponentialSeries [CharZero K] {A : Type*} [Ring A] [Algebra K A] {p : K}
    (hp : ∀ k : ℕ, 0 < k → p ^ k ≠ 1) {a P θ H : ℕ → A} (hθ0 : θ 0 = 1) (hH0 : H 0 = 1)
    (ha : ∀ i j : ℕ, a (i + 1) * a (j + 1) = a (j + 1) * a (i + 1))
    (h1 : ∀ k : ℕ, ((k : K) + 1) • θ (k + 1) =
      ∑ r ∈ range (k + 1), (1 - p ^ (r + 1)) • (a (r + 1) * θ (k - r)))
    (h2 : ∀ k : ℕ, H k = ∑ i ∈ range (k + 1), p ^ (k - i) • (θ i * H (k - i)))
    (h3 : ∀ k : ℕ, ((k : K) + 1) • H (k + 1) = ∑ r ∈ range (k + 1), P (r + 1) * H (k - r))
    (k : ℕ) : P (k + 1) = a (k + 1) := by
  set s : Set A := Set.range fun i : ℕ => a (i + 1)
  set S := Algebra.adjoin K s with hS
  have hs : IsMulCommutative S := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ha i j)
  have ha' : ∀ i, a (i + 1) ∈ S := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have hθ : ∀ k, θ k ∈ S := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    cases k with
    | zero => rw [hθ0]; exact S.one_mem
    | succ k =>
      refine (S.toSubmodule.smul_mem_iff (Nat.cast_add_one_ne_zero (R := K) k)).1 ?_
      rw [h1]
      exact S.sum_mem fun r _ => S.smul_mem (S.mul_mem (ha' r) (ih _ (by omega))) _
  have hH : ∀ k, H k ∈ S := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    cases k with
    | zero => rw [hH0]; exact S.one_mem
    | succ k =>
      refine (S.toSubmodule.smul_mem_iff (sub_ne_zero.2 (hp (k + 1) k.succ_pos).symm)).1 ?_
      have h := h2 (k + 1)
      rw [sum_range_succ', hθ0, one_mul, Nat.sub_zero] at h
      rw [sub_smul, one_smul, sub_eq_iff_eq_add.2 h]
      exact S.sum_mem fun r _ => S.smul_mem (S.mul_mem (hθ _) (ih _ (by omega))) _
  have hP : ∀ k, P (k + 1) ∈ S := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    have h := h3 k
    rw [sum_range_succ, Nat.sub_self, hH0, mul_one] at h
    rw [← sub_eq_iff_eq_add'.2 h]
    exact S.sub_mem (S.smul_mem (hH _) _) (S.sum_mem fun r hr =>
      S.mul_mem (ih r (mem_range.1 hr)) (hH _))
  have key := eq_of_exponentialSeries_comm (C := S) hp (a := fun k => ⟨a (k - 1 + 1), ha' _⟩)
    (P := fun k => ⟨P (k - 1 + 1), hP _⟩) (θ := fun k => ⟨θ k, hθ k⟩) (H := fun k => ⟨H k, hH k⟩)
    (Subtype.ext hH0) (fun k => Subtype.ext (by simpa using h1 k))
    (fun k => Subtype.ext (by simpa using h2 k)) (fun k => Subtype.ext (by simpa using h3 k)) k
  exact congrArg Subtype.val key

end FurtherNotions.HilbertAction
