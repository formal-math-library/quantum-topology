/-
The terms in the derivative of the sums over covers, in a filtered field.
-/
import Canon.Lemmas.GromovWitten.AnyLift.ChernFlow

/-!
# The flow in a filtered field

Let the field `K` have a filtration by subgroups, and let the weights of the torus have inverses in
step `-1`.  If the sum over covers with the marked points `k` and `k'` has its coefficients in step
`∑ (i + 2)`, over all their powers `i` of cotangent classes, the terms of its derivative do as well.

## Main definitions

* `GromovWitten.AnyLift.coeffsIn`: the Laurent series with coefficients in a subgroup.

## Main results

* `GromovWitten.AnyLift.twoSidedFlow_mem`: the terms of the derivative.
-/

noncomputable section

open Finset HahnSeries

namespace GromovWitten.AnyLift

/-- The series with coefficients in a subgroup. -/
def coeffsIn {R : Type*} [AddCommGroup R] (H : AddSubgroup R) : AddSubgroup (LaurentSeries R) where
  carrier := {f | ∀ i, f.coeff i ∈ H}
  zero_mem' := fun _ => H.zero_mem
  add_mem' hf hg := fun i => H.add_mem (hf i) (hg i)
  neg_mem' hf := fun i => H.neg_mem (hf i)

/-- The condition on the coefficients. -/
theorem mem_coeffsIn {R : Type*} [AddCommGroup R] {H : AddSubgroup R} {f : LaurentSeries R} :
    f ∈ coeffsIn H ↔ ∀ i, f.coeff i ∈ H :=
  Iff.rfl

variable {K : Type*} [Field K] {T : ℤ → AddSubgroup K} [SetLike.GradedMul T] (hT : Monotone T)
include hT

theorem mul_mem_coeffsIn {m n l : ℤ} {f g : LaurentSeries K} (hf : f ∈ coeffsIn (T m))
    (hg : g ∈ coeffsIn (T n)) (h : m + n ≤ l) : f * g ∈ coeffsIn (T l) := mem_coeffsIn.2 fun i => by
  rw [HahnSeries.coeff_mul]
  exact sum_mem fun p _ => hT h (SetLike.GradedMul.mul_mem (hf _) (hg _))

theorem single_mul_mem {m n l : ℤ} {y : K} (hy : y ∈ T m) {f : LaurentSeries K}
    (hf : f ∈ coeffsIn (T n)) (h : m + n ≤ l) (i : ℤ) : single i y * f ∈ coeffsIn (T l) :=
  mul_mem_coeffsIn hT (fun i' => by
    rw [coeff_single]
    split_ifs
    exacts [hy, zero_mem _]) hf h

theorem chernFlow_mem [Algebra ℚ K] (hq : ∀ q : ℚ, algebraMap ℚ K q ∈ T 0) {c W : K}
    (hc : c⁻¹ ∈ T (-1)) (hW : W⁻¹ ∈ T (-2)) {Φ : Multiset ℕ → LaurentSeries K} {m : ℤ}
    (h : ∀ l : Multiset ℕ, Φ l ∈ coeffsIn (T (l.sum + 2 * l.card + m))) (N : ℕ) (k : Multiset ℕ) :
    chernFlow c W N Φ k ∈ coeffsIn (T (k.sum + 2 * k.card + m)) := by
  have hqm {q : ℚ} {m : ℤ} {y : K} (hy : y ∈ T m) : algebraMap ℚ K q * y ∈ T m :=
    zero_add m ▸ SetLike.GradedMul.mul_mem (hq q) hy
  have hpow (i : ℕ) : c⁻¹ ^ i ∈ T (-i) := by
    induction i with
    | zero => simpa using hq 1
    | succ i ih =>
      rw [pow_succ, Nat.cast_succ, neg_add]
      exact SetLike.GradedMul.mul_mem ih hc
  have hW2 : (2 * W)⁻¹ ∈ T (-2) := by
    have h2 := hqm (q := 2⁻¹) hW
    rwa [map_inv₀, map_ofNat, ← mul_inv] at h2
  rw [chernFlow]
  refine add_mem (sum_mem fun p _ => ?_) ?_
  · refine single_mul_mem hT (n := k.sum + 2 * k.card + m + 2 * p + 2)
      (hqm (hpow (2 * p + 2))) ?_ (by push_cast; omega) 0
    refine sub_mem (sub_mem ?_ ?_) ?_
    · refine single_mul_mem hT hW (h _) ?_ _
      rw [Multiset.sum_cons, Multiset.card_cons]
      push_cast
      omega
    · refine multiset_sum_mem _ fun f hf => ?_
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hf
      have e : ((i + (2 * p + 1)) ::ₘ k.erase i).sum + 2 * ((i + (2 * p + 1)) ::ₘ k.erase i).card =
          k.sum + 2 * k.card + (2 * p + 1) := by
        rw [Multiset.sum_cons, Multiset.card_cons, Multiset.card_erase_add_one hi]
        have := Multiset.sum_erase hi
        omega
      exact fun n => hT (by omega) (h _ n)
    · refine single_mul_mem hT (n := k.sum + 2 * k.card + m + 2 * p + 4) hW2
        (sum_mem fun i hi => ?_) (by omega) 0
      have e : (i ::ₘ (2 * p - i) ::ₘ k).sum + 2 * (i ::ₘ (2 * p - i) ::ₘ k).card =
          k.sum + 2 * k.card + (2 * p + 4) := by
        have := Finset.mem_range.1 hi
        simp only [Multiset.sum_cons, Multiset.card_cons]
        omega
      have h1 : Φ (i ::ₘ (2 * p - i) ::ₘ k) ∈ coeffsIn (T (k.sum + 2 * k.card + m + 2 * p + 4)) :=
        fun n => hT (by omega) (h _ n)
      rcases neg_one_pow_eq_or (LaurentSeries K) i with h2 | h2
      · rwa [h2, one_mul]
      · rw [h2, neg_one_mul]
        exact neg_mem h1
  · refine single_mul_mem hT (n := k.sum + 2 * k.card + m + 1) hc (add_mem ?_ ?_) (by omega) 0
    · refine single_mul_mem hT hW2 (h _) ?_ _
      rw [Multiset.sum_cons, Multiset.card_cons]
      push_cast
      omega
    · refine single_mul_mem hT (m := 0) ?_ (h k) (by omega) 0
      have := hq (k.card / 2)
      rwa [map_div₀, map_natCast, map_ofNat] at this

/-- The terms of the derivative of the sums over covers of one degree. -/
theorem twoSidedFlow_mem [Algebra ℚ K] (hq : ∀ q : ℚ, algebraMap ℚ K q ∈ T 0) {a b : K}
    (ha : a⁻¹ ∈ T (-1)) (ha' : (a + 1)⁻¹ ∈ T (-1)) (hb : b⁻¹ ∈ T (-1)) (hb' : (b + 1)⁻¹ ∈ T (-1))
    {d : ℕ} (h : ∀ k k', twoSidedSum a b d k k' ∈
      coeffsIn (T (k.sum + 2 * k.card + (k'.sum + 2 * k'.card)))) (N : ℕ) (k k' : Multiset ℕ) :
    twoSidedFlow a b d N k k' ∈ coeffsIn (T (k.sum + 2 * k.card + (k'.sum + 2 * k'.card))) := by
  have hmul {x y : K} (hx : x⁻¹ ∈ T (-1)) (hy : y⁻¹ ∈ T (-1)) : (x * y)⁻¹ ∈ T (-2) :=
    mul_inv x y ▸ SetLike.GradedMul.mul_mem hx hy
  refine add_mem (chernFlow_mem hT hq hb (hmul ha hb) (fun l => h l k') N k) ?_
  rw [add_comm (k.sum + 2 * k.card : ℤ)]
  refine chernFlow_mem hT hq hb' ?_ (fun l => add_comm (l.sum + 2 * l.card : ℤ) _ ▸ h k l) N k'
  rw [inv_neg]
  exact neg_mem (hmul ha' hb')

end GromovWitten.AnyLift
