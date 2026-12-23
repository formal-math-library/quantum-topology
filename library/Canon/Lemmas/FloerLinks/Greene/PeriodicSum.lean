/-
Periodic functions on the integers and their values at roots of unity.
-/
import Canon.Lemmas.Manifold3.LensClassification.RootsOfUnity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Ring.Periodic

/-!
# Periodic functions and roots of unity

For a function of period `p` the sum over a period does not change under an affine change of the
index with slope prime to `p`, and the function is determined by the sums `∑ f(i) ω ^ i` at the
`p`-th roots of unity `ω`.

## Main results

* `FloerLinks.Greene.sum_range_affine`: the change of the index.
* `FloerLinks.Greene.sum_range_add_zpow`: the sum of a translate.
* `FloerLinks.Greene.eq_zero_of_forall_sum_zpow_eq_zero`: the inversion.
-/

namespace FloerLinks.Greene

open Finset

variable {p : ℕ} {A : Type*}

/-- A periodic function through the residues. -/
theorem apply_eq_of_periodic [NeZero p] {f : ℤ → A} (hf : Function.Periodic f (p : ℤ)) (i : ℤ) :
    f i = f ((i : ZMod p).val) := by
  rw [ZMod.val_intCast, ← hf.sub_int_mul_eq (x := i) (n := i / p)]
  congr 1
  have := Int.mul_ediv_add_emod i p
  simp only [Int.cast_id]
  linarith

/-- The sum over a period as a sum over the residues. -/
theorem sum_range_eq_sum_zmod [NeZero p] [AddCommMonoid A] (f : ℤ → A) :
    ∑ i ∈ range p, f i = ∑ x : ZMod p, f x.val :=
  sum_bij' (fun i _ => (i : ZMod p)) (fun x _ => x.val) (fun _ _ => mem_univ _)
    (fun x _ => mem_range.2 x.val_lt) (fun i hi => ZMod.val_natCast_of_lt (mem_range.1 hi))
    (fun x _ => ZMod.natCast_zmod_val x)
    fun i hi => by rw [ZMod.val_natCast_of_lt (mem_range.1 hi)]

/-- An affine change of the index with slope prime to the period. -/
theorem sum_range_affine [NeZero p] [AddCommMonoid A] {f : ℤ → A}
    (hf : Function.Periodic f (p : ℤ)) {u : ℤ} (hu : IsCoprime u (p : ℤ)) (c : ℤ) :
    ∑ i ∈ range p, f (u * i + c) = ∑ i ∈ range p, f i := by
  obtain ⟨v, w, hvw⟩ := hu
  have h1 : (u : ZMod p) * (v : ZMod p) = 1 := by
    have := congrArg (fun x : ℤ => (x : ZMod p)) hvw
    simp at this
    rw [mul_comm]; exact this
  rw [sum_range_eq_sum_zmod fun i => f (u * i + c), sum_range_eq_sum_zmod]
  refine Fintype.sum_bijective (fun x => (u : ZMod p) * x + c)
    (Finite.injective_iff_bijective.1 fun x y h => ?_) _ _ fun x => ?_
  · have e := congrArg ((v : ZMod p) * ·) (add_right_cancel h)
    simp only [← mul_assoc] at e
    rwa [mul_comm (v : ZMod p), h1, one_mul, one_mul] at e
  · rw [apply_eq_of_periodic hf]
    congr
    push_cast
    rw [ZMod.natCast_zmod_val]

/-- The sum at a root of unity of a translate. -/
theorem sum_range_add_zpow [NeZero p] {f : ℤ → ℂ} (hf : Function.Periodic f (p : ℤ)) {ω : ℂ}
    (hω : ω ^ p = 1) (d : ℤ) :
    ∑ i ∈ range p, f (i + d) * ω ^ (i : ℤ) = ω ^ (-d) * ∑ i ∈ range p, f i * ω ^ (i : ℤ) := by
  have h0 : ω ≠ 0 := fun h => by simp [h, zero_pow (NeZero.ne p)] at hω
  have hper : Function.Periodic (fun i : ℤ => f i * ω ^ i) (p : ℤ) := fun i => by
    simp only [hf i, zpow_add₀ h0, zpow_natCast, hω, mul_one]
  have h := sum_range_affine (f := fun i : ℤ => f i * ω ^ i) hper (u := 1) isCoprime_one_left d
  rw [mul_sum]
  simp only [one_mul] at h
  rw [← mul_sum, ← h, mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [mul_left_comm, ← zpow_add₀ h0, neg_add_cancel_comm_assoc]

/-- **Inversion.** A periodic function with all sums at the roots of unity zero is zero. -/
theorem eq_zero_of_forall_sum_zpow_eq_zero [NeZero p] {f : ℤ → ℂ}
    (hf : Function.Periodic f (p : ℤ))
    (h : ∀ ω : ℂ, ω ^ p = 1 → ∑ i ∈ range p, f i * ω ^ (i : ℤ) = 0) (k : ℤ) : f k = 0 := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  set k' := ((k : ZMod p).val)
  rw [apply_eq_of_periodic hf k]
  have e : ∑ n ∈ range p, (∑ i ∈ range p, f i * (ζ ^ n) ^ (i : ℤ)) * (ζ ^ n) ^ (-(k' : ℤ)) = 0 :=
    sum_eq_zero fun n _ => by
      rw [h _ (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]), zero_mul]
  simp only [sum_mul] at e
  rw [sum_comm] at e
  have e2 : ∀ i ∈ range p, (∑ n ∈ range p, f i * (ζ ^ n) ^ (i : ℤ) * (ζ ^ n) ^ (-(k' : ℤ))) =
      if i = k' then f i * p else 0 := fun i hi => by
    simp only [mul_assoc]
    rw [← mul_sum]
    simp only [← zpow_add₀ (pow_ne_zero _ (hζ.ne_zero (NeZero.ne p)))]
    rw [Manifold3.LensClassification.sum_zpow_primitiveRoot hζ]
    have hk : k' < p := ZMod.val_lt _
    have hi' := mem_range.1 hi
    by_cases hik : i = k'
    · simp [hik]
    · rw [if_neg hik, if_neg, mul_zero]
      intro hd
      refine hik (Int.ofNat_inj.1 (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hd ?_)))
      rw [abs_lt]
      omega
  rw [sum_congr rfl e2, sum_ite_eq', if_pos (mem_range.2 (ZMod.val_lt _))] at e
  exact (mul_eq_zero.1 e).resolve_right (Nat.cast_ne_zero.2 (NeZero.ne p))

end FloerLinks.Greene
