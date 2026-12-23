import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Exchanged idempotents

In a topological algebra over the real numbers let `v` and `w` exchange two orthogonal idempotents.
Then an invertible element that is joined to the identity by invertible elements exchanges them too.
So an invertible element that differs from the identity on the first idempotent only may be moved to
the second one.

## Main definitions

* `FurtherNotions.IsExchange v w`: the elements `v` and `w` exchange two orthogonal idempotents.

## Main results

* `FurtherNotions.IsExchange.joinedIn`: an invertible element is moved from one idempotent to the other.
* `FurtherNotions.IsExchange.exists_joinedIn_one_add`: an invertible element that sends one idempotent
  into the complement of the other is moved to one that is the identity on the first.
-/

open Topology Set

namespace FurtherNotions

/-- Products of invertible elements that are joined by paths are joined by a path. -/
theorem joinedIn_isUnit_mul {A : Type*} [TopologicalSpace A] [Monoid A] [ContinuousMul A]
    {a b c d : A} (h : JoinedIn {u : A | IsUnit u} a b) (h' : JoinedIn {u : A | IsUnit u} c d) :
    JoinedIn {u : A | IsUnit u} (a * c) (b * d) :=
  (h.mul h').mono fun _ ⟨_, hx, _, hy, e⟩ => e ▸ hx.mul hy

variable {A : Type*} [Ring A] {v w a T : A}

/-- The elements `v` and `w` exchange the orthogonal idempotents `w * v` and `v * w`. -/
structure IsExchange (v w : A) : Prop where
  left_mul_self : v * v = 0
  right_mul_self : w * w = 0
  left_mul : v * w * v = v
  right_mul : w * v * w = w

/-- The exchange in the other direction. -/
theorem IsExchange.symm (h : IsExchange v w) : IsExchange w v :=
  ⟨h.right_mul_self, h.left_mul_self, h.right_mul, h.left_mul⟩

variable [TopologicalSpace A] [IsTopologicalRing A] [Algebra ℝ A] [ContinuousSMul ℝ A]

/-- An element `1 + N` with `N² = 0` is joined to the identity by invertible elements. -/
theorem joinedIn_one_add {N : A} (hN : N * N = 0) : JoinedIn {u : A | IsUnit u} 1 (1 + N) := by
  refine ⟨⟨⟨fun t => 1 + (t : ℝ) • N, by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
  refine ⟨⟨1 + (t : ℝ) • N, 1 - (t : ℝ) • N, ?_, ?_⟩, rfl⟩ <;>
    simp [mul_sub, add_mul, mul_add, sub_mul, hN]

/-- Two orthogonal idempotents that are exchanged by some elements are exchanged by an invertible
element that is joined to the identity by invertible elements. -/
theorem IsExchange.exists_joinedIn (h : IsExchange v w) :
    ∃ r : Aˣ, JoinedIn {u : A | IsUnit u} 1 r ∧ r * w = v * w ∧ w * r = w * v := by
  have hw : (-w) * (-w) = 0 := by rw [neg_mul_neg, h.right_mul_self]
  have hr : JoinedIn {u : A | IsUnit u} 1 ((1 + -w) * (1 + v) * (1 + -w)) := by
    simpa using joinedIn_isUnit_mul (joinedIn_isUnit_mul (joinedIn_one_add hw)
      (joinedIn_one_add h.left_mul_self)) (joinedIn_one_add hw)
  obtain ⟨r, hr'⟩ := hr.target_mem
  rw [← hr'] at hr
  have h₁ : (1 + -w) * w = w := by simp [add_mul, h.right_mul_self]
  have h₂ : w * (1 + -w) = w := by simp [mul_add, h.right_mul_self]
  refine ⟨r, hr, ?_, ?_⟩
  · rw [hr', mul_assoc, h₁, mul_assoc, add_mul 1 v, one_mul, mul_add, h₁, add_mul, one_mul, neg_mul,
      ← mul_assoc, h.right_mul, add_comm, neg_add_cancel_right]
  · rw [hr', ← mul_assoc, ← mul_assoc, h₂, mul_add w, mul_one, add_mul, h₂, mul_add, mul_one,
      mul_neg, h.right_mul, add_comm, neg_add_cancel_right]

/-- What an invertible element does on one of two exchanged idempotents can be moved to the other
one. -/
theorem IsExchange.joinedIn (h : IsExchange v w) (ha : IsUnit (1 + a)) (hva : w * v * a = a)
    (hav : a * (w * v) = a) : JoinedIn {u : A | IsUnit u} (1 + a) (1 + v * a * w) := by
  obtain ⟨r, hr, hrw, hwr⟩ := h.exists_joinedIn
  have e : r * (1 + a) = (1 + v * a * w) * r := by
    rw [mul_add, mul_one, add_mul, one_mul, mul_assoc (v * a), hwr, mul_assoc v, hav]
    congr 1
    nth_rw 1 [← hva]
    rw [← mul_assoc, ← mul_assoc, hrw, h.left_mul]
  have hr' : JoinedIn {u : A | IsUnit u} 1 (r⁻¹ : Aˣ) := by
    simpa using joinedIn_isUnit_mul (.refl r⁻¹.isUnit) hr.symm
  have := joinedIn_isUnit_mul (joinedIn_isUnit_mul hr (.refl ha)) hr'
  rwa [one_mul, mul_one, e, mul_assoc, r.mul_inv, mul_one] at this

/-- An invertible element `T` that sends one of two exchanged idempotents into the complement of the
other is joined by invertible elements to one that is the identity on the first and preserves its
complement. -/
theorem IsExchange.exists_joinedIn_one_add (h : IsExchange v w) (hT : IsUnit T)
    (hvT : v * w * T * w = 0) :
    ∃ a, JoinedIn {u : A | IsUnit u} T (1 + a) ∧ w * v * a = 0 ∧ a * (w * v) = 0 := by
  obtain ⟨T, rfl⟩ := hT
  have e₁ : (1 - v * w) * v = 0 := by rw [sub_mul, one_mul, h.left_mul, sub_self]
  have e₂ : (1 - v * w) * (T * w) = T * w := by
    rw [sub_mul, one_mul, ← mul_assoc (v * w), hvT, sub_zero]
  have e₃ : v * (T⁻¹ : Aˣ) * (1 - v * w) * (T * w) = v * w := by
    rw [mul_assoc _ (1 - v * w), e₂, mul_assoc v, T.inv_mul_cancel_left]
  have h₁ : IsExchange (v * (T⁻¹ : Aˣ) * (1 - v * w)) (T * w) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_assoc _ (1 - v * w), ← mul_assoc (1 - v * w), ← mul_assoc (1 - v * w), e₁, zero_mul,
        zero_mul, mul_zero]
    · have : T * (w * v * w) * (T * w) = T * w * (v * w * T * w) := by simp only [mul_assoc]
      rwa [h.right_mul, hvT, mul_zero] at this
    · rw [e₃, ← mul_assoc, ← mul_assoc, h.left_mul]
    · rw [mul_assoc, e₃, mul_assoc (T : A), ← mul_assoc w, h.right_mul]
  obtain ⟨r, hr, hrw, -⟩ := h₁.exists_joinedIn
  obtain ⟨s, hs, hsv, -⟩ := h.symm.exists_joinedIn
  rw [e₃] at hrw
  have hB := joinedIn_isUnit_mul (joinedIn_isUnit_mul hs hr) (.refl T.isUnit)
  rw [mul_one, one_mul] at hB
  have he : w * v * (w * v) = w * v := by rw [← mul_assoc, h.right_mul]
  have hBe : s * r * T * (w * v) = w * v := by
    rw [← mul_assoc, mul_assoc (s * r : A), mul_assoc (s : A), hrw, mul_assoc, h.left_mul, hsv]
  generalize (s * r * T : A) = B at hB hBe
  generalize w * v = e at he hBe ⊢
  have he' : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have hN : -(e * B * (1 - e)) * -(e * B * (1 - e)) = 0 := by
    rw [neg_mul_neg, mul_assoc, ← mul_assoc (1 - e), ← mul_assoc (1 - e), he', zero_mul, zero_mul,
      mul_zero]
  have hC : B * (1 + -(e * B * (1 - e))) = B - e * B * (1 - e) := by
    rw [mul_add, mul_one, mul_neg, ← sub_eq_add_neg, ← mul_assoc, ← mul_assoc, hBe]
  have := joinedIn_isUnit_mul hB (joinedIn_one_add hN)
  rw [mul_one, hC] at this
  refine ⟨B - e * B * (1 - e) - 1, by rwa [add_sub_cancel], ?_, ?_⟩
  · rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, he, mul_sub (e * B), mul_one, mul_one,
      sub_sub_cancel, mul_assoc, hBe, he, sub_self]
  · rw [sub_mul, sub_mul, mul_assoc _ (1 - e), he', mul_zero, sub_zero, hBe, one_mul, sub_self]

end FurtherNotions
