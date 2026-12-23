/-
Contents at parameters of the classical families.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Families
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Exponents

/-!
# Contents for the orthogonal and the symplectic families

For `r = ± q ^ m` and `d - 1 = ± [m]`, with one sign, the step back along the content `c` is the
content `-m - c`, also at `q = ±1`. When `q` is `1`, `-1` or not of finite order, different
integers have different contents.

* `TubaWenzl.Param.content_neg_natCast`: the content of `-m`.
* `TubaWenzl.Param.conj_content_of_family`: the step back along a content.
* `TubaWenzl.Param.content_injective`: contents are different.
-/

namespace TubaWenzl

open Finset

universe u

namespace Param

variable {k : Type u} [Field k] (P : Param k)

/-- The content of a negative integer as a quantum integer. -/
theorem content_neg_natCast (m : ℕ) :
    P.content (-(m : ℤ)) = -((P.q : k)⁻¹ ^ m * qInt P.q m) := by
  induction m with
  | zero => simp [qInt, P.content_zero]
  | succ m ih =>
    rw [Nat.cast_succ, neg_add, ← sub_eq_add_neg, P.content_sub_one, ih, qInt, below, ← inv_pow]
    have e : (P.q : k)⁻¹ ^ m * (P.q : k) ^ m = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ P.q.ne_zero, one_pow]
    linear_combination (P.q : k)⁻¹ * e

/-- For `r = ε q ^ m` and `d - 1 = ε [m]` the step back along a content is a content. -/
theorem conj_content_of_family {m : ℕ} {ε : k} (hε : ε * ε = 1)
    (hr : (P.r : k) = ε * (P.q : k) ^ m) (hd : P.d - 1 = ε * qInt P.q m) (c : ℤ) :
    P.conj (P.content c) = P.content (-(m : ℤ) - c) := by
  induction c using Int.induction_on with
  | zero =>
    have he : (P.r : k)⁻¹ = ε * (P.q : k)⁻¹ ^ m := by
      rw [hr, mul_inv, inv_pow, ← eq_inv_of_mul_eq_one_left hε]
    rw [P.content_zero, sub_zero, P.content_neg_natCast, conj, he, hd]
    linear_combination (-((P.q : k)⁻¹ ^ m * qInt P.q m)) * hε
  | succ n ih =>
    rw [P.content_add_one, P.conj_right (P.scale_content_ne_zero _), ih, ← P.content_sub_one]
    congr 1
    ring
  | pred n ih =>
    rw [P.content_sub_one, P.conj_below (P.scale_content_ne_zero _), ih, ← P.content_add_one]
    congr 1
    ring

/-- For `q = 1`, `q = -1` or `q` not of finite order contents are different. -/
theorem content_injective [CharZero k]
    (hq : P.q = 1 ∨ P.q = -1 ∨ ¬IsOfFinOrder (P.q : k)) : Function.Injective P.content := by
  intro a b h
  by_cases hη : P.eta = 0
  · rw [P.content_of_eta_eq_zero hη, P.content_of_eta_eq_zero hη] at h
    exact Int.cast_injective (mul_right_cancel₀ P.q.ne_zero h)
  · have hfin : ¬IsOfFinOrder (P.q : k) := by
      rcases hq with e | e | e
      · exact absurd (by simp [eta, e]) hη
      · exact absurd (by simp [eta, e]) hη
      · exact e
    by_contra hab
    have e := congrArg P.scale h
    rw [P.scale_content, P.scale_content] at e
    have h1 : (P.q : k) ^ (2 * (a - b)) = 1 := by
      rw [mul_sub, zpow_sub₀ P.q.ne_zero, e, div_self (zpow_ne_zero _ P.q.ne_zero)]
    have h2 : (P.q : k) ^ (2 * (a - b)).natAbs = 1 := by
      rcases Int.natAbs_eq (2 * (a - b)) with e' | e' <;> rw [e'] at h1
      · rwa [zpow_natCast] at h1
      · rwa [zpow_neg, zpow_natCast, inv_eq_one] at h1
    exact hfin (isOfFinOrder_iff_pow_eq_one.2 ⟨_, by omega, h2⟩)

/-- The numerator of a gain vanishes at a node whose step back is the box below, with
`r (1 + η a) = -q`. -/
theorem num_eq_zero_of_below {a : k} (ha : P.scale a ≠ 0)
    (hc : P.conj a = P.below a) (h : (P.r : k) * P.scale a = -(P.q : k)) :
    (P.r : k) * P.loopDen a + P.scale a = 0 := by
  have hq := mul_inv_cancel₀ P.q.ne_zero
  have e1 : a - P.below a = (P.q : k)⁻¹ * P.scale a := by
    have := P.q.ne_zero
    simp only [below, scale, eta]
    field_simp
    ring
  have e2 : P.loopDen a = (a - P.conj a) * P.scale a := by
    rw [P.sub_conj ha, div_mul_cancel₀ _ ha]
  rw [e2, hc, e1]
  linear_combination (P.scale a * (P.q : k)⁻¹) * h - P.scale a * hq

end Param

end TubaWenzl
