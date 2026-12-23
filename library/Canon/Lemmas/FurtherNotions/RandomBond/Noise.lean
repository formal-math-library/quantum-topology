import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic

/-!
# Reverse hypercontractivity of noise

Independent binary digits are read through independent noise. The conditional mean of `f ^ C` given
what is read, for a positive function `f` of the digits, has a mean logarithm that is at least the
logarithm of the mean of `f`, times `C`. The exponent `C` depends on the noise, but not on the
number of digits or on `f`.

See more: Mossel, Oleszkiewicz and Sen, *On reverse hypercontractivity*.

## Main result

* `FurtherNotions.RandomBond.exists_log_sum_noise_le`: the inequality.
-/

namespace FurtherNotions.RandomBond

open Real

/-- The relative entropy of two laws on two points is at least a multiple of the square of their
difference. -/
theorem entropy_ge {a b v t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hv : 0 < v)
    (hv1 : v ≤ 1) (ht : 0 < t) (h : a * t + b * v = 1) :
    b * (1 - v) ^ 2 / 4 ≤ b * v * log v + a * t * log t := by
  have key : ∀ x : ℝ, 0 < x → 2 * (x - √x) ≤ x * log x := fun x hx => by
    have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (sqrt_pos.2 hx)) hx.le
    rw [mul_sub, mul_one, ← div_eq_mul_inv, div_sqrt, log_sqrt hx.le] at h
    linarith
  have h1 := mul_le_mul_of_nonneg_left (key v hv) hb
  have h2 := mul_le_mul_of_nonneg_left (key t ht) ha
  have h3 : (1 - v) ^ 2 / 4 ≤ (1 - √v) ^ 2 := by
    have hr : √v ≤ 1 := sqrt_le_one.2 hv1
    have h0 : (0 : ℝ) ≤ 4 - (1 + √v) ^ 2 := by nlinarith [sqrt_nonneg v]
    nlinarith [mul_nonneg (sq_nonneg (1 - √v)) h0, sq_sqrt hv.le]
  nlinarith [mul_le_mul_of_nonneg_left h3 hb, mul_nonneg ha (sq_nonneg (1 - √t)), sq_sqrt ht.le,
    sq_sqrt hv.le]

/-- The inequality for one digit, whose function takes its larger value `x` with the conditional
probabilities `k`. -/
theorem log_two_points_le {β : Type*} [Fintype β] {l k : β → ℝ} {κ x y : ℝ} (hl : ∀ b, 0 ≤ l b)
    (hl1 : ∑ b, l b = 1) (hκ : 0 < κ) (hk : ∀ b, κ ≤ k b) (hk1 : ∀ b, k b ≤ 1) (hy : 0 < y)
    (hxy : y ≤ x) :
    4 * (1 + κ⁻¹) * log ((∑ b, l b * k b) * x + (∑ b, l b * (1 - k b)) * y) ≤
      ∑ b, l b * log (k b * x ^ (4 * (1 + κ⁻¹)) + (1 - k b) * y ^ (4 * (1 + κ⁻¹))) := by
  set C := 4 * (1 + κ⁻¹) with hC
  set a := ∑ b, l b * k b with ha
  set r := ∑ b, l b * (1 - k b) with hr
  have har : a + r = 1 := by simp [ha, hr, mul_sub, hl1]
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun b _ => mul_nonneg (hl b) (hκ.le.trans (hk b))
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun b _ => mul_nonneg (hl b) (sub_nonneg.2 (hk1 b))
  have hx : 0 < x := hy.trans_le hxy
  set z := a * x + r * y with hz
  have hyz : y ≤ z := by nlinarith [mul_nonneg ha0 (sub_nonneg.2 hxy)]
  have hz0 : 0 < z := hy.trans_le hyz
  set v := y / z with hv
  have hv0 : 0 < v := div_pos hy hz0
  have ht : a * (x / z) + r * v = 1 := by rw [hv]; field_simp; exact hz.symm
  have hterm : ∀ b, (1 - k b) * (v * (C * log y - log v) - v * (C * log x) - (1 - v) -
      (1 - v) ^ 2 * κ⁻¹) + C * log x ≤ log (k b * x ^ C + (1 - k b) * y ^ C) := fun b => by
    have hkb : 0 < k b := hκ.trans_le (hk b)
    have hkb1 := sub_nonneg.2 (hk1 b)
    have hp : 0 < 1 - (1 - k b) * v := by nlinarith [(div_le_one hz0).2 hyz]
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 (x := y ^ C / v)
      (y := k b * x ^ C / (1 - (1 - k b) * v)) (div_pos (rpow_pos_of_pos hy C) hv0)
      (div_pos (mul_pos hkb (rpow_pos_of_pos hx C)) hp) (mul_nonneg hkb1 hv0.le) hp.le (by ring)
    simp only [smul_eq_mul] at hc
    have e1 : (1 - k b) * v * (y ^ C / v) + (1 - (1 - k b) * v) *
        (k b * x ^ C / (1 - (1 - k b) * v)) = k b * x ^ C + (1 - k b) * y ^ C := by
      field_simp
      ring
    have e2 : log (k b * x ^ C / (1 - (1 - k b) * v)) =
        C * log x - log ((1 - (1 - k b) * v) / k b) := by
      rw [log_div (by positivity) hp.ne', log_mul hkb.ne' (by positivity), log_rpow hx,
        log_div hp.ne' hkb.ne']
      ring
    rw [e1, e2, log_div (by positivity) hv0.ne', log_rpow hy] at hc
    refine le_trans ?_ hc
    have e3 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hkb)) hp.le
    have e4 : (1 - (1 - k b) * v) * ((1 - (1 - k b) * v) / k b - 1) =
        (1 - k b) * (1 - v) + (1 - k b) * ((1 - v) ^ 2 * ((1 - k b) * (k b)⁻¹)) := by
      field_simp
      ring
    have e5 : (1 - k b) * (k b)⁻¹ ≤ κ⁻¹ :=
      (mul_le_of_le_one_left (inv_nonneg.2 hkb.le) (by linarith)).trans (inv_anti₀ hκ (hk b))
    have e6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e5 (sq_nonneg (1 - v))) hkb1
    linarith
  refine le_trans ?_ (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hterm b) (hl b))
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc (l _), ← Finset.sum_mul, hl1, one_mul]
  rw [← hr]
  have h1 := mul_le_mul_of_nonneg_left (entropy_ge ha0 hr0 har hv0 ((div_le_one hz0).2 hyz)
    (div_pos hx hz0) ht) (by positivity : 0 ≤ C)
  have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hv0) (mul_nonneg hr0 hv0.le)
  rw [eq_sub_of_add_eq ht, hC] at h1
  have hlogy : log y = log v + log z := by rw [hv, log_div hy.ne' hz0.ne']; ring
  have hlogx : log x = log (x / z) + log z := by rw [log_div hx.ne' hz0.ne']; ring
  rw [hlogy, hlogx, hC]
  linarith

/-- The logarithm of a positive combination keeps a lower bound on the mean logarithms. -/
theorem log_sum_mul_le {α γ : Type*} [Fintype α] [Nonempty α] [Fintype γ] {p : γ → ℝ}
    (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1) {k A : α → ℝ} {U : α → γ → ℝ} (hk : ∀ a, 0 < k a)
    (hA : ∀ a, 0 < A a) (hU : ∀ a w, 0 < U a w) (h : ∀ a, log (A a) ≤ ∑ w, p w * log (U a w)) :
    log (∑ a, k a * A a) ≤ ∑ w, p w * log (∑ a, k a * U a w) := by
  set S := ∑ a, k a * A a with hS
  have hS0 : 0 < S := Finset.sum_pos (fun a _ => mul_pos (hk a) (hA a)) Finset.univ_nonempty
  have hkA : ∀ a, 0 ≤ k a * A a / S := fun a => (div_pos (mul_pos (hk a) (hA a)) hS0).le
  have hterm : ∀ w, log S + ∑ a, k a * A a / S * (log (U a w) - log (A a)) ≤
      log (∑ a, k a * U a w) := fun w => by
    have hpos : 0 < ∑ a, k a * U a w :=
      Finset.sum_pos (fun a _ => mul_pos (hk a) (hU a w)) Finset.univ_nonempty
    have hc := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
      (w := fun a => k a * A a / S) (p := fun a => U a w / A a) (fun a _ => hkA a)
      (by rw [← Finset.sum_div, ← hS, div_self hS0.ne']) fun a _ => div_pos (hU a w) (hA a)
    have e : ∑ a, (k a * A a / S) • (U a w / A a) = (∑ a, k a * U a w) / S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := (hA a).ne'
      rw [smul_eq_mul]
      field_simp
    rw [e, log_div hpos.ne' hS0.ne'] at hc
    simp only [smul_eq_mul, log_div (hU _ w).ne' (hA _).ne'] at hc
    linarith
  refine le_trans ?_ (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hterm w) (hp w))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => ?_)
  simp only [mul_left_comm (p _), ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hp1, one_mul]
  rw [← mul_sub]
  exact mul_nonneg (hkA a) (sub_nonneg.2 (h a))

/-- A sum over sequences is a sum over the first term and the rest. -/
theorem sum_cons {α : Type*} [Fintype α] {n : ℕ} (F : (Fin (n + 1) → α) → ℝ) :
    ∑ y, F y = ∑ a, ∑ y : Fin n → α, F (Fin.cons a y) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

/-- An inequality between a law `q` and the conditional laws `k` passes to sequences. -/
theorem log_sum_prod_le {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] {l : β → ℝ}
    {k : β → α → ℝ} {q : α → ℝ} {C : ℝ} (hl : ∀ b, 0 ≤ l b) (hl1 : ∑ b, l b = 1)
    (hk : ∀ b a, 0 < k b a) (hq : ∀ a, 0 < q a)
    (h : ∀ f : α → ℝ, (∀ a, 0 < f a) →
      C * log (∑ a, q a * f a) ≤ ∑ b, l b * log (∑ a, k b a * f a ^ C)) :
    ∀ (n : ℕ) (f : (Fin n → α) → ℝ), (∀ y, 0 < f y) →
      C * log (∑ y, (∏ i, q (y i)) * f y) ≤
        ∑ w : Fin n → β, (∏ i, l (w i)) * log (∑ y, (∏ i, k (w i) (y i)) * f y ^ C) := by
  intro n
  induction n with
  | zero =>
    intro f hf
    simp [log_rpow (hf _)]
  | succ n ih =>
    intro f hf
    have hl1' : ∑ w : Fin n → β, ∏ i, l (w i) = 1 := by
      rw [← Fintype.prod_sum fun _ => l]
      simp [hl1]
    have hA : ∀ a, 0 < ∑ y, (∏ i, q (y i)) * f (Fin.cons a y) := fun a =>
      Finset.sum_pos (fun y _ => mul_pos (Finset.prod_pos fun i _ => hq _) (hf _))
        Finset.univ_nonempty
    simp only [sum_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc,
      ← Finset.mul_sum]
    refine (h _ hA).trans (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hl b))
    refine log_sum_mul_le (fun w => Finset.prod_nonneg fun i _ => hl _) hl1' (hk b)
      (fun a => rpow_pos_of_pos (hA a) C) (fun a w => Finset.sum_pos (fun y _ => mul_pos
        (Finset.prod_pos fun i _ => hk _ _) (rpow_pos_of_pos (hf _) C)) Finset.univ_nonempty)
      fun a => ?_
    rw [log_rpow (hA a)]
    exact ih _ fun y => hf _

/-- **Reverse hypercontractivity.** Binary digits with the law `P` are read with errors of the law
`D`, so that `R` is the law of what is read. -/
theorem exists_log_sum_noise_le {P D R : ZMod 2 → ℝ} (hP : ∀ a, 0 < P a) (hD : ∀ a, 0 < D a)
    (hP1 : ∑ a, P a = 1) (hD1 : ∑ a, D a = 1) (hR : ∀ b, ∑ a, P a * D (b + a) = R b) :
    ∃ C > 0, ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ℝ), (∀ y, 0 < f y) →
      C * log (∑ y, (∏ i, P (y i)) * f y) ≤ ∑ w : Fin n → ZMod 2, (∏ i, R (w i)) *
        log (∑ y, (∏ i, P (y i) * D (w i + y i) / R (w i)) * f y ^ C) := by
  have hsum : ∀ (c : ZMod 2) (F : ZMod 2 → ℝ), ∑ a, F a = F c + F (c + 1) := fun c F => by
    rw [← Finset.sum_pair (by simp : c ≠ c + 1)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    revert c
    decide
  have hR0 : ∀ b, 0 < R b := fun b => by
    rw [← hR b]
    exact Finset.sum_pos (fun a _ => mul_pos (hP a) (hD _)) Finset.univ_nonempty
  have hD' : ∀ a, ∑ b, D (b + a) = 1 := fun a => (Equiv.sum_comp (Equiv.addRight a) D).trans hD1
  have hR1 : ∑ b, R b = 1 := by
    simp only [← hR]
    rw [Finset.sum_comm, ← hP1]
    simp only [← Finset.mul_sum, hD', mul_one]
  obtain ⟨m, hm⟩ := Finite.exists_min fun x : ZMod 2 × ZMod 2 => P x.2 * D (x.1 + x.2) / R x.1
  set κ := P m.2 * D (m.1 + m.2) / R m.1
  have hκ : 0 < κ := div_pos (mul_pos (hP _) (hD _)) (hR0 _)
  refine ⟨4 * (1 + κ⁻¹), by positivity, log_sum_prod_le (k := fun b a => P a * D (b + a) / R b)
    (fun b => (hR0 b).le) hR1 (fun b a => div_pos (mul_pos (hP a) (hD _)) (hR0 b)) hP
    fun f hf => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, f (c + 1) ≤ f c := by
    rcases le_total (f 0) (f 1) with h | h
    · exact ⟨1, h⟩
    · exact ⟨0, h⟩
  have hk1 : ∀ b, P (c + 1) * D (b + (c + 1)) / R b = 1 - P c * D (b + c) / R b := fun b => by
    have := hR b
    rw [hsum c] at this
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (hR0 b).ne']
    linarith
  have key := log_two_points_le (k := fun b => P c * D (b + c) / R b) (fun b => (hR0 b).le) hR1 hκ
    (fun b => hm (b, c)) (fun b => ?_) (hf (c + 1)) hc
  · simp only [← hk1, mul_div_cancel₀ _ (hR0 _).ne', ← Finset.mul_sum, hD', mul_one] at key
    simpa only [hsum c] using key
  · have := hm (b, c + 1)
    simp only [hk1] at this
    linarith

end FurtherNotions.RandomBond
