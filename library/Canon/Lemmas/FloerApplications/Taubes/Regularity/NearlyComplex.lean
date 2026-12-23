/-
Nearly complex planes in a normed space.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Nearly complex planes

Let `V` be a complex line for the linear complex structure `S`, and let `A₁` and `A₂` be planes near
it that are nearly complex for structures near `S`.  Then the difference of the two planes satisfies
a linear equation modulo `V`, with small errors.

## Main results

* `FarFloer.Taubes.norm_apply_le_of_nearlyComplex`: the equation.
-/

open Complex

namespace FarFloer.Taubes

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem norm_apply_le_mul (m : ℂ →L[ℝ] W) (c : ℂ) : ‖m c‖ ≤ ‖c‖ * (‖m 1‖ + ‖m I‖) := by
  have h1 : m c = c.re • m 1 + c.im • m I := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [h1, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (abs_re_le_norm c) (norm_nonneg _)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (abs_im_le_norm c) (norm_nonneg _)

section Plane

variable {V A m : ℂ →L[ℝ] W} {S S₁ : W →L[ℝ] W} {ε s β M : ℝ} {c₁ : ℂ} (hM : 1 ≤ M) (hε : 0 ≤ ε)
  (hεM : ε * M ≤ 1 / 2) (hs : 0 < s) (hSM : ∀ w, ‖S w‖ ≤ M * ‖w‖) (hSV : S (V 1) = V I)
  (hV : ∀ c, s * ‖c‖ ≤ M * ‖V c‖) (hV1 : ‖V 1‖ ≤ M * s) (hA : ∀ c, ‖A c - V c‖ ≤ ε * s * ‖c‖)
  (hS₁ : ∀ w, ‖S₁ w - S w‖ ≤ ε * ‖w‖) (h₁ : ‖S₁ (A 1) - A c₁‖ ≤ β)

include hM hεM hs hV hA in
/-- Planes near `V` are immersed. -/
theorem mul_norm_le_of_near (c : ℂ) : s * ‖c‖ ≤ 2 * M * ‖A c‖ := by
  have h1 : ‖V c‖ ≤ ‖A c‖ + ‖A c - V c‖ := by
    have h2 := norm_sub_le (A c) (A c - V c)
    rwa [sub_sub_cancel] at h2
  have h2 := (hV c).trans (mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right (hA c) _))
    (zero_le_one.trans hM))
  have h3 := mul_le_mul_of_nonneg_right hεM (mul_nonneg hs.le (norm_nonneg c))
  linarith

include hM hε hεM hs hSM hSV hV hV1 hA hS₁ h₁

/-- If the plane of `A` is nearly complex then the number `c₁` is nearly `i`. -/
theorem norm_sub_I_le_of_near : s * ‖c₁ - I‖ ≤ 2 * M * β + 8 * M ^ 2 * ε * s := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have h0 : ‖A 1‖ ≤ 2 * M * s := by
    have h1 := norm_add_le (A 1 - V 1) (V 1)
    rw [sub_add_cancel] at h1
    have h2 := hA 1
    rw [norm_one, mul_one] at h2
    have h3 : ε ≤ M := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h3 hs.le]
  have h1 : A (c₁ - I) = -(S₁ (A 1) - A c₁) + ((S₁ (A 1) - S (A 1)) + (S (A 1 - V 1) -
      (A I - V I))) := by
    rw [map_sub, map_sub, hSV]
    abel
  have h2 : ‖S (A 1 - V 1)‖ ≤ M * (ε * s) :=
    (hSM _).trans (mul_le_mul_of_nonneg_left (by simpa using hA 1) hM0)
  have h3 : ‖A I - V I‖ ≤ ε * s := by simpa using hA I
  have h4 := (hS₁ (A 1)).trans (mul_le_mul_of_nonneg_left h0 hε)
  have h5 : ‖A (c₁ - I)‖ ≤ β + 4 * M * (ε * s) := by
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add (by rwa [norm_neg]) ?_)
    refine (norm_add_le _ _).trans ((add_le_add h4 ((norm_sub_le _ _).trans
      (add_le_add h2 h3))).trans ?_)
    linarith [mul_le_mul_of_nonneg_right hM (mul_nonneg hε hs.le)]
  refine (mul_norm_le_of_near hM hεM hs hV hA _).trans
    ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_)
  ring

theorem norm_apply_sub_I_le_of_near (hm : ‖m 1‖ + ‖m I‖ ≤ 2 * ε * s) :
    ‖m (c₁ - I)‖ ≤ 2 * β + 8 * M ^ 2 * ε * (‖m 1‖ + ‖m I‖) := by
  have hβ : 0 ≤ β := (norm_nonneg _).trans h₁
  set μ := ‖m 1‖ + ‖m I‖ with hμ
  have hμ0 : 0 ≤ μ := by positivity
  refine le_of_mul_le_mul_left ?_ hs
  have h0 := norm_sub_I_le_of_near hM hε hεM hs hSM hSV hV hV1 hA hS₁ h₁
  calc s * ‖m (c₁ - I)‖ ≤ s * (‖c₁ - I‖ * μ) :=
        mul_le_mul_of_nonneg_left (norm_apply_le_mul m _) hs.le
    _ = s * ‖c₁ - I‖ * μ := by ring
    _ ≤ (2 * M * β + 8 * M ^ 2 * ε * s) * μ := mul_le_mul_of_nonneg_right h0 hμ0
    _ ≤ s * (2 * β + 8 * M ^ 2 * ε * μ) := by
      have h1 : 2 * M * β * μ ≤ 2 * M * β * (2 * ε * s) :=
        mul_le_mul_of_nonneg_left hm (mul_nonneg (by linarith) hβ)
      have h2 := mul_le_mul_of_nonneg_right hεM (mul_nonneg hβ hs.le)
      linarith

theorem norm_apply_le_of_near (hm : ‖m 1‖ + ‖m I‖ ≤ 2 * ε * s) :
    ‖m c₁‖ ≤ 5 * M * (‖m 1‖ + ‖m I‖) + 2 * β ∧ s * ‖c₁‖ ≤ 5 * M * s + 2 * M * β := by
  have h0 := norm_apply_sub_I_le_of_near hM hε hεM hs hSM hSV hV hV1 hA hS₁ h₁ hm
  have h0' := norm_sub_I_le_of_near hM hε hεM hs hSM hSV hV hV1 hA hS₁ h₁
  have h1 (x : ℝ) (hx : 0 ≤ x) : 8 * M ^ 2 * ε * x + x ≤ 5 * M * x := by
    have h2 := mul_le_mul_of_nonneg_right hεM (mul_nonneg (zero_le_one.trans hM) hx)
    have h3 := mul_le_mul_of_nonneg_right hM hx
    linarith
  constructor
  · have h2 := norm_add_le (m (c₁ - I)) (m I)
    rw [← map_add, sub_add_cancel] at h2
    have h3 := h1 (‖m 1‖ + ‖m I‖) (by positivity)
    linarith [norm_nonneg (m 1)]
  · have h2 := norm_add_le (c₁ - I) I
    rw [sub_add_cancel, norm_I] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hs.le
    linarith [h1 s hs.le]

end Plane

/-- **Nearly complex planes.**  The map `V` is complex linear for the structure `S`.  The maps `A₁`
and `A₂` are near it, and their images are nearly complex for the structures `S₁` and `S₂`.  If `m`
is nearly their difference and `Q` that of the structures on `A₂ 1`, then `S (m 1) - m I + Q` is
small, up to vectors in the image of `V`. -/
theorem norm_apply_le_of_nearlyComplex {V A₁ A₂ m : ℂ →L[ℝ] W} {S S₁ S₂ : W →L[ℝ] W}
    {L : W →L[ℝ] ℂ} {Q : W} {ε s n q e β M : ℝ} {c₁ c₂ : ℂ} (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hεM : ε * M ≤ 1 / 2) (hs : 0 < s) (hn : 0 ≤ n) (hn1 : n ≤ 1)
    (hL : ∀ c, L (V c) = 0) (hLM : ∀ w, ‖L w‖ ≤ M * ‖w‖) (hSM : ∀ w, ‖S w‖ ≤ M * ‖w‖)
    (hSV : S (V 1) = V I) (hV : ∀ c, s * ‖c‖ ≤ M * ‖V c‖) (hV1 : ‖V 1‖ ≤ M * s)
    (hA₁ : ∀ c, ‖A₁ c - V c‖ ≤ ε * s * ‖c‖) (hA₂ : ∀ c, ‖A₂ c - V c‖ ≤ ε * s * ‖c‖)
    (hm : ‖m 1‖ + ‖m I‖ ≤ 2 * ε * s)
    (hA : ∀ c, ‖A₂ c - A₁ c - m c‖ ≤ ε * (n * s * ‖c‖ + ‖m c‖))
    (hS₁ : ∀ w, ‖S₁ w - S w‖ ≤ ε * ‖w‖)
    (hS : ‖S₂ (A₂ 1) - S₁ (A₂ 1) - Q‖ ≤ e) (hQ : ‖Q‖ ≤ q) (h₁ : ‖S₁ (A₁ 1) - A₁ c₁‖ ≤ β)
    (h₂ : ‖S₂ (A₂ 1) - A₂ c₂‖ ≤ β) :
    ‖L (S (m 1) - m I + Q)‖ ≤ 40 * M ^ 3 * (ε * (n * s + ‖m 1‖ + ‖m I‖ + q) + e + β) := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have hβ : 0 ≤ β := (norm_nonneg _).trans h₁
  have he : 0 ≤ e := (norm_nonneg _).trans hS
  have hq : 0 ≤ q := (norm_nonneg _).trans hQ
  have k4 := norm_apply_sub_I_le_of_near hM hε hεM hs hSM hSV hV hV1 hA₁ hS₁ h₁ hm
  obtain ⟨k5, k5'⟩ := norm_apply_le_of_near hM hε hεM hs hSM hSV hV hV1 hA₁ hS₁ h₁ hm
  set μ := ‖m 1‖ + ‖m I‖ with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hm1 : ‖m 1‖ ≤ μ := by simp [hμ]
  have hmI : ‖m I‖ ≤ μ := by simp [hμ]
  have hns : 0 ≤ n * s := mul_nonneg hn hs.le
  set ν := ε * (n * s + μ) with hν
  have hν0 : 0 ≤ ν := by positivity
  have k6 : ‖A₂ c₁ - A₁ c₁ - m c₁‖ ≤ 5 * M * ν + 2 * β := by
    have h2 : n * s * ‖c₁‖ ≤ n * (5 * M * s + 2 * M * β) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left k5' hn
    have h4 : ε * (n * (5 * M * s + 2 * M * β) + (5 * M * μ + 2 * β)) =
        5 * M * ν + (2 * (ε * M * n) + 2 * ε) * β := by rw [hν]; ring
    refine (hA c₁).trans ((mul_le_mul_of_nonneg_left (add_le_add h2 k5) hε).trans (h4.trans_le ?_))
    have h5 : ε * M * n ≤ 1 / 2 * 1 := mul_le_mul hεM hn1 hn (by norm_num)
    have h6 : ε * 1 ≤ ε * M := mul_le_mul_of_nonneg_left hM hε
    linarith [mul_le_mul_of_nonneg_right (show 2 * (ε * M * n) + 2 * ε ≤ 2 by linarith) hβ]
  -- the difference of the structures
  set D := S₂ (A₂ 1) - S₁ (A₁ 1) with hD
  have k7 : ‖D - (S (m 1) + Q)‖ ≤ e + 3 * M * ν := by
    have h1 : D - (S (m 1) + Q) = (S₂ (A₂ 1) - S₁ (A₂ 1) - Q) + ((S₁ (A₂ 1 - A₁ 1 - m 1)) +
        (S₁ (m 1) - S (m 1))) := by
      rw [map_sub, map_sub, hD]
      abel
    have h2 : ‖A₂ 1 - A₁ 1 - m 1‖ ≤ ν := by
      refine (hA 1).trans (mul_le_mul_of_nonneg_left ?_ hε)
      rw [norm_one, mul_one]
      linarith
    have h3 : ‖S₁ (A₂ 1 - A₁ 1 - m 1)‖ ≤ 2 * M * ν := by
      have h4 := norm_add_le (S₁ (A₂ 1 - A₁ 1 - m 1) - S (A₂ 1 - A₁ 1 - m 1))
        (S (A₂ 1 - A₁ 1 - m 1))
      rw [sub_add_cancel] at h4
      have h5 := mul_le_mul_of_nonneg_left h2 hM0.le
      have h6 := mul_le_mul_of_nonneg_left h2 hε
      have h7 : ε * ν ≤ M * ν := mul_le_mul_of_nonneg_right (by nlinarith) hν0
      linarith [hS₁ (A₂ 1 - A₁ 1 - m 1), hSM (A₂ 1 - A₁ 1 - m 1)]
    have h4 : ‖S₁ (m 1) - S (m 1)‖ ≤ ν := (hS₁ _).trans (mul_le_mul_of_nonneg_left
      (hm1.trans (le_add_of_nonneg_left hns)) hε)
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add hS ((norm_add_le _ _).trans
      ((add_le_add h3 h4).trans ?_)))
    linarith [mul_le_mul_of_nonneg_right hM hν0]
  have k8 : ‖D‖ ≤ e + 3 * M * ν + (M * μ + q) := by
    have h1 := norm_add_le (D - (S (m 1) + Q)) (S (m 1) + Q)
    rw [sub_add_cancel] at h1
    have h2 := (norm_add_le (S (m 1)) Q).trans (add_le_add ((hSM _).trans
      (mul_le_mul_of_nonneg_left hm1 hM0.le)) hQ)
    linarith
  -- the difference of the numbers
  have k9 : A₂ (c₂ - c₁) = D - (A₂ c₁ - A₁ c₁) - (S₂ (A₂ 1) - A₂ c₂) + (S₁ (A₁ 1) - A₁ c₁) := by
    rw [map_sub, hD]
    abel
  have k10 : ‖A₂ c₁ - A₁ c₁‖ ≤ 5 * M * μ + 5 * M * ν + 4 * β := by
    have h1 := norm_add_le (A₂ c₁ - A₁ c₁ - m c₁) (m c₁)
    rw [sub_add_cancel] at h1
    linarith
  have k11 : ‖A₂ (c₂ - c₁)‖ ≤ e + 8 * M * ν + 6 * β + (q + 6 * M * μ) := by
    rw [k9]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add k8 k10)) h₂)) h₁).trans ?_)
    linarith
  have k12 : ‖A₂ (c₂ - c₁) - V (c₂ - c₁)‖ ≤
      e + 8 * M * ν + 6 * β + (2 * M * (ε * q) + 12 * M ^ 2 * (ε * μ)) := by
    have h1 := mul_le_mul_of_nonneg_left (mul_norm_le_of_near hM hεM hs hV hA₂ (c₂ - c₁)) hε
    have h2 := mul_le_mul_of_nonneg_left k11 (show 0 ≤ 2 * (ε * M) by positivity)
    have h3 : 2 * (ε * M) * (e + 8 * M * ν + 6 * β) ≤ 1 * (e + 8 * M * ν + 6 * β) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine (hA₂ _).trans ?_
    linarith
  -- the equation
  have k13 : S (m 1) - m I + Q = (A₂ (c₂ - c₁) - V (c₂ - c₁)) + V (c₂ - c₁) + (m (c₁ - I) +
      (A₂ c₁ - A₁ c₁ - m c₁) + (S₂ (A₂ 1) - A₂ c₂) - (S₁ (A₁ 1) - A₁ c₁) -
        (D - (S (m 1) + Q))) := by
    rw [sub_add_cancel, k9, map_sub m]
    abel
  have k14 : ‖m (c₁ - I) + (A₂ c₁ - A₁ c₁ - m c₁) + (S₂ (A₂ 1) - A₂ c₂) - (S₁ (A₁ 1) - A₁ c₁) -
      (D - (S (m 1) + Q))‖ ≤ 6 * β + 8 * M ^ 2 * (ε * μ) + 8 * M * ν + e := by
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add k4 k6)) h₂)) h₁))
        k7).trans ?_)
    linarith
  rw [k13, map_add, map_add, hL, add_zero]
  refine (norm_add_le _ _).trans ((add_le_add ((hLM _).trans (mul_le_mul_of_nonneg_left k12 hM0.le))
    ((hLM _).trans (mul_le_mul_of_nonneg_left k14 hM0.le))).trans ?_)
  have h1 : ε * μ ≤ ν := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hns) hε
  have h2 : ε * (n * s + ‖m 1‖ + ‖m I‖ + q) = ν + ε * q := by rw [hν, hμ]; ring
  rw [h2]
  have h3 : M ≤ M ^ 3 := le_self_pow₀ hM (by norm_num)
  have h4 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  have h5 : 0 ≤ ε * q := by positivity
  have h6 : M ^ 3 * (ε * μ) ≤ M ^ 3 * ν := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h7 : 0 ≤ M ^ 3 := by positivity
  linarith [mul_le_mul_of_nonneg_right h3 hβ, mul_le_mul_of_nonneg_right h3 he,
    mul_le_mul_of_nonneg_right h4 hν0, mul_le_mul_of_nonneg_right h4 h5, mul_nonneg h7 hβ,
    mul_nonneg h7 he, mul_nonneg h7 hν0, mul_nonneg h7 h5]

end FarFloer.Taubes
