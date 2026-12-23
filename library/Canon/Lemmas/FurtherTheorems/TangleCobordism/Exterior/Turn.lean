/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Tangle.Diagram
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Turning a half-plane about its edge

The map `FurtherTheorems.TangleCobordism.turn` bends the vertical lines of the half-plane `x > 0`: it
turns the part below the height `-1/2` over to the half-plane `x < 0`, by `x ↦ -x`, and the part
above the height `1/2` upside down.  In between the lines make a half-turn.  The map is smooth and
injective on the half-plane, and reverses the orientation of the plane.

## Main definitions

* `FurtherTheorems.TangleCobordism.turnSign`: a smooth function that rises from `-1` to `1`.
* `FurtherTheorems.TangleCobordism.turn`: the map of the plane.
-/

open scoped ContDiff

namespace FurtherTheorems.TangleCobordism

open TangleB (det2)

/-- A smooth, odd function that is `-1` up to `-1/2` and `1` from `1/2` on. -/
noncomputable def turnSign (u : ℝ) : ℝ := 2 * Real.smoothTransition (1 / 2 + u) - 1

theorem contDiff_turnSign : ContDiff ℝ ∞ turnSign :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))).sub contDiff_const

theorem turnSign_of_le {u : ℝ} (h : u ≤ -1 / 2) : turnSign u = -1 := by
  rw [turnSign, Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem turnSign_of_ge {u : ℝ} (h : 1 / 2 ≤ u) : turnSign u = 1 := by
  rw [turnSign, Real.smoothTransition.one_of_one_le
      (sub_le_iff_le_add'.1 (le_trans (by norm_num) h))]
  norm_num

theorem turnSign_neg (u : ℝ) : turnSign (-u) = -turnSign u := by
  have h := Real.smoothTransition_one_sub (1 / 2 + u)
  rw [turnSign, turnSign, show 1 / 2 + -u = 1 - (1 / 2 + u) by ring, h]
  ring

theorem monotone_turnSign : Monotone turnSign := fun u v h => by
  have := Real.smoothTransition.monotone (add_le_add_right h (1 / 2))
  rw [turnSign, turnSign]
  exact sub_le_sub (mul_le_mul_of_nonneg_left this zero_le_two) (by norm_num)

theorem turnSign_pos {u : ℝ} (h : 0 < u) : 0 < turnSign u := by
  have := Real.half_lt_smoothTransition (x := 1 / 2 + u) (lt_add_of_pos_right _ h)
  rw [turnSign]
  linarith

theorem turnSign_neg_of_neg {u : ℝ} (h : u < 0) : turnSign u < 0 := by
  have := turnSign_pos (neg_pos.2 h)
  rw [turnSign_neg] at this
  linarith

@[simp] theorem turnSign_zero : turnSign 0 = 0 := by
  have := turnSign_neg 0
  rw [neg_zero] at this
  exact self_eq_neg.1 this

theorem turnSign_le_one (u : ℝ) : turnSign u ≤ 1 := by
  have := Real.smoothTransition.le_one (1 / 2 + u)
  rw [turnSign]
  linarith

theorem neg_one_le_turnSign (u : ℝ) : -1 ≤ turnSign u := by
  have := Real.smoothTransition.nonneg (1 / 2 + u)
  rw [turnSign]
  linarith

theorem hasDerivAt_turnSign (u : ℝ) : HasDerivAt turnSign (deriv turnSign u) u :=
  (contDiff_turnSign.differentiable (by simp)).differentiableAt.hasDerivAt

theorem deriv_turnSign_nonneg (u : ℝ) : 0 ≤ deriv turnSign u := monotone_turnSign.deriv_nonneg

theorem deriv_turnSign_zero : deriv turnSign 0 = 4 := by
  have h1 : HasDerivAt (fun u : ℝ => 1 / 2 + u) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (1 / 2)
  have h2 : HasDerivAt Real.smoothTransition 2 (1 / 2 + 0) := by
    simpa using Real.smoothTransition_hasDerivAt_half
  have h3 := ((h2.comp (0 : ℝ) h1).const_mul 2).sub_const 1
  exact h3.deriv.trans (by norm_num)

/-- The half-turn of the half-plane `x > 0`: below the height `-1/2` it is `x ↦ -x`, and above the
height `1/2` it turns the vertical lines upside down. -/
noncomputable def turn (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * turnSign p.2, p.1 * (1 - turnSign p.2 ^ 2) - p.2 * turnSign p.2)

theorem contDiff_turn : ContDiff ℝ ∞ turn := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => turnSign p.2 := contDiff_turnSign.comp contDiff_snd
  exact (contDiff_fst.mul h).prodMk
    ((contDiff_fst.mul (contDiff_const.sub (h.pow 2))).sub (contDiff_snd.mul h))

theorem turn_of_le {p : ℝ × ℝ} (h : p.2 ≤ -1 / 2) : turn p = (-p.1, p.2) := by
  rw [turn, turnSign_of_le h]
  ext <;> simp

theorem turn_of_ge {p : ℝ × ℝ} (h : 1 / 2 ≤ p.2) : turn p = (p.1, -p.2) := by
  rw [turn, turnSign_of_ge h]
  ext <;> simp

/-- Different points of the half-plane are moved to different points. -/
theorem injOn_turn : Set.InjOn turn {p | 0 < p.1} := by
  have key : ∀ p q : ℝ × ℝ, 0 < p.1 → 0 < q.1 → p.2 < q.2 → turn p ≠ turn q := by
    rintro ⟨x, u⟩ ⟨y, v⟩ (hx : 0 < x) (hy : 0 < y) (huv : u < v) he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    simp only [turn] at h1 h2
    have hm := monotone_turnSign huv.le
    set a := turnSign u with ha
    set b := turnSign v with hb
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · have ha0 : a < 0 := turnSign_neg_of_neg (huv.trans hv)
      have hb0 : b < 0 := turnSign_neg_of_neg hv
      -- both points lie on the left
      have h3 : x ≤ y := by nlinarith
      have h4 : x * (1 - a ^ 2) ≤ y * (1 - b ^ 2) := by
        have := turnSign_le_one u
        have := neg_one_le_turnSign u
        have : b ^ 2 ≤ a ^ 2 := by nlinarith
        have : a ^ 2 ≤ 1 := by nlinarith
        nlinarith
      nlinarith
    · have ha0 : a < 0 := turnSign_neg_of_neg huv
      rw [hb, turnSign_zero] at h1
      nlinarith
    · have hb0 : 0 < b := turnSign_pos hv
      have ha0 : 0 < a := by
        by_contra hc
        nlinarith
      have hu : 0 < u := by
        by_contra hc
        rcases (not_lt.1 hc).eq_or_lt with rfl | hc
        · rw [ha, turnSign_zero] at ha0
          exact lt_irrefl _ ha0
        · exact absurd (turnSign_neg_of_neg hc) (not_lt.2 ha0.le)
      have h3 : y ≤ x := by nlinarith
      have h4 : y * (1 - b ^ 2) ≤ x * (1 - a ^ 2) := by
        have := turnSign_le_one v
        have := turnSign_le_one u
        have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha0.le hm _
        have : b ^ 2 ≤ 1 := by nlinarith
        nlinarith
      nlinarith
  intro p hp q hq he
  rcases lt_trichotomy p.2 q.2 with h | h | h
  · exact absurd he (key p q hp hq h)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    simp only [turn, h] at h1 h2
    refine Prod.ext ?_ h
    rcases eq_or_ne (turnSign q.2) 0 with h0 | h0
    · rw [h0] at h2
      linarith
    · exact mul_right_cancel₀ h0 h1
  · exact absurd he.symm (key q p hq hp h)

/-- A linear map of the plane multiplies all areas by one number. -/
theorem det2_map (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (v w : ℝ × ℝ) :
    det2 (A v) (A w) = det2 (A (1, 0)) (A (0, 1)) * det2 v w := by
  have h : ∀ v : ℝ × ℝ, A v = v.1 • A (1, 0) + v.2 • A (0, 1) := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [h v, h w]
  simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The half-turn reverses the orientation of the plane. -/
theorem det2_fderiv_turn_neg {p : ℝ × ℝ} (hp : 0 < p.1) :
    det2 (fderiv ℝ turn p (1, 0)) (fderiv ℝ turn p (0, 1)) < 0 := by
  obtain ⟨x, u⟩ := p
  have hd : HasFDerivAt turn (fderiv ℝ turn (x, u)) (x, u) :=
    (contDiff_turn.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => turn (s, u)) (fderiv ℝ turn (x, u) (1, 0)) x :=
    hd.comp_hasDerivAt (f := fun s : ℝ => (s, u)) x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x u))
  have h2 : HasDerivAt (fun s : ℝ => turn (x, s)) (fderiv ℝ turn (x, u) (0, 1)) u :=
    hd.comp_hasDerivAt (f := fun s : ℝ => (x, s)) u
      ((hasDerivAt_const u x).prodMk (hasDerivAt_id u))
  have e1 : fderiv ℝ turn (x, u) (1, 0) = (turnSign u, 1 - turnSign u ^ 2) := by
    refine h1.unique (HasDerivAt.prodMk ?_ ?_)
    · simpa using (hasDerivAt_id x).mul_const (turnSign u)
    · simpa using ((hasDerivAt_id x).mul_const (1 - turnSign u ^ 2)).sub_const (u * turnSign u)
  have hs := hasDerivAt_turnSign u
  have e2 : fderiv ℝ turn (x, u) (0, 1) = (x * deriv turnSign u,
      x * -(2 * turnSign u * deriv turnSign u) - (turnSign u + u * deriv turnSign u)) := by
    refine h2.unique (HasDerivAt.prodMk (hs.const_mul x) ?_)
    refine HasDerivAt.sub ?_ ?_
    · simpa using ((hs.pow 2).const_sub 1).const_mul x
    · have h := (hasDerivAt_id' u).mul hs
      rwa [one_mul] at h
  have h0 := deriv_turnSign_nonneg u
  have hp : 0 < x := hp
  rw [e1, e2]
  simp only [det2]
  rcases eq_or_ne u 0 with rfl | hu
  · rw [turnSign_zero, deriv_turnSign_zero]
    linarith
  · have h4 : 0 < u * turnSign u := by
      rcases hu.lt_or_gt with h | h
      · exact mul_pos_of_neg_of_neg h (turnSign_neg_of_neg h)
      · exact mul_pos h (turnSign_pos h)
    have h3 : 0 < turnSign u ^ 2 := sq_pos_iff.2 (right_ne_zero_of_mul h4.ne')
    nlinarith [mul_nonneg h4.le h0, mul_nonneg (mul_nonneg hp.le h0) h3.le, mul_nonneg hp.le h0]

end FurtherTheorems.TangleCobordism
