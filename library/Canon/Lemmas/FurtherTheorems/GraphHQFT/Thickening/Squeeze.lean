/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FieldTheoryResults.SurgeryHQFT.RibbonGraph

/-!
# Squeezing balls and ports

A ball in a normed space is scaled down by a map that moves only points near the ball.  On the line
such maps squeeze the places of the arcs on a base of a coupon towards their middles.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.ramp`: piecewise linear functions that fall from `1` to `0`.
* `FurtherTheorems.GraphHQFT.Thickening.squeeze`: the map that scales a ball down.
* `FurtherTheorems.GraphHQFT.Thickening.IsSqueeze`: maps of the line that squeeze the places of arcs.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.injective_squeeze`: the maps that scale a ball down are
  injective.
* `FurtherTheorems.GraphHQFT.Thickening.exists_isSqueeze`: the places of arcs can be squeezed.
-/

open Set Function
open FieldTheoryResults.SurgeryHQFT (portPlace)

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

/-- The piecewise linear function that is `1` up to `a` and `0` from `b` on. -/
def ramp (a b r : ℝ) : ℝ :=
  max 0 (min 1 ((b - r) / (b - a)))

/-- The values of a ramp are between `0` and `1`. -/
theorem ramp_mem (a b r : ℝ) : ramp a b r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Ramps are continuous. -/
theorem continuous_ramp (a b : ℝ) : Continuous (ramp a b) := by
  unfold ramp
  fun_prop

variable {a b r : ℝ}

/-- A ramp is `1` up to `a`. -/
theorem ramp_of_le (hab : a < b) (h : r ≤ a) : ramp a b r = 1 := by
  have : 1 ≤ (b - r) / (b - a) := (one_le_div (sub_pos.2 hab)).2 (by linarith)
  rw [ramp, min_eq_left this, max_eq_right zero_le_one]

/-- A ramp is `0` from `b` on. -/
theorem ramp_of_ge (hab : a < b) (h : b ≤ r) : ramp a b r = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hab).le))

/-- Ramps fall. -/
theorem antitone_ramp (hab : a < b) : Antitone (ramp a b) := fun r s h =>
  max_le_max_left _ (min_le_min_left _ (div_le_div_of_nonneg_right (by linarith) (by linarith)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map that scales the ball of radius `a` by `1 - l` and fixes the points outside the ball of
radius `b`. -/
def squeeze (a b l : ℝ) (v : E) : E :=
  (1 - l * ramp a b ‖v‖) • v

/-- The maps that scale a ball down depend continuously on the factor. -/
theorem continuous_squeeze (a b : ℝ) : Continuous fun p : ℝ × E => squeeze a b p.1 p.2 := by
  have := continuous_ramp a b
  unfold squeeze
  fun_prop

/-- Scaling by the factor `1` is the identity. -/
theorem squeeze_zero (v : E) : squeeze a b 0 v = v := by
  simp [squeeze]

variable {l : ℝ} {v : E}

/-- On the ball of radius `a` the map is the scaling. -/
theorem squeeze_of_le (hab : a < b) (h : ‖v‖ ≤ a) : squeeze a b l v = (1 - l) • v := by
  rw [squeeze, ramp_of_le hab h, mul_one]

/-- Outside the ball of radius `b` the map is the identity. -/
theorem squeeze_of_ge (hab : a < b) (h : b ≤ ‖v‖) : squeeze a b l v = v := by
  rw [squeeze, ramp_of_ge hab h, mul_zero, sub_zero, one_smul]

/-- The factors are positive and at most `1`. -/
theorem factor_mem (hl : l ∈ Ico (0 : ℝ) 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    1 - l * r ∈ Ioc (0 : ℝ) 1 :=
  ⟨by nlinarith [hl.1, hl.2, hr.1, hr.2], by nlinarith [mul_nonneg hl.1 hr.1]⟩

/-- The maps that scale a ball down do not increase the norm. -/
theorem norm_squeeze_le (hl : l ∈ Ico (0 : ℝ) 1) (v : E) : ‖squeeze a b l v‖ ≤ ‖v‖ := by
  have h := factor_mem hl (ramp_mem a b ‖v‖)
  rw [squeeze, norm_smul, Real.norm_of_nonneg h.1.le]
  exact mul_le_of_le_one_left (norm_nonneg v) h.2

/-- **The maps that scale a ball down are injective.** -/
theorem injective_squeeze (hab : a < b) (hl : l ∈ Ico (0 : ℝ) 1) :
    Injective (squeeze a b l : E → E) := by
  have hm : StrictMonoOn (fun r => (1 - l * ramp a b r) * r) (Ici 0) := fun r hr s _ hrs => by
    have h₁ := factor_mem hl (ramp_mem a b s)
    have h₂ : 1 - l * ramp a b r ≤ 1 - l * ramp a b s := by
      have := mul_le_mul_of_nonneg_left (antitone_ramp hab hrs.le) hl.1
      linarith
    exact (mul_le_mul_of_nonneg_right h₂ hr).trans_lt (mul_lt_mul_of_pos_left hrs h₁.1)
  have hn : ∀ v : E, ‖squeeze a b l v‖ = (1 - l * ramp a b ‖v‖) * ‖v‖ := fun v => by
    rw [squeeze, norm_smul, Real.norm_of_nonneg (factor_mem hl (ramp_mem a b ‖v‖)).1.le]
  intro v w h
  have e : ‖v‖ = ‖w‖ := hm.injOn (norm_nonneg v) (norm_nonneg w)
    ((hn v).symm.trans ((congrArg _ h).trans (hn w)))
  rw [squeeze, squeeze, ← e] at h
  exact smul_right_injective E (factor_mem hl (ramp_mem a b ‖v‖)).1.ne' h

/-- On the line the maps that scale a ball down are increasing. -/
theorem strictMono_squeeze (hab : a < b) (hl : l ∈ Ico (0 : ℝ) 1) :
    StrictMono (squeeze a b l : ℝ → ℝ) := by
  refine ((continuous_squeeze a b).comp (f := fun x : ℝ => (l, x))
    (by fun_prop)).strictMono_of_inj (injective_squeeze hab hl) |>.resolve_right fun h => ?_
  have hfix : ∀ x, |b| ≤ x → squeeze a b l x = x := fun x hx =>
    squeeze_of_ge hab ((le_abs_self b).trans (hx.trans (le_abs_self x)))
  have h' := h (show |b| < |b| + 1 by linarith)
  rw [comp_apply, comp_apply, hfix _ le_rfl, hfix _ (by linarith)] at h'
  linarith

/-! ### Squeezing the places of arcs -/

/-- The increasing map `K` of the line squeezes the places of `n` arcs on a base of a coupon towards
their middles. -/
structure IsSqueeze (ε : ℝ) (n : ℕ) (K : ℝ → ℝ) : Prop where
  continuous : Continuous K
  strictMono : StrictMono K
  eq_self : ∀ s ∉ Ioo (0 : ℝ) 1, K s = s
  port : ∀ i : Fin n, ∀ s ∈ Icc (0 : ℝ) 1,
    K (portPlace n i s) = portPlace n i (1 / 2 + ε * (s - 1 / 2))

/-- **The places of arcs can be squeezed.** -/
theorem exists_isSqueeze (n : ℕ) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) : ∃ K, IsSqueeze ε n K := by
  have key : ∀ m ≤ n, ∃ K : ℝ → ℝ, Continuous K ∧ StrictMono K ∧ (∀ s ∉ Ioo (0 : ℝ) 1, K s = s) ∧
      ∀ i : Fin n, ∀ s ∈ Icc (0 : ℝ) 1, K (portPlace n i s) =
        portPlace n i (if (i : ℕ) < m then 1 / 2 + ε * (s - 1 / 2) else s) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨id, continuous_id, strictMono_id, fun _ _ => rfl, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨K, hc, hs, hid, hp⟩ := ih (by omega)
      have hn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
      have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hd : 0 < 4 * (n : ℝ) - 1 := by linarith
      have hl : 1 - ε ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      set d := 4 * (n : ℝ) - 1 with hd'
      -- the map that squeezes the place `m`
      set k : ℝ → ℝ := fun x =>
        (4 * m + 3 / 2 + squeeze 1 2 (1 - ε) (2 * (d * x - (4 * m + 3 / 2))) / 2) / d
      have hk : ∀ x, 1 ≤ |d * x - (4 * m + 3 / 2)| → k x = x := fun x hx => by
        simp only [k]
        rw [squeeze_of_ge one_lt_two
          (by rw [Real.norm_eq_abs, abs_mul, abs_two]; linarith)]
        field_simp
        ring
      refine ⟨k ∘ K, ?_, ?_, fun s hs' => ?_, fun i s hs' => ?_⟩
      · have := (continuous_squeeze (E := ℝ) 1 2).comp
          (f := fun x : ℝ => (1 - ε, 2 * (d * x - (4 * m + 3 / 2)))) (by fun_prop)
        exact (Continuous.div_const (continuous_const.add (this.div_const _)) _).comp hc
      · refine StrictMono.comp (fun x y h => div_lt_div_of_pos_right ?_ hd) hs
        have := strictMono_squeeze (one_lt_two (α := ℝ)) hl
          (show 2 * (d * x - (4 * m + 3 / 2)) < 2 * (d * y - (4 * m + 3 / 2)) by nlinarith)
        linarith
      · rw [comp_apply, hid s hs']
        refine hk s ?_
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs'
        rcases hs' with h | h
        · rw [abs_of_nonpos] <;> nlinarith
        · rw [abs_of_nonneg] <;> nlinarith
      · rw [comp_apply, hp i s hs']
        have hport : ∀ t, d * portPlace n i t = 4 * i + 1 + t := fun t => by
          rw [portPlace, mul_div_cancel₀ _ hd.ne']
        rcases lt_trichotomy (i : ℕ) m with h | h | h
        · have h' : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast h
          rw [if_pos h, if_pos (by omega)]
          refine hk _ ?_
          rw [hport, abs_of_nonpos] <;> nlinarith [hs'.1, hs'.2, hε.1, hε.2]
        · rw [if_neg (by omega), if_pos (by omega)]
          simp only [k]
          rw [hport, h, squeeze_of_le one_lt_two, portPlace]
          · simp only [smul_eq_mul]
            congr 1
            ring
          · rw [Real.norm_eq_abs, abs_le]
            constructor <;> linarith [hs'.1, hs'.2]
        · have h' : (m : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
          rw [if_neg (by omega), if_neg (by omega)]
          refine hk _ ?_
          rw [hport, abs_of_nonneg] <;> linarith [hs'.1]
  obtain ⟨K, hc, hs, hid, hp⟩ := key n le_rfl
  exact ⟨K, hc, hs, hid, fun i s hs' => by rw [hp i s hs', if_pos i.isLt]⟩

end FurtherTheorems.GraphHQFT.Thickening

end
