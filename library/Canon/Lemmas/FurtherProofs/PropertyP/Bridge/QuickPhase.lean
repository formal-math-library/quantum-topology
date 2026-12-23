/-
Phases which turn quickly, and moves of phases.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.QuickAngle
import Mathlib.Algebra.Order.Round

/-!
# Phases which turn quickly

A phase which turns quickly once in every period is made of copies of the angle `quickAngle`.  The
fibre of a map to the circle with a phase `θ` is moved to that of a map with a phase `θ'` along the
phases between them, if wherever both phases do not grow or fall together they lie between the same
multiples of `2 * π`.

## Main definitions

* `FurtherProofs.PropertyP.quickPhase k`: a phase which turns once in every period.
* `FurtherProofs.PropertyP.IsPhaseMove θ θ'`: the fibre stays regular when the phase is moved.

## Main results

* `FurtherProofs.PropertyP.contDiff_quickPhase`, `FurtherProofs.PropertyP.quickPhase_add`,
  `FurtherProofs.PropertyP.quickPhase_eq`
* `FurtherProofs.PropertyP.isPhaseMove_id`, `FurtherProofs.PropertyP.isPhaseMove_fold`,
  `FurtherProofs.PropertyP.isPhaseMove_joined`, `FurtherProofs.PropertyP.isPhaseMove_folded`:
  moves of the phases of sheets.
-/

open scoped ContDiff Topology
open Set Real

noncomputable section

namespace FurtherProofs.PropertyP

/-- A phase which turns once in every period, within the time `1 / k` before and after its start. -/
def quickPhase (k : ℕ) (t : ℝ) : ℝ :=
  quickAngle (k * (t - round (t / (2 * π)) * (2 * π))) + round (t / (2 * π)) * (2 * π)

/-- Where the phases `θ` and `θ'` do not grow or fall together, they lie between the same multiples
of `2 * π`. -/
def IsPhaseMove (θ θ' : ℝ → ℝ) : Prop :=
  ∀ t, 0 < deriv θ t * deriv θ' t ∨ ∃ m : ℤ, θ t ∈ Ioo (m * (2 * π)) ((m + 1) * (2 * π)) ∧
    θ' t ∈ Ioo (m * (2 * π)) ((m + 1) * (2 * π))

variable {k : ℕ} {t x : ℝ}

private theorem abs_sub_round_mul_le (t : ℝ) : |t - round (t / (2 * π)) * (2 * π)| ≤ π := by
  have h1 : t - round (t / (2 * π)) * (2 * π) =
      (t / (2 * π) - round (t / (2 * π))) * (2 * π) := by
    field_simp
  rw [h1, abs_mul, abs_of_pos two_pi_pos]
  nlinarith [pi_pos, abs_sub_round (t / (2 * π))]

/-- The phase near the multiple `m` of the period. -/
theorem quickPhase_eq_add (hk : 1 ≤ k) (m : ℤ) (h : |t - m * (2 * π)| ≤ 2 * π - 1) :
    quickPhase k t = quickAngle (k * (t - m * (2 * π))) + m * (2 * π) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := abs_sub_round_mul_le t
  unfold quickPhase
  generalize round (t / (2 * π)) = r at h1 ⊢
  obtain ⟨h2, h3⟩ := abs_le.1 h
  obtain ⟨h4, h5⟩ := abs_le.1 h1
  have hπ := pi_gt_three
  obtain h6 | rfl | h6 : r = m + 1 ∨ r = m ∨ r = m - 1 := by
    have h7 : (r : ℝ) < m + 2 := by nlinarith
    have h8 : (m : ℝ) < r + 2 := by nlinarith
    norm_cast at h7 h8
    omega
  · have h7 : (r : ℝ) = m + 1 := by exact_mod_cast h6
    have h8 : quickAngle (k * (t - r * (2 * π))) = -π := by
      rw [← neg_neg (k * (t - r * (2 * π))), quickAngle_neg, quickAngle_eq_pi]
      rw [h7] at h4 h5 ⊢
      nlinarith
    rw [h8, quickAngle_eq_pi (by rw [h7] at h4; nlinarith), h7]
    ring
  · rfl
  · have h7 : (r : ℝ) = m - 1 := by exact_mod_cast h6
    have h8 : quickAngle (k * (t - m * (2 * π))) = -π := by
      rw [← neg_neg (k * (t - m * (2 * π))), quickAngle_neg, quickAngle_eq_pi]
      rw [h7] at h4 h5
      nlinarith
    rw [h8, quickAngle_eq_pi (by rw [h7] at h5 ⊢; nlinarith), h7]
    ring

/-- The phase near zero. -/
theorem quickPhase_eq (hk : 1 ≤ k) (h : |t| ≤ 2 * π - 1) : quickPhase k t = quickAngle (k * t) := by
  simpa using quickPhase_eq_add hk 0 (by simpa using h)

theorem quickPhase_add (k : ℕ) (t : ℝ) : quickPhase k (t + 2 * π) = quickPhase k t + 2 * π := by
  have h1 : round ((t + 2 * π) / (2 * π)) = round (t / (2 * π)) + 1 := by
    rw [add_div, div_self two_pi_pos.ne', round_add_one]
  rw [quickPhase, quickPhase, h1]
  push_cast
  rw [show t + 2 * π - (round (t / (2 * π)) + 1) * (2 * π) = t - round (t / (2 * π)) * (2 * π) by
    ring]
  ring

theorem contDiff_quickPhase (hk : 1 ≤ k) : ContDiff ℝ ∞ (quickPhase k) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  obtain ⟨m, hm⟩ : ∃ m : ℤ, |t - m * (2 * π)| < 2 * π - 1 :=
    ⟨_, (abs_sub_round_mul_le t).trans_lt (by linarith [pi_gt_three])⟩
  have h1 : ∀ᶠ s in 𝓝 t, |s - m * (2 * π)| < 2 * π - 1 :=
    (continuous_id.sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds hm)
  refine ContDiffAt.congr_of_eventuallyEq (f := fun s => quickAngle (k * (s - m * (2 * π))) +
    m * (2 * π)) ?_ (h1.mono fun s hs => quickPhase_eq_add hk m hs.le)
  exact ((contDiff_quickAngle.comp (by fun_prop)).add contDiff_const).contDiffAt

theorem hasDerivAt_quickPhase (hk : 1 ≤ k) (h : |t| < 2 * π - 1) :
    HasDerivAt (quickPhase k) (k * deriv quickAngle (k * t)) t := by
  have h1 : ∀ᶠ s in 𝓝 t, |s| < 2 * π - 1 := continuous_abs.continuousAt.eventually (gt_mem_nhds h)
  have h2 : HasDerivAt (fun s => quickAngle (k * s)) (deriv quickAngle (k * t) * (k * 1)) t :=
    (contDiff_quickAngle.differentiable (by simp) _).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul (k : ℝ))
  refine (h2.congr_deriv (by ring)).congr_of_eventuallyEq (h1.mono fun s hs => ?_)
  exact quickPhase_eq hk hs.le

/-! ### Moves -/

/-- It is enough to look at one period. -/
theorem IsPhaseMove.of_Ico {θ θ' : ℝ → ℝ} (a : ℝ) (d : ℤ)
    (h : ∀ t, θ (t + 2 * π) = θ t + d * (2 * π)) (h' : ∀ t, θ' (t + 2 * π) = θ' t + d * (2 * π))
    (H : ∀ t ∈ Ico a (a + 2 * π), 0 < deriv θ t * deriv θ' t ∨
      ∃ m : ℤ, θ t ∈ Ioo (m * (2 * π)) ((m + 1) * (2 * π)) ∧
        θ' t ∈ Ioo (m * (2 * π)) ((m + 1) * (2 * π))) : IsPhaseMove θ θ' := by
  have h1 : ∀ {θ : ℝ → ℝ}, (∀ t, θ (t + 2 * π) = θ t + d * (2 * π)) → ∀ (m : ℤ) t,
      θ (t + m * (2 * π)) = θ t + m * d * (2 * π) := by
    intro θ h m
    induction m with
    | zero => simp
    | succ m ih =>
      intro t
      push_cast at ih ⊢
      rw [add_one_mul, ← add_assoc, h, ih]
      ring
    | pred m ih =>
      intro t
      have h2 := h (t + (-m - 1 : ℤ) * (2 * π))
      rw [show t + (-m - 1 : ℤ) * (2 * π) + 2 * π = t + (-m : ℤ) * (2 * π) by push_cast; ring, ih]
        at h2
      push_cast at h2 ⊢
      linarith
  have h2 : ∀ {θ : ℝ → ℝ}, (∀ t, θ (t + 2 * π) = θ t + d * (2 * π)) → ∀ (m : ℤ) t,
      deriv θ (t + m * (2 * π)) = deriv θ t := fun {θ} h m t => by
    rw [← deriv_comp_add_const, funext (h1 h m), deriv_add_const]
  intro t
  obtain ⟨m, hm⟩ : ∃ m : ℤ, t - m * (2 * π) ∈ Ico a (a + 2 * π) := by
    obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t a
    exact ⟨m, by simpa using hm⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + m * (2 * π) := ⟨t - m * (2 * π), by ring⟩
  rw [add_sub_cancel_right] at hm
  rw [h2 h, h2 h']
  refine (H s hm).imp_right ?_
  rintro ⟨l, h3, h4⟩
  refine ⟨l + m * d, ?_⟩
  rw [h1 h, h1 h']
  push_cast
  constructor <;> constructor <;> nlinarith [h3.1, h3.2, h4.1, h4.2]

/-- The angle stands still at later times. -/
theorem deriv_quickAngle_eq_zero (h : 1 < |t|) : deriv quickAngle t = 0 := by
  have h1 : ∀ {t : ℝ}, 1 < t → deriv quickAngle t = 0 := fun {t} h => by
    have h2 : quickAngle =ᶠ[𝓝 t] fun _ => π :=
      (lt_mem_nhds h).mono fun s hs => quickAngle_eq_pi hs.le
    rw [h2.deriv_eq, deriv_const]
  rcases lt_abs.1 h with h | h
  · exact h1 h
  · have h2 := deriv_comp_neg quickAngle t
    rw [h1 h, funext quickAngle_neg, deriv.fun_neg, neg_inj] at h2
    exact h2

/-- Where the angle is as fast as the time, it is far ahead of it, or far behind. -/
theorem le_of_deriv_quickAngle_eq_one (h : deriv quickAngle t = 1) :
    0 < t ∧ π - 1 ≤ quickAngle t - t ∨ t < 0 ∧ π - 1 ≤ t - quickAngle t := by
  obtain ⟨a, ha, h1, h2⟩ := exists_lt_deriv_quickAngle
  have h3 : |t| = a := by
    rcases lt_trichotomy |t| a with h3 | h3 | h3
    · exact absurd h (h1 t h3).ne'
    · exact h3
    · exact absurd h (h2 t h3).ne
  have hd : Differentiable ℝ quickAngle := contDiff_quickAngle.differentiable (by simp)
  have h4 : AntitoneOn (fun s => quickAngle s - s) (Icc a 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a 1)
      (hd.continuous.sub continuous_id).continuousOn (by fun_prop) fun s hs => ?_
    rw [interior_Icc] at hs
    have h5 := h2 s (hs.1.trans_le (le_abs_self s))
    rw [deriv_fun_sub (hd s) differentiableAt_fun_id, deriv_id'']
    linarith
  have h5 := h4 (left_mem_Icc.2 ha.2.le) (right_mem_Icc.2 ha.2.le) ha.2.le
  simp only [quickAngle_eq_pi le_rfl] at h5
  rcases abs_eq ha.1.le |>.1 h3 with rfl | rfl
  · exact .inl ⟨ha.1, h5⟩
  · rw [quickAngle_neg]
    exact .inr ⟨neg_neg_iff_pos.2 ha.1, by linarith⟩

/-- **A sheet turns quickly** instead of slowly. -/
theorem isPhaseMove_id (hk : 1 ≤ k) : IsPhaseMove (fun t => t) (quickPhase k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hπ := pi_gt_three
  refine .of_Ico (-1) 1 (fun t => by simp) (fun t => by simpa using quickPhase_add k t)
    fun t ht => ?_
  have h1 : |t| < 2 * π - 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨h2, h3⟩ := abs_le.1 (abs_quickAngle_le (k * t))
  rw [quickPhase_eq hk h1.le]
  rcases lt_trichotomy t 0 with h4 | rfl | h4
  · have h5 := quickAngle_pos (neg_pos.2 (mul_neg_of_pos_of_neg hk' h4))
    rw [quickAngle_neg] at h5
    exact .inr ⟨-1, ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩,
      by push_cast; linarith, by push_cast; linarith⟩
  · obtain ⟨a, ha, h5, -⟩ := exists_lt_deriv_quickAngle
    refine .inl ?_
    rw [deriv_id'', one_mul, (hasDerivAt_quickPhase hk h1).deriv, mul_zero]
    exact mul_pos hk' (one_pos.trans (h5 0 (by simpa using ha.1)))
  · have h5 := quickAngle_pos (mul_pos hk' h4)
    exact .inr ⟨0, ⟨by simpa using h4, by push_cast; linarith [ht.2]⟩,
      by simpa using h5, by push_cast; linarith⟩

/-- The phase of one quick turn and its derivative. -/
private theorem quickPhase_one (h : |t| < 2 * π - 1) :
    quickPhase 1 t = quickAngle t ∧ HasDerivAt (quickPhase 1) (deriv quickAngle t) t := by
  have h1 := hasDerivAt_quickPhase le_rfl h
  rw [Nat.cast_one, one_mul, one_mul] at h1
  exact ⟨by simpa using quickPhase_eq le_rfl h.le, h1⟩

/-- **A fold is moved** past the place of another sheet. -/
theorem isPhaseMove_fold (hx : 2 < x) (hx' : x < π - 1) :
    IsPhaseMove (fun t => t - quickPhase 1 t) fun t => t - quickPhase 1 t - x := by
  refine .of_Ico (-1) 0 (fun t => by rw [quickPhase_add]; simp) (fun t => by
    rw [quickPhase_add]; simp) fun t ht => ?_
  have h1 : |t| < 2 * π - 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨h2, h3⟩ := quickPhase_one h1
  have h4 := (hasDerivAt_id' t).fun_sub h3
  rw [h4.deriv, (h4.sub_const _).deriv, h2]
  by_cases h5 : deriv quickAngle t = 1
  swap
  · exact .inl (mul_self_pos.2 (sub_ne_zero.2 (Ne.symm h5)))
  obtain ⟨h6, h7⟩ := abs_le.1 (abs_quickAngle_le t)
  rcases le_of_deriv_quickAngle_eq_one h5 with ⟨h8, h9⟩ | ⟨h8, h9⟩
  · exact .inr ⟨-1, ⟨by push_cast; linarith, by push_cast; linarith⟩,
      by push_cast; linarith, by push_cast; linarith⟩
  · exact .inr ⟨0, ⟨by push_cast; linarith, by push_cast; linarith⟩,
      by push_cast; linarith, by push_cast; linarith⟩

/-- The phases of one quick turn at a later time, before this time. -/
private theorem quickAngle_before (hx : 2 < x) (h : t ≤ 1) :
    quickAngle (t - x) = -π ∧ deriv quickAngle (t - x) = 0 := by
  refine ⟨?_, deriv_quickAngle_eq_zero (lt_abs.2 (.inr (by linarith)))⟩
  rw [← neg_neg (t - x), quickAngle_neg, quickAngle_eq_pi (by linarith)]

/-- **The sheet which is joined to a fold** is moved. -/
theorem isPhaseMove_joined (hx : 2 < x) (hx' : x < π - 1) :
    IsPhaseMove (fun t => π + t - quickPhase 1 t + quickPhase 1 (t - x) - x)
      fun t => π + t - quickPhase 1 t + quickPhase 1 (t - x) := by
  have h0 (t : ℝ) : t + 2 * π - x = t - x + 2 * π := by ring
  refine .of_Ico (-1) 1 (fun t => by rw [h0, quickPhase_add, quickPhase_add]; push_cast; ring)
    (fun t => by rw [h0, quickPhase_add, quickPhase_add]; push_cast; ring) fun t ht => ?_
  obtain ⟨h2, h3⟩ := quickPhase_one (t := t) (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨h4, h5⟩ := quickPhase_one (t := t - x)
    (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h6 := (((hasDerivAt_id' t).const_add π).fun_sub h3).fun_add (h5.comp_sub_const t _)
  rw [h6.deriv, (h6.sub_const _).deriv, h2, h4]
  rcases le_or_gt t 1 with h7 | h7
  · rw [(quickAngle_before hx h7).1, (quickAngle_before hx h7).2, add_zero]
    by_cases h8 : deriv quickAngle t = 1
    swap
    · exact .inl (mul_self_pos.2 (sub_ne_zero.2 (Ne.symm h8)))
    obtain ⟨h9, h10⟩ := abs_le.1 (abs_quickAngle_le t)
    rcases le_of_deriv_quickAngle_eq_one h8 with ⟨h11, h12⟩ | ⟨h11, h12⟩
    · exact .inr ⟨-1, ⟨by push_cast; linarith, by push_cast; linarith⟩,
        by push_cast; linarith, by push_cast; linarith⟩
    · exact .inr ⟨0, ⟨by push_cast; linarith, by push_cast; linarith⟩,
        by push_cast; linarith, by push_cast; linarith⟩
  · rw [deriv_quickAngle_eq_zero (h7.trans_le (le_abs_self t))]
    have h8 := deriv_quickAngle_nonneg (t - x)
    exact .inl (by positivity)

/-- **The fold which is joined to a sheet** in the other way is moved. -/
theorem isPhaseMove_folded (hx : 2 < x) (hx' : x < π - 1) :
    IsPhaseMove (fun t => π + t - quickPhase 1 t - quickPhase 1 (t - x) - x)
      fun t => π + t - quickPhase 1 t - quickPhase 1 (t - x) - x / 2 := by
  have h0 (t : ℝ) : t + 2 * π - x = t - x + 2 * π := by ring
  refine .of_Ico (-1) (-1) (fun t => by rw [h0, quickPhase_add, quickPhase_add]; push_cast; ring)
    (fun t => by rw [h0, quickPhase_add, quickPhase_add]; push_cast; ring) fun t ht => ?_
  obtain ⟨h2, h3⟩ := quickPhase_one (t := t) (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨h4, h5⟩ := quickPhase_one (t := t - x)
    (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h6 := (((hasDerivAt_id' t).const_add π).fun_sub h3).fun_sub (h5.comp_sub_const t _)
  rw [(h6.sub_const _).deriv, (h6.sub_const _).deriv, h2, h4]
  rcases le_or_gt t 1 with h7 | h7
  · rw [(quickAngle_before hx h7).1, (quickAngle_before hx h7).2, sub_zero]
    by_cases h8 : deriv quickAngle t = 1
    swap
    · exact .inl (mul_self_pos.2 (sub_ne_zero.2 (Ne.symm h8)))
    obtain ⟨h9, h10⟩ := abs_le.1 (abs_quickAngle_le t)
    rcases le_of_deriv_quickAngle_eq_one h8 with ⟨h11, h12⟩ | ⟨h11, h12⟩
    · exact .inr ⟨0, ⟨by push_cast; linarith, by push_cast; linarith⟩,
        by push_cast; linarith, by push_cast; linarith⟩
    · exact .inr ⟨1, ⟨by push_cast; linarith, by push_cast; linarith [ht.1]⟩,
        by push_cast; linarith, by push_cast; linarith⟩
  · rw [deriv_quickAngle_eq_zero (h7.trans_le (le_abs_self t)), quickAngle_eq_pi h7.le, sub_zero]
    by_cases h8 : deriv quickAngle (t - x) = 1
    swap
    · exact .inl (mul_self_pos.2 (sub_ne_zero.2 (Ne.symm h8)))
    obtain ⟨h9, h10⟩ := abs_le.1 (abs_quickAngle_le (t - x))
    rcases le_of_deriv_quickAngle_eq_one h8 with ⟨h11, h12⟩ | ⟨h11, h12⟩
    · exact .inr ⟨-1, ⟨by push_cast; linarith, by push_cast; linarith⟩,
        by push_cast; linarith, by push_cast; linarith⟩
    · exact .inr ⟨0, ⟨by push_cast; linarith, by push_cast; linarith⟩,
        by push_cast; linarith, by push_cast; linarith⟩

end FurtherProofs.PropertyP
