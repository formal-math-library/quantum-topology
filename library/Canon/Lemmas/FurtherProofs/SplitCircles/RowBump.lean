/-
Functions whose level sets are the circles of a row.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.FurtherProofs.SplitCircles.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Functions with discs in a row

Discs with the same radius in a row are the places where a smooth function is greater than one.

## Main definitions and results

* `FurtherProofs.SplitCircles.IsRowBump`: these functions.
* `FurtherProofs.SplitCircles.IsRow.exists_isRowBump`: there are such functions.
-/

open scoped ContDiff
open Set Filter Topology

noncomputable section

namespace FurtherProofs.SplitCircles

/-- The smooth function `g` of an angle and a height is greater than one on the discs of radius `r`
in a row with the centres `K`, and it is zero off the squares of side `2 * R`. -/
structure IsRowBump (K : Set ℝ) (r R : ℝ) (g : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  nonneg x : 0 ≤ g x
  add y z : g (y + 2 * Real.pi, z) = g (y, z)
  eq_zero x : (∀ c ∈ K, R ≤ |x.1 - c| ∨ R ≤ |x.2|) → g x = 0
  one_lt_iff x : 1 < g x ↔ x ∈ discs K r
  eq_one_iff x : g x = 1 ↔ ∃ c ∈ K, (x.1 - c) ^ 2 + x.2 ^ 2 = r ^ 2
  fderiv_ne_zero x : g x = 1 → fderiv ℝ g x ≠ 0

/-- A smooth function that decreases to `0` at `a` and is `1` at `b`. -/
def fall (a b s : ℝ) : ℝ := expNegInvGlue (a - s) / expNegInvGlue (a - b)

variable {a b s : ℝ}

/-- The function is greater than one before `b`. -/
theorem one_lt_fall_iff (h : b < a) : 1 < fall a b s ↔ s < b := by
  rw [fall, one_lt_div (expNegInvGlue.pos_of_pos (sub_pos.2 h))]
  refine ⟨fun h1 => lt_of_not_ge fun h2 => h1.not_ge (expNegInvGlue.monotone (by linarith)),
    fun h1 => expNegInvGlue_lt_of_pos_of_lt (sub_pos.2 h) (by linarith)⟩

/-- The function is less than one after `b`. -/
theorem fall_lt_one_iff (h : b < a) : fall a b s < 1 ↔ b < s := by
  have h0 := expNegInvGlue.pos_of_pos (sub_pos.2 h)
  rw [fall, div_lt_one h0]
  refine ⟨fun h1 => lt_of_not_ge fun h2 => h1.not_ge (expNegInvGlue.monotone (by linarith)),
    fun h1 => ?_⟩
  rcases lt_or_ge s a with h2 | h2
  · exact expNegInvGlue_lt_of_pos_of_lt (sub_pos.2 h2) (by linarith)
  · rwa [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h2)]

/-- The function is one at `b` only. -/
theorem fall_eq_one_iff (h : b < a) : fall a b s = 1 ↔ s = b := by
  have h1 := (one_lt_fall_iff (s := s) h).not
  have h2 := (fall_lt_one_iff (s := s) h).not
  rw [not_lt, not_lt] at h1 h2
  exact ⟨fun h3 => le_antisymm (h2.1 h3.ge) (h1.1 h3.le),
    fun h3 => le_antisymm (h1.2 h3.ge) (h2.2 h3.le)⟩

/-- The function is zero from `a` on. -/
theorem fall_eq_zero (h : a ≤ s) : fall a b s = 0 := by
  rw [fall, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h), zero_div]

/-- The function is smooth. -/
theorem contDiff_fall : ContDiff ℝ ∞ (fall a b) :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).div_const _

/-- The function decreases at `b`. -/
theorem deriv_fall_ne_zero (h : b < a) : deriv (fall a b) b ≠ 0 := by
  have h0 := expNegInvGlue.pos_of_pos (sub_pos.2 h)
  have h1 : HasDerivAt (fall a b) _ b := ((expNegInvGlue_hasDerivAt_of_pos (sub_pos.2 h)).comp b
    ((hasDerivAt_id b).const_sub a)).div_const _
  rw [h1.deriv]
  have := (sub_pos.2 h).ne'
  simp [h0.ne', this]

/-- There is a function for every row of discs. -/
theorem IsRow.exists_isRowBump {K : Set ℝ} {r R : ℝ} (hK : IsRow K r R) :
    ∃ g, IsRowBump K r R g := by
  obtain ⟨ρ, h1, h2⟩ := exists_between hK.lt
  have h0 := hK.pos
  have hρ : r ^ 2 < ρ ^ 2 := by nlinarith
  let F (c : ℝ) (x : ℝ × ℝ) : ℝ := fall (ρ ^ 2) (r ^ 2) ((x.1 - c) ^ 2 + x.2 ^ 2)
  let g (x : ℝ × ℝ) : ℝ := ∑ᶠ c : K, F c x
  have hF {c : ℝ} {x : ℝ × ℝ} (h : ρ ≤ |x.1 - c|) : F c x = 0 := by
    refine fall_eq_zero ?_
    have h3 := pow_le_pow_left₀ (h0.trans h1).le h 2
    rw [sq_abs] at h3
    linarith [sq_nonneg x.2]
  have hFs (c : ℝ) : ContDiff ℝ ∞ (F c) := contDiff_fall.comp
    (((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_snd.pow 2))
  have hg0 {x : ℝ × ℝ} (h : ∀ c ∈ K, ρ ≤ |x.1 - c|) : g x = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun c => hF (h c c.2)
  have hg {c : ℝ} (hc : c ∈ K) {x : ℝ × ℝ} (h : |x.1 - c| < 2 * R - ρ) : g x = F c x := by
    refine finsum_eq_single (fun c : K => F c x) ⟨c, hc⟩ fun c' hc' => hF ?_
    have h3 := hK.le c'.2 hc fun h => hc' (Subtype.ext h)
    have h4 := abs_sub_le (c' : ℝ) x.1 c
    rw [abs_sub_comm (c' : ℝ) x.1] at h4
    linarith
  have hr {c : ℝ} {x : ℝ × ℝ} (h : (x.1 - c) ^ 2 + x.2 ^ 2 ≤ r ^ 2) : |x.1 - c| < 2 * R - ρ :=
    (abs_le_of_sq_le_sq (by linarith [sq_nonneg x.2]) h0.le).trans_lt (by linarith)
  have hex {x : ℝ × ℝ} (h : g x ≠ 0) : ∃ c ∈ K, g x = F c x ∧ |x.1 - c| < 2 * R - ρ := by
    by_contra! h3
    refine h (hg0 fun c hc => not_lt.1 fun h4 => ?_)
    exact (h3 c hc (hg hc (by linarith))).not_gt (by linarith)
  have hev {c : ℝ} (hc : c ∈ K) {x : ℝ × ℝ} (h : |x.1 - c| < 2 * R - ρ) : g =ᶠ[𝓝 x] F c := by
    have h3 : Continuous fun x : ℝ × ℝ => |x.1 - c| := by fun_prop
    filter_upwards [h3.continuousAt.eventually_lt_const h] with y hy
    exact hg hc hy
  refine ⟨g, contDiff_iff_contDiffAt.2 fun x => ?_, fun x => finsum_nonneg fun c => ?_,
    fun y z => ?_, fun x h => ?_, fun x => ?_, fun x => ?_, fun x h => ?_⟩
  · by_cases h : ∃ c ∈ K, |x.1 - c| < 2 * R - ρ
    · obtain ⟨c, hc, h3⟩ := h
      exact (hFs c).contDiffAt.congr_of_eventuallyEq (hev hc h3)
    · push Not at h
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      have h3 : Continuous fun y : ℝ × ℝ => |x.1 - y.1| := by fun_prop
      have h4 : |x.1 - x.1| < 2 * R - 2 * ρ := by
        rw [sub_self, abs_zero]
        linarith
      filter_upwards [h3.continuousAt.eventually_lt_const h4] with y hy
      refine hg0 fun c hc => ?_
      linarith [h c hc, abs_sub_le x.1 y.1 c]
  · exact div_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
  · refine (finsum_eq_of_bijective (fun c : K => ⟨c + 2 * Real.pi, hK.add_mem_iff.2 c.2⟩)
      ⟨fun c c' h => ?_, fun c => ?_⟩ fun c => ?_).symm
    · exact Subtype.ext (add_right_cancel (congrArg Subtype.val h))
    · exact ⟨⟨c - 2 * Real.pi, hK.add_mem_iff.1 (by rw [sub_add_cancel]; exact c.2)⟩,
        Subtype.ext (sub_add_cancel _ _)⟩
    · show fall _ _ _ = fall _ _ _
      rw [add_sub_add_right_eq_sub]
  · refine finsum_eq_zero_of_forall_eq_zero fun c => ?_
    rcases h c c.2 with h | h
    · exact hF (h2.le.trans h)
    · have h3 := pow_le_pow_left₀ (h0.trans h1).le (h2.le.trans h) 2
      rw [sq_abs] at h3
      exact fall_eq_zero (by linarith [sq_nonneg (x.1 - c)])
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨c, hc, h3, -⟩ := hex (by linarith : g x ≠ 0)
      exact mem_iUnion₂.2 ⟨c, hc, (one_lt_fall_iff hρ).1 (h.trans_eq h3)⟩
    · obtain ⟨c, hc, h3⟩ := mem_iUnion₂.1 h
      rw [hg hc (hr h3.le)]
      exact (one_lt_fall_iff hρ).2 h3
  · refine ⟨fun h => ?_, fun ⟨c, hc, h3⟩ => ?_⟩
    · obtain ⟨c, hc, h3, -⟩ := hex (by linarith : g x ≠ 0)
      exact ⟨c, hc, (fall_eq_one_iff hρ).1 (h3.symm.trans h)⟩
    · rw [hg hc (hr h3.le)]
      exact (fall_eq_one_iff hρ).2 h3
  · obtain ⟨c, hc, h3, h4⟩ := hex (by linarith : g x ≠ 0)
    have h5 := (fall_eq_one_iff hρ).1 (h3.symm.trans h)
    have h6 : HasFDerivAt (fun x : ℝ × ℝ => (x.1 - c) ^ 2 + x.2 ^ 2) _ x :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const c).pow 2).add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.pow 2)
    have h7 : HasFDerivAt (F c) _ x :=
      ((contDiff_fall.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x h6)
    intro h8
    have h9 := DFunLike.congr_fun (h7.fderiv.symm.trans ((hev hc h4).fderiv_eq.symm.trans h8))
      (x.1 - c, x.2)
    rw [h5] at h9
    simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      zero_apply, smul_eq_mul, nsmul_eq_mul, pow_one, Nat.add_one_sub_one, Nat.cast_ofNat] at h9
    rcases mul_eq_zero.1 h9 with h10 | h10
    · exact deriv_fall_ne_zero hρ h10
    · linarith [pow_pos h0 2]

namespace IsRowBump

variable {K : Set ℝ} {r R : ℝ} {g : ℝ × ℝ → ℝ} (h : IsRowBump K r R g) {x : ℝ × ℝ}
include h

/-- The function is one on the boundaries of the discs. -/
theorem eq_one_of_mem_frontier (hx : x ∈ frontier (discs K r)) : g x = 1 := by
  have h1 : discs K r = {x | 1 < g x} := ext fun x => (h.one_lt_iff x).symm
  have h2 := h.contDiff.continuous
  rw [h1] at hx
  exact (frontier_lt_subset_eq continuous_const h2 hx).symm

/-- The function is less than one off the discs. -/
theorem lt_one_of_notMem (hx : x ∉ closure (discs K r)) : g x < 1 := by
  have h1 (y : ℝ × ℝ) (hy : y ∉ closure (discs K r)) : g y ≤ 1 :=
    not_lt.1 fun h2 => hy (subset_closure ((h.one_lt_iff y).1 h2))
  refine (h1 x hx).lt_of_ne fun h2 => h.fderiv_ne_zero x h2 (IsLocalMax.fderiv_eq_zero ?_)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
  exact (h1 y hy).trans h2.ge

end IsRowBump

end FurtherProofs.SplitCircles
