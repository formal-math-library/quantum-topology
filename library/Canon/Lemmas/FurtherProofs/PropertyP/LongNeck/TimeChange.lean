/-
Changes of the time on a neck and on an end.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changes of the time on a neck

A neck in which the time runs from `-1 / 2` to `1 / 2` becomes a neck of length `2 T`, or an
infinite end, when the time is changed.

## Main definitions

* `FurtherProofs.PropertyP.neckTime T`: the time on the neck of length `2 T`.
* `FurtherProofs.PropertyP.endTime`: the time on the infinite end.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A function with positive derivative on an interval has a smooth inverse function. -/
theorem exists_smooth_inverse {f : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hc : Convex ℝ S)
    (hf : ContDiffOn ℝ ∞ f S) (hd : ∀ t ∈ S, 0 < deriv f t) :
    ∃ b : OpenPartialHomeomorph ℝ ℝ, b.source = S ∧ b.target = f '' S ∧ ⇑b = f ∧
      ContDiffOn ℝ ∞ b.symm b.target := by
  have hi : InjOn f S :=
    (strictMonoOn_of_deriv_pos hc hf.continuousOn (by rwa [hS.interior_eq])).injOn
  have hfa : ∀ t ∈ S, ContDiffAt ℝ ∞ f t := fun t ht => hf.contDiffAt (hS.mem_nhds ht)
  have ho : IsOpenMap (S.domRestrict f) := isOpenMap_iff_nhds_le.2 fun t => by
    have h1 := ((hfa t t.2).hasStrictDerivAt (by simp)).map_nhds_eq (hd t t.2).ne'
    rw [show S.domRestrict f = f ∘ Subtype.val from rfl, ← Filter.map_map,
      map_nhds_subtype_coe_eq_nhds t.2 (hS.mem_nhds t.2), h1]
    exact le_rfl
  let b := OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f S) hf.continuousOn ho
    hS
  refine ⟨b, rfl, rfl, rfl, fun u hu => ?_⟩
  have h1 : b.symm u ∈ S := b.map_target hu
  exact (b.contDiffAt_symm_deriv (hd _ h1).ne' hu
    ((hfa _ h1).differentiableAt (by simp)).hasDerivAt (hfa _ h1)).contDiffWithinAt

/-- The time on a neck of length `2 T`, as a function of the time on one of length one. -/
def neckTime (T t : ℝ) : ℝ :=
  t + 1 / 2 - T + (2 * T - 1) * Real.smoothTransition (t + 1 / 2)

/-- The time on an infinite end, as a function of the time before `1 / 2`. -/
def endTime (t : ℝ) : ℝ :=
  t + 1 / 2 + Real.smoothTransition (2 * t + 1) / (1 - 2 * t)

theorem neckTime_of_le {t : ℝ} (h : t ≤ -1 / 2) (T : ℝ) : neckTime T t = t + 1 / 2 - T := by
  rw [neckTime, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem endTime_of_le {t : ℝ} (h : t ≤ -1 / 2) : endTime t = t + 1 / 2 := by
  rw [endTime, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div, add_zero]

theorem neckTime_neg (T t : ℝ) : neckTime T (-t) = -neckTime T t := by
  have h := (Real.smoothTransition.pos_denom (t + 1 / 2)).ne'
  have h1 : Real.smoothTransition (-t + 1 / 2) = 1 - Real.smoothTransition (t + 1 / 2) := by
    rw [show -t + 1 / 2 = 1 - (t + 1 / 2) by ring, Real.smoothTransition, Real.smoothTransition,
      sub_sub_cancel, eq_sub_iff_add_eq, add_comm (expNegInvGlue (1 - (t + 1 / 2))), ← add_div,
      add_comm (expNegInvGlue (1 - (t + 1 / 2))), div_self h]
  rw [neckTime, neckTime, h1]
  ring

theorem neckTime_of_ge {t : ℝ} (h : 1 / 2 ≤ t) (T : ℝ) : neckTime T t = t - 1 / 2 + T := by
  have h1 := neckTime_neg T (-t)
  rw [neg_neg, neckTime_of_le (t := -t) (by linarith)] at h1
  rw [h1]
  ring

theorem contDiff_neckTime (T : ℝ) : ContDiff ℝ ∞ (neckTime T) :=
  ((contDiff_id.add contDiff_const).sub contDiff_const).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)))

theorem one_le_deriv_neckTime {T : ℝ} (hT : 1 / 2 ≤ T) (t : ℝ) : 1 ≤ deriv (neckTime T) t := by
  have h0 := (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (t + 1 / 2)
  have h1 : HasDerivAt (neckTime T)
      (1 + (2 * T - 1) * (deriv Real.smoothTransition (t + 1 / 2) * 1)) t :=
    (((hasDerivAt_id t).add_const (1 / 2)).sub_const T).add
      ((h0.hasDerivAt.comp t ((hasDerivAt_id t).add_const (1 / 2))).const_mul (2 * T - 1))
  rw [h1.deriv, mul_one]
  nlinarith [Real.smoothTransition.monotone.deriv_nonneg (x := t + 1 / 2)]

theorem contDiffOn_endTime : ContDiffOn ℝ ∞ endTime (Iio (1 / 2)) := by
  refine (contDiff_id.add contDiff_const).contDiffOn.add (ContDiffOn.div ?_ ?_ fun t ht => ?_)
  · exact (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const)).contDiffOn
  · exact (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffOn
  · have : t < 1 / 2 := ht
    linarith

theorem one_le_deriv_endTime {t : ℝ} (ht : t < 1 / 2) : 1 ≤ deriv endTime t := by
  have h0 := (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (2 * t + 1)
  have h2 : 0 < 1 - 2 * t := by linarith
  have h3 := h0.hasDerivAt.comp t (((hasDerivAt_id t).const_mul 2).add_const 1)
  have h1 := ((hasDerivAt_id t).add_const (1 / 2)).add
    (h3.div (((hasDerivAt_id t).const_mul 2).const_sub 1) h2.ne')
  have h4 : deriv endTime t = _ := h1.deriv
  rw [h4]
  have h5 := Real.smoothTransition.monotone.deriv_nonneg (x := 2 * t + 1)
  have h6 := Real.smoothTransition.nonneg (2 * t + 1)
  have h7 : 0 ≤ (deriv Real.smoothTransition (2 * t + 1) * (2 * 1) * (1 - 2 * t) -
      Real.smoothTransition (2 * t + 1) * -(2 * 1)) / (1 - 2 * t) ^ 2 :=
    div_nonneg (by nlinarith [mul_nonneg h5 h2.le]) (by positivity)
  exact le_add_of_nonneg_right h7

theorem strictMono_neckTime {T : ℝ} (hT : 1 / 2 ≤ T) : StrictMono (neckTime T) :=
  strictMono_of_deriv_pos fun t => one_pos.trans_le (one_le_deriv_neckTime hT t)

theorem strictMonoOn_endTime : StrictMonoOn endTime (Iio (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Iio _) contDiffOn_endTime.continuousOn fun t ht =>
    one_pos.trans_le (one_le_deriv_endTime (by simpa using ht))

theorem neckTime_lt_neg_iff {T : ℝ} (hT : 1 / 2 ≤ T) {t : ℝ} :
    neckTime T t < -T ↔ t < -1 / 2 := by
  rw [← (strictMono_neckTime hT).lt_iff_lt (a := t), neckTime_of_le le_rfl, neg_div,
    neg_add_cancel, zero_sub]

theorem endTime_neg_iff {t : ℝ} (ht : t < 1 / 2) : endTime t < 0 ↔ t < -1 / 2 := by
  rw [← strictMonoOn_endTime.lt_iff_lt (a := t) (b := -1 / 2) ht (by norm_num),
    endTime_of_le le_rfl]
  norm_num

theorem deriv_neckTime_of_lt (T : ℝ) {t : ℝ} (h : t < -1 / 2) : deriv (neckTime T) t = 1 := by
  have h1 : neckTime T =ᶠ[𝓝 t] fun t => t + 1 / 2 - T := by
    filter_upwards [Iio_mem_nhds h] with s hs using neckTime_of_le (le_of_lt hs) T
  rw [h1.deriv_eq]
  exact (((hasDerivAt_id t).add_const (1 / 2)).sub_const T).deriv

theorem deriv_endTime_of_lt {t : ℝ} (h : t < -1 / 2) : deriv endTime t = 1 := by
  have h1 : endTime =ᶠ[𝓝 t] fun t => t + 1 / 2 := by
    filter_upwards [Iio_mem_nhds h] with s hs using endTime_of_le (le_of_lt hs)
  rw [h1.deriv_eq]
  exact ((hasDerivAt_id t).add_const (1 / 2)).deriv

theorem deriv_neckTime_neg (T t : ℝ) : deriv (neckTime T) (-t) = deriv (neckTime T) t := by
  have h1 : (fun s => neckTime T (-s)) = fun s => -neckTime T s := funext fun s => neckTime_neg T s
  have h2 := deriv_comp_neg (neckTime T) t
  rw [h1, deriv.fun_neg] at h2
  linarith

theorem image_neckTime {T : ℝ} (hT : 1 / 2 ≤ T) :
    neckTime T '' Ioo (-1) 1 = Ioo (-1 / 2 - T) (1 / 2 + T) := by
  have h1 : neckTime T (-1) = -1 / 2 - T := by rw [neckTime_of_le (by norm_num)]; ring
  have h2 : neckTime T 1 = 1 / 2 + T := by rw [neckTime_of_ge (by norm_num)]; ring
  rw [(contDiff_neckTime T).continuous.image_Ioo_of_strictMono
    (strictMono_neckTime hT), h1, h2]

theorem image_endTime : endTime '' Ioo (-1) (1 / 2) = Ioi (-1 / 2) := by
  have h1 : endTime (-1) = -1 / 2 := by rw [endTime_of_le (by norm_num)]; norm_num
  refine subset_antisymm ?_ fun u hu => ?_
  · rintro _ ⟨t, ht, rfl⟩
    rw [← h1]
    exact strictMonoOn_endTime (show (-1 : ℝ) < 1 / 2 by norm_num) ht.2 ht.1
  · have h0 : 0 < |u| + 1 := by positivity
    set t := 1 / 2 - (2 * (|u| + 1))⁻¹ with ht
    have h3 : 1 - 2 * t = (|u| + 1)⁻¹ := by rw [ht, mul_inv]; ring
    have h4 : t < 1 / 2 := by
      have := inv_pos.2 h0
      linarith
    have h5 : 0 ≤ t := by
      have := inv_le_one_of_one_le₀ (show 1 ≤ |u| + 1 by linarith [abs_nonneg u])
      linarith
    have h6 : u < endTime t := by
      rw [endTime, Real.smoothTransition.one_of_one_le (by linarith), h3, div_inv_eq_mul, one_mul]
      linarith [le_abs_self u]
    have h7 := intermediate_value_Ioo (show (-1 : ℝ) ≤ t by linarith)
      (contDiffOn_endTime.continuousOn.mono fun s hs => lt_of_le_of_lt hs.2 h4)
    rw [h1] at h7
    obtain ⟨s, hs, rfl⟩ := h7 ⟨hu, h6⟩
    exact ⟨s, ⟨hs.1, hs.2.trans h4⟩, rfl⟩

end FurtherProofs.PropertyP
