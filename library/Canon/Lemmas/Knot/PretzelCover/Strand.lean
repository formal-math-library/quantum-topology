/-
The strands of a band in the coordinates of a solid torus over a ball.
-/
import Canon.Lemmas.Knot.PretzelCover.Band
import Canon.Lemmas.TwoBridgeCover.PillowBall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Monotone.Odd
import Mathlib.Topology.Order.IntermediateValue

/-!
# The height and the twist of the strands of a band

Along the parameter `a ∈ [-1, 1]` a strand has the height `√(kappaSq (strandRadius a)) a` in the
pillow body; this is an increasing bijection of the interval, and `strandBreak` is the radius as a
function of the height.  The twist of the strands differs from that of the fibres by `twistLag`,
which is bounded by a multiple of the distance of the strands from the boundary of the body.

## Main results

* `Knot.PretzelCover.continuous_strandRadius`, `Knot.PretzelCover.exists_strandHeight_eq`.
* `Knot.PretzelCover.abs_twistLag_le`: the lag is at most `4 π (1 - strandRadius)`.
-/

open Real Set Filter Topology
open Knot.TwoBridgeCover (kappaSq kappaSq_pos circle_re_sq_add_im_sq)

noncomputable section

namespace Knot.PretzelCover

theorem continuous_strandRadius : Continuous strandRadius := by
  set g : ℝ → ℝ := fun y => if 0 < y then 1 - 1 / (2 * (1 - log y)) else 1
  have hr : EqOn strandRadius (fun a => g (1 - a ^ 2)) univ := fun a _ => by
    simp only [strandRadius, g, sub_pos]
  have hg : ∀ y : ℝ, y < Real.exp 1 → ContinuousAt g y := fun y hy => by
    rcases lt_trichotomy y 0 with h | rfl | h
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds h] with x hx
      exact (if_neg (not_lt.2 (le_of_lt hx))).symm
    · have hg0 : g 0 = 1 := if_neg (lt_irrefl _)
      rw [ContinuousAt, hg0, ← nhdsLE_sup_nhdsGT (0 : ℝ), tendsto_sup]
      refine ⟨tendsto_const_nhds.congr' ?_, ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact (if_neg (not_lt.2 hx)).symm
      · have h1 : Tendsto (fun x => 2 * (1 - log x)) (𝓝[>] (0 : ℝ)) atTop := by
          refine Tendsto.const_mul_atTop two_pos ?_
          simp only [sub_eq_add_neg]
          exact tendsto_atTop_add_const_left _ _
            (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
        have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1.inv_tendsto_atTop
        rw [sub_zero] at h2
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [g, show (0 : ℝ) < x from hx]
    · have hne : 2 * (1 - log y) ≠ 0 := by
        have : log y < 1 := (log_lt_iff_lt_exp h).2 hy
        linarith
      refine ContinuousAt.congr (f := fun x => 1 - 1 / (2 * (1 - log x))) ?_ ?_
      · exact continuousAt_const.sub (continuousAt_const.div
          (continuousAt_const.mul (continuousAt_const.sub (continuousAt_log h.ne'))) hne)
      · filter_upwards [Ioi_mem_nhds h] with x hx
        exact (if_pos hx).symm
  rw [continuous_iff_continuousAt]
  intro a
  have h1 : 1 - a ^ 2 < Real.exp 1 := by nlinarith [sq_nonneg a, add_one_le_exp (1 : ℝ)]
  refine ((hg _ h1).comp (f := fun a : ℝ => 1 - a ^ 2) (by fun_prop)).congr ?_
  exact Eventually.of_forall fun x => (hr (mem_univ x)).symm

theorem strandRadius_neg (a : ℝ) : strandRadius (-a) = strandRadius a := by
  simp [strandRadius]

theorem strandRadius_lt_one {a : ℝ} (h : a ^ 2 < 1) : strandRadius a < 1 := by
  have hl : log (1 - a ^ 2) ≤ 0 := log_nonpos (by linarith) (by linarith [sq_nonneg a])
  have : (0 : ℝ) < 1 / (2 * (1 - log (1 - a ^ 2))) := by
    apply div_pos one_pos
    linarith
  rw [strandRadius, if_pos h]
  linarith

theorem strandRadius_mono {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) : strandRadius a ≤ strandRadius b := by
  by_cases hb : b ^ 2 < 1
  · have hl : log (1 - b ^ 2) ≤ log (1 - a ^ 2) := log_le_log (by linarith) (by linarith)
    have ha : log (1 - a ^ 2) ≤ 0 := log_nonpos (by linarith) (by linarith [sq_nonneg a])
    rw [strandRadius, strandRadius, if_pos hb, if_pos (h.trans_lt hb)]
    have : (1 : ℝ) / (2 * (1 - log (1 - b ^ 2))) ≤ 1 / (2 * (1 - log (1 - a ^ 2))) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  · rw [strandRadius_of_one (not_lt.1 hb)]
    exact strandRadius_le_one a

/-! ### The height of a strand -/

theorem continuous_sqrt_kappaSq : Continuous fun u : ℝ => √(kappaSq u) := by
  unfold kappaSq
  fun_prop

theorem kappaSq_le_one {u : ℝ} (h : u ^ 2 ≤ 1) : kappaSq u ≤ 1 := by
  have : √(1 + 8 * u ^ 2) ≤ 3 := by
    rw [sqrt_le_iff]
    constructor <;> linarith
  unfold kappaSq
  linarith

theorem sqrt_kappaSq_eq_one_iff {u : ℝ} : √(kappaSq u) = 1 ↔ u ^ 2 = 1 := by
  rw [sqrt_eq_one, kappaSq, div_eq_one_iff_eq (by norm_num)]
  constructor
  · intro h
    have h' := sq_sqrt (show (0 : ℝ) ≤ 1 + 8 * u ^ 2 by positivity)
    rw [show √(1 + 8 * u ^ 2) = 3 by linarith] at h'
    linarith
  · intro h
    rw [h, show (1 : ℝ) + 8 * 1 = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    norm_num

/-- The height in the pillow body of a strand at the parameter `a`. -/
def strandHeight (a : ℝ) : ℝ := √(kappaSq (strandRadius a)) * a

theorem continuous_strandHeight : Continuous strandHeight :=
  (continuous_sqrt_kappaSq.comp continuous_strandRadius).mul continuous_id

theorem strandHeight_one : strandHeight 1 = 1 := by
  rw [strandHeight, strandRadius_of_one (by norm_num), sqrt_kappaSq_eq_one_iff.2 (by norm_num),
    one_mul]

theorem strandHeight_neg (a : ℝ) : strandHeight (-a) = -strandHeight a := by
  simp [strandHeight, strandRadius_neg]

theorem strictMono_strandHeight : StrictMono strandHeight := by
  refine strictMono_of_odd_strictMonoOn_nonneg strandHeight_neg fun a ha b _ hab => ?_
  have ha0 : (0 : ℝ) ≤ a := ha
  have hr := strandRadius_mono (pow_le_pow_left₀ ha0 hab.le 2)
  have hk : kappaSq (strandRadius a) ≤ kappaSq (strandRadius b) := by
    have := pow_le_pow_left₀ (by linarith [half_le_strandRadius a]) hr 2
    unfold kappaSq
    gcongr
  calc strandHeight a ≤ √(kappaSq (strandRadius b)) * a :=
        mul_le_mul_of_nonneg_right (sqrt_le_sqrt hk) ha0
    _ < strandHeight b := mul_lt_mul_of_pos_left hab (sqrt_pos.2 (kappaSq_pos _))

theorem strandHeight_mem_Icc {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    strandHeight a ∈ Icc (-1 : ℝ) 1 := by
  have h1 := strictMono_strandHeight.monotone ha.1
  have h2 := strictMono_strandHeight.monotone ha.2
  rw [strandHeight_neg, strandHeight_one] at h1
  rw [strandHeight_one] at h2
  exact ⟨h1, h2⟩

/-- Every height in the interval is that of one parameter. -/
theorem exists_strandHeight_eq {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ a ∈ Icc (-1 : ℝ) 1, strandHeight a = t := by
  have h := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
    continuous_strandHeight.continuousOn
  rw [strandHeight_neg, strandHeight_one] at h
  exact h ht

/-- The parameters and the heights of a strand correspond bijectively. -/
def heightHomeo : Icc (-1 : ℝ) 1 ≃ₜ Icc (-1 : ℝ) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun a => (⟨strandHeight a, strandHeight_mem_Icc a.2⟩ : Icc (-1 : ℝ) 1))
      ⟨fun a b h => Subtype.ext (strictMono_strandHeight.injective (congrArg Subtype.val h)),
        fun t => by
          obtain ⟨a, ha, h⟩ := exists_strandHeight_eq t.2
          exact ⟨⟨a, ha⟩, Subtype.ext h⟩⟩)
    ((continuous_strandHeight.comp continuous_subtype_val).subtype_mk _)

/-- The radius of the strands as a function of their height. -/
def strandBreak (t : ℝ) : ℝ :=
  strandRadius (heightHomeo.symm (projIcc (-1) 1 (by norm_num) t))

theorem continuous_strandBreak : Continuous strandBreak :=
  continuous_strandRadius.comp
    (continuous_subtype_val.comp (heightHomeo.symm.continuous.comp continuous_projIcc))

theorem strandBreak_strandHeight {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    strandBreak (strandHeight a) = strandRadius a := by
  have h : heightHomeo.symm (projIcc (-1) 1 (by norm_num) (strandHeight a)) = ⟨a, ha⟩ := by
    rw [projIcc_of_mem _ (strandHeight_mem_Icc ha)]
    exact heightHomeo.symm_apply_apply ⟨a, ha⟩
  rw [strandBreak, h]

theorem strandBreak_eq_one_iff {t : ℝ} (ht : t ^ 2 ≤ 1) : strandBreak t = 1 ↔ t ^ 2 = 1 := by
  obtain ⟨a, ha, rfl⟩ := exists_strandHeight_eq (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 ht))
  rw [strandBreak_strandHeight ha]
  refine ⟨fun h => ?_, fun h => strandRadius_of_one ?_⟩
  · have h1 : 1 ≤ a ^ 2 := not_lt.1 fun hlt => (strandRadius_lt_one hlt).ne h
    rcases sq_eq_one_iff.1 (le_antisymm ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 ha)) h1) with
      rfl | rfl <;> simp [strandHeight_neg, strandHeight_one]
  · rw [sq_le_one_iff_abs_le_one] at ht
    have h1 : strandHeight a = 1 ∨ strandHeight a = -1 := sq_eq_one_iff.1 h
    rcases h1 with h1 | h1
    · rw [← strandHeight_one] at h1
      rw [strictMono_strandHeight.injective h1]
      norm_num
    · rw [← strandHeight_one, ← strandHeight_neg] at h1
      rw [strictMono_strandHeight.injective h1]
      norm_num

/-! ### The lag of the twist -/

/-- The twist of the strands less that of the fibres, at a point of the parameter circle. -/
def twistLag (u : Circle) : ℝ :=
  if 0 ≤ (u : ℂ).im then π * twistShare (u : ℂ).re - arccos (u : ℂ).re
  else -(π * twistShare (u : ℂ).re - arccos (u : ℂ).re)

theorem twistShare_of_half_le {a : ℝ} (h : 1 / 2 ≤ a) : twistShare a = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem twistShare_of_le_neg_half {a : ℝ} (h : a ≤ -(1 / 2)) : twistShare a = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem twistLag_aux_eq_zero {a : ℝ} (h : a ^ 2 = 1) : π * twistShare a - arccos a = 0 := by
  rcases sq_eq_one_iff.1 h with rfl | rfl
  · rw [twistShare_of_half_le (by norm_num), arccos_one]
    ring
  · rw [twistShare_of_le_neg_half (by norm_num), arccos_neg_one]
    ring

theorem continuous_twistShare : Continuous twistShare :=
  smoothTransition.continuous.comp (by fun_prop)

theorem continuous_twistLag : Continuous twistLag := by
  have hre : Continuous fun u : Circle => (u : ℂ).re := by fun_prop
  have hc : Continuous fun u : Circle => π * twistShare (u : ℂ).re - arccos (u : ℂ).re :=
    ((continuous_twistShare.comp hre).const_mul π).sub (continuous_arccos.comp hre)
  refine Continuous.if_le hc hc.neg continuous_const (by fun_prop) fun u hu => ?_
  have hs := circle_re_sq_add_im_sq u
  rw [← hu] at hs
  have h1 : (u : ℂ).re ^ 2 = 1 := by linarith
  simp [twistLag_aux_eq_zero h1]

theorem twistLag_inv (u : Circle) : twistLag u⁻¹ = -twistLag u := by
  unfold twistLag
  rw [Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im]
  rcases lt_trichotomy (u : ℂ).im 0 with h | h | h
  · rw [if_pos (by linarith), if_neg (not_le.2 h), neg_neg]
  · have hs := circle_re_sq_add_im_sq u
    rw [h] at hs
    have h1 : (u : ℂ).re ^ 2 = 1 := by linarith
    simp [twistLag_aux_eq_zero h1]
  · rw [if_neg (by linarith), if_pos h.le]

/-- Jordan's inequality for the arc cosine. -/
theorem arccos_le_mul_sqrt {a : ℝ} (h0 : 0 ≤ a) :
    arccos a ≤ π / 2 * √(1 - a ^ 2) := by
  have h := mul_le_sin (arccos_nonneg a) (arccos_le_pi_div_two.2 h0)
  rw [sin_arccos] at h
  have hπ := pi_pos
  calc arccos a = π / 2 * (2 / π * arccos a) := by field_simp
    _ ≤ π / 2 * √(1 - a ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)

theorem arccos_le_four_pi_mul {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    arccos a ≤ 4 * π * (1 - strandRadius a) := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · rw [arccos_one, strandRadius_of_one (by norm_num)]
    norm_num
  have hsq : a ^ 2 < 1 := by nlinarith
  have hy : 0 < 1 - a ^ 2 := by linarith
  set L := -log (1 - a ^ 2) with hL
  have hL0 : 0 ≤ L := by
    rw [hL, neg_nonneg]
    exact log_nonpos hy.le (by linarith [sq_nonneg a])
  have hs : √(1 - a ^ 2) = (Real.exp (L / 2))⁻¹ := by
    rw [← exp_neg, sqrt_eq_iff_eq_sq hy.le (exp_nonneg _), ← exp_nat_mul, hL]
    conv_lhs => rw [← exp_log hy]
    push_cast
    ring_nf
  have hexp : 1 + L / 2 ≤ Real.exp (L / 2) := by linarith [add_one_le_exp (L / 2)]
  have h1' : 1 - strandRadius a = 1 / (2 * (1 + L)) := by
    rw [strandRadius, if_pos hsq, hL]
    ring_nf
  rw [h1']
  have hπ := pi_pos
  calc arccos a ≤ π / 2 * (Real.exp (L / 2))⁻¹ := hs ▸ arccos_le_mul_sqrt h0
    _ ≤ π / 2 * (1 + L / 2)⁻¹ := by gcongr
    _ ≤ 4 * π * (1 / (2 * (1 + L))) := by
      field_simp
      nlinarith

/-- The lag is small where the strands are close to the boundary of the body. -/
theorem abs_twistLag_le (u : Circle) :
    |twistLag u| ≤ 4 * π * (1 - strandRadius (u : ℂ).re) := by
  set a := (u : ℂ).re with ha
  have hs := circle_re_sq_add_im_sq u
  have ha1 : a ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (u : ℂ).im]))
  have habs : |twistLag u| = |π * twistShare a - arccos a| := by
    unfold twistLag
    split_ifs
    · rfl
    · rw [abs_neg]
  rw [habs]
  rcases le_or_gt (1 / 2) a with h | h
  · rw [twistShare_of_half_le h, mul_zero, zero_sub, abs_neg, abs_of_nonneg (arccos_nonneg a)]
    exact arccos_le_four_pi_mul (by linarith) ha1.2
  rcases le_or_gt a (-(1 / 2)) with h' | h'
  · rw [twistShare_of_le_neg_half h', mul_one, ← arccos_neg, abs_of_nonneg (arccos_nonneg _),
      ← strandRadius_neg]
    exact arccos_le_four_pi_mul (by linarith) (by linarith [ha1.1])
  · have hπ := pi_pos
    have hS0 : 0 ≤ π * twistShare a := mul_nonneg hπ.le (smoothTransition.nonneg _)
    have hS1 : π * twistShare a ≤ π :=
      mul_le_of_le_one_right hπ.le (smoothTransition.le_one _)
    have hle : |π * twistShare a - arccos a| ≤ π :=
      abs_le.2 ⟨by linarith [arccos_le_pi a], by linarith [arccos_nonneg a]⟩
    have hy : 3 / 4 ≤ 1 - a ^ 2 := by nlinarith
    have hsq : a ^ 2 < 1 := by linarith
    have hlog : -(1 / 3 : ℝ) ≤ log (1 - a ^ 2) := by
      have := one_sub_inv_le_log_of_pos (show 0 < 1 - a ^ 2 by linarith)
      have h34 : (1 - a ^ 2)⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hy
      norm_num at h34
      linarith
    have hlog0 : log (1 - a ^ 2) ≤ 0 := log_nonpos (by linarith) (by linarith [sq_nonneg a])
    have h38 : (3 / 8 : ℝ) ≤ 1 / (2 * (1 - log (1 - a ^ 2))) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [strandRadius, if_pos hsq, sub_sub_cancel]
    calc |π * twistShare a - arccos a| ≤ π := hle
      _ ≤ 4 * π * (3 / 8) := by linarith
      _ ≤ 4 * π * (1 / (2 * (1 - log (1 - a ^ 2)))) := by gcongr

end Knot.PretzelCover
