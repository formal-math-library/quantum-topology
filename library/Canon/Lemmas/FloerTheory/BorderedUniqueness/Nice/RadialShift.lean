/-
The punctured surface as the outside of a closed disc at the puncture.
-/
import Canon.Lemmas.BorderedFloer.Gluing.RadialPush

/-!
# Shifting along the radii

A bordered diagram without its puncture is homeomorphic to the surface without the closed disc of
radius `1/2` at the puncture, by a map along the radii that is the identity outside the radius
`ρ`.  It keeps every set made of radii and every set outside the radius `ρ`.

## Main definitions

* `FloerTheory.BorderedUniqueness.Nice.shiftHomeomorph`: the homeomorphism.

## Main results

* `FloerTheory.BorderedUniqueness.Nice.isPreconnected_outer`: outside the closed disc a connected
  set off curves made of radii stays connected.
-/

open Set Metric BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness.Nice

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z) {ρ : ℝ}

/-- The factor that carries the radius `r` to the larger of `r` and `1/2 + r (ρ - 1/2)/ρ`. -/
def shiftScale (ρ r : ℝ) : ℝ := max 1 (1 / (2 * r) + (ρ - 1 / 2) / ρ)

/-- The factor of the inverse radial map. -/
def unshiftScale (ρ r : ℝ) : ℝ := min 1 ((1 - 1 / (2 * r)) * (ρ / (ρ - 1 / 2)))

open Classical in
/-- The map along the radii out of the disc of radius `1/2`. -/
def shift (ρ : ℝ) (x : H.Surface) : H.Surface :=
  if x ∈ H.endChart.source then
    H.endChart.symm ((shiftScale ρ ‖H.endChart x‖ : ℂ) * H.endChart x)
  else x

open Classical in
/-- The inverse map along the radii. -/
def unshift (ρ : ℝ) (x : H.Surface) : H.Surface :=
  if x ∈ H.endChart.source then
    H.endChart.symm ((unshiftScale ρ ‖H.endChart x‖ : ℂ) * H.endChart x)
  else x

/-- From the radius `ρ` on the factor is one. -/
theorem shiftScale_of_le (hρ : 1 / 2 < ρ) {r : ℝ} (hr : ρ ≤ r) : shiftScale ρ r = 1 := by
  refine max_eq_left ?_
  have : 1 / (2 * r) ≤ 1 / (2 * ρ) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have : 1 / (2 * ρ) + (ρ - 1 / 2) / ρ = 1 := by field_simp; ring
  linarith

/-- Up to the radius `ρ` the radius is affine. -/
theorem mul_shiftScale (hρ : 1 / 2 < ρ) {r : ℝ} (hr : r ∈ Ioc 0 ρ) :
    r * shiftScale ρ r = 1 / 2 + r * ((ρ - 1 / 2) / ρ) := by
  have h1 : 1 / (2 * ρ) ≤ 1 / (2 * r) :=
    one_div_le_one_div_of_le (by linarith [hr.1]) (by linarith [hr.2])
  have h2 : 1 / (2 * ρ) + (ρ - 1 / 2) / ρ = 1 := by field_simp; ring
  rw [shiftScale, max_eq_right (by linarith), mul_add]
  congr 1
  field_simp [hr.1.ne']

/-- The pushed radius is above `1/2`. -/
theorem lt_mul_shiftScale (hρ : 1 / 2 < ρ) {r : ℝ} (hr : 0 < r) :
    1 / 2 < r * shiftScale ρ r ∧ r * shiftScale ρ r ≤ max r ρ := by
  have hpos : 0 < (ρ - 1 / 2) / ρ := div_pos (by linarith) (by linarith)
  rcases le_total r ρ with h | h
  · rw [mul_shiftScale hρ ⟨hr, h⟩]
    refine ⟨by nlinarith, le_max_of_le_right ?_⟩
    have : ρ * ((ρ - 1 / 2) / ρ) = ρ - 1 / 2 := by field_simp
    nlinarith
  · rw [shiftScale_of_le hρ h, mul_one]
    exact ⟨by linarith, le_max_left _ _⟩

/-- The inverse factor, below and above the radius `ρ`. -/
theorem unshiftScale_eq (hρ : 1 / 2 < ρ) {r : ℝ} (hr : 1 / 2 < r) :
    (r ≤ ρ → r * unshiftScale ρ r = (r - 1 / 2) * (ρ / (ρ - 1 / 2))) ∧
      (ρ ≤ r → unshiftScale ρ r = 1) := by
  have hρ' : 0 < ρ - 1 / 2 := by linarith
  have hk : (1 - 1 / (2 * ρ)) * (ρ / (ρ - 1 / 2)) = 1 := by
    rw [← mul_div_assoc, div_eq_one_iff_eq hρ'.ne']
    field_simp [(show ρ ≠ 0 by linarith)]
    try ring
  have hnn : 0 ≤ ρ / (ρ - 1 / 2) := div_nonneg (by linarith) hρ'.le
  constructor <;> intro h
  · have : 1 / (2 * ρ) ≤ 1 / (2 * r) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    rw [unshiftScale, min_eq_right (by nlinarith), ← mul_assoc]
    congr 1
    field_simp [(show r ≠ 0 by linarith)]
  · have : 1 / (2 * r) ≤ 1 / (2 * ρ) := one_div_le_one_div_of_le (by linarith) (by linarith)
    exact min_eq_left (by nlinarith)

/-- The two factors undo one another. -/
theorem unshiftScale_mul (hρ : 1 / 2 < ρ) {r : ℝ} (hr : 0 < r) :
    unshiftScale ρ (r * shiftScale ρ r) * shiftScale ρ r = 1 := by
  obtain ⟨h1, h2⟩ := lt_mul_shiftScale hρ hr
  obtain ⟨hlow, hhigh⟩ := unshiftScale_eq hρ h1
  rcases le_total r ρ with h | h
  · rw [max_eq_right h] at h2
    have h3 := hlow h2
    have h4 : (r * shiftScale ρ r - 1 / 2) * (ρ / (ρ - 1 / 2)) = r := by
      rw [mul_shiftScale hρ ⟨hr, h⟩, add_sub_cancel_left, mul_assoc, div_mul_div_cancel₀
        (by linarith : ρ ≠ 0), div_self (by linarith : ρ - 1 / 2 ≠ 0), mul_one]
    rw [h4, mul_assoc] at h3
    have h5 := mul_left_cancel₀ hr.ne' (h3.trans (mul_one r).symm)
    linarith
  · rw [shiftScale_of_le hρ h, mul_one, mul_one]
    rw [shiftScale_of_le hρ h, mul_one] at hhigh
    exact hhigh h

/-- Beyond the radius `1/2` the inverse factor is positive. -/
theorem unshiftScale_pos (hρ : 1 / 2 < ρ) {r : ℝ} (hr : 1 / 2 < r) : 0 < unshiftScale ρ r := by
  refine lt_min one_pos (mul_pos ?_ (div_pos (by linarith) (by linarith)))
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

/-- The factors undo one another in the other order too. -/
theorem shiftScale_mul (hρ : 1 / 2 < ρ) {r : ℝ} (hr : 1 / 2 < r) :
    shiftScale ρ (r * unshiftScale ρ r) * unshiftScale ρ r = 1 := by
  obtain ⟨hlow, hhigh⟩ := unshiftScale_eq hρ hr
  rcases le_total ρ r with h | h
  · rw [hhigh h, mul_one, mul_one, shiftScale_of_le hρ h]
  · have hu := hlow h
    have hρ' : 0 < ρ - 1 / 2 := by linarith
    have hpos : 0 < r * unshiftScale ρ r := mul_pos (by linarith) (unshiftScale_pos hρ hr)
    have hle : r * unshiftScale ρ r ≤ ρ := by
      rw [hu, ← mul_div_assoc, div_le_iff₀ hρ']
      nlinarith
    have key : r * unshiftScale ρ r * shiftScale ρ (r * unshiftScale ρ r) = r := by
      rw [mul_shiftScale hρ ⟨hpos, hle⟩, hu, mul_assoc, div_mul_div_cancel₀ hρ'.ne',
        div_self (by linarith : ρ ≠ 0), mul_one]
      ring
    rw [mul_assoc] at key
    have := mul_left_cancel₀ (show r ≠ 0 by linarith) (key.trans (mul_one r).symm)
    linarith

/-- The closed disc of radius `r < 1` in the chart is closed. -/
theorem isClosed_disc {r : ℝ} (hr : r < 1) : IsClosed (H.endChart.symm '' closedBall 0 r) :=
  ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
    (H.endChart.continuousOn_symm.mono (by
      rw [H.endChart_spec.2.2.1]; exact closedBall_subset_ball hr))).isClosed

/-- A point of the chart is in the image of a closed disc exactly when its radius is that
small. -/
theorem mem_disc_iff {x : H.Surface} (hx : x ∈ H.endChart.source) {r : ℝ} (hr : r < 1) :
    x ∈ H.endChart.symm '' closedBall 0 r ↔ ‖H.endChart x‖ ≤ r := by
  refine ⟨?_, fun h => ⟨_, mem_closedBall_zero_iff.2 h, H.endChart.left_inv hx⟩⟩
  rintro ⟨w, hw, rfl⟩
  rw [mem_closedBall_zero_iff] at hw
  rwa [H.endChart.right_inv (mem_endChart_target H (hw.trans_lt hr))]

/-- Outside the closed disc of radius `1/2` the radius is above `1/2`. -/
theorem half_lt_norm {x : H.Surface} (hx : x ∈ H.endChart.source)
    (h : x ∈ (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ) : 1 / 2 < ‖H.endChart x‖ :=
  not_le.1 fun h' => h ((mem_disc_iff H hx (by norm_num)).2 h')

/-- The coordinate of a shifted point. -/
theorem shift_spec (hρ : ρ ∈ Ioo (1 / 2) 1) {x : H.Surface} (hs : x ∈ H.endChart.source)
    (hne : x ≠ H.puncture) :
    (shiftScale ρ ‖H.endChart x‖ : ℂ) * H.endChart x ∈ ball 0 1 ∧
      shift H ρ x ∈ H.endChart.source ∧
      H.endChart (shift H ρ x) = (shiftScale ρ ‖H.endChart x‖ : ℂ) * H.endChart x ∧
      ‖H.endChart (shift H ρ x)‖ = ‖H.endChart x‖ * shiftScale ρ ‖H.endChart x‖ := by
  have hn : 0 < ‖H.endChart x‖ := norm_pos_iff.2 (chart_ne_zero H hs hne)
  have hlt : ‖H.endChart x‖ < 1 :=
    mem_ball_zero_iff.1 (H.endChart_spec.2.2.1 ▸ H.endChart.map_source hs)
  have hnorm : ‖(shiftScale ρ ‖H.endChart x‖ : ℂ) * H.endChart x‖ =
      ‖H.endChart x‖ * shiftScale ρ ‖H.endChart x‖ := by
    have h0 : 0 ≤ shiftScale ρ ‖H.endChart x‖ := zero_le_one.trans (le_max_left _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, mul_comm]
  have hb : ‖(shiftScale ρ ‖H.endChart x‖ : ℂ) * H.endChart x‖ < 1 :=
    hnorm ▸ (lt_mul_shiftScale hρ.1 hn).2.trans_lt (max_lt hlt hρ.2)
  have ht := mem_endChart_target H hb
  refine ⟨mem_ball_zero_iff.2 hb, ?_, ?_, ?_⟩
  · rw [shift, if_pos hs]; exact H.endChart.map_target ht
  · rw [shift, if_pos hs, H.endChart.right_inv ht]
  · rw [shift, if_pos hs, H.endChart.right_inv ht, hnorm]

/-- The coordinate of an unshifted point. -/
theorem unshift_spec (hρ : ρ ∈ Ioo (1 / 2) 1) {x : H.Surface} (hs : x ∈ H.endChart.source)
    (h : x ∈ (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ) :
    unshift H ρ x ∈ H.endChart.source ∧
      H.endChart (unshift H ρ x) = (unshiftScale ρ ‖H.endChart x‖ : ℂ) * H.endChart x ∧
      ‖H.endChart (unshift H ρ x)‖ = ‖H.endChart x‖ * unshiftScale ρ ‖H.endChart x‖ ∧
      unshift H ρ x ≠ H.puncture := by
  have hlt : ‖H.endChart x‖ < 1 :=
    mem_ball_zero_iff.1 (H.endChart_spec.2.2.1 ▸ H.endChart.map_source hs)
  have hlo := half_lt_norm H hs h
  have hu := unshiftScale_pos hρ.1 hlo
  have hnorm : ‖(unshiftScale ρ ‖H.endChart x‖ : ℂ) * H.endChart x‖ =
      ‖H.endChart x‖ * unshiftScale ρ ‖H.endChart x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le, mul_comm]
  have ht := mem_endChart_target H (z := (unshiftScale ρ ‖H.endChart x‖ : ℂ) * H.endChart x)
    (hnorm ▸ (mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _)).trans_lt hlt)
  have hex : unshift H ρ x =
      H.endChart.symm ((unshiftScale ρ ‖H.endChart x‖ : ℂ) * H.endChart x) := if_pos hs
  rw [hex]
  refine ⟨H.endChart.map_target ht, H.endChart.right_inv ht,
    by rw [H.endChart.right_inv ht, hnorm], fun e => ?_⟩
  have h0 := congrArg H.endChart e
  rw [H.endChart.right_inv ht, H.endChart_spec.2.1, ← norm_eq_zero, hnorm] at h0
  nlinarith

/-- Outside the radius `ρ` nothing moves. -/
theorem shift_of_notMem (hρ : 1 / 2 < ρ) {x : H.Surface}
    (hx : x ∉ H.endChart.symm '' ball 0 ρ) : shift H ρ x = x := by
  by_cases hs : x ∈ H.endChart.source
  · have hn : ρ ≤ ‖H.endChart x‖ := not_lt.1 fun h =>
      hx ⟨_, mem_ball_zero_iff.2 h, H.endChart.left_inv hs⟩
    rw [shift, if_pos hs, shiftScale_of_le hρ hn, Complex.ofReal_one, one_mul,
      H.endChart.left_inv hs]
  · rw [shift, if_neg hs]

/-- Outside the closed disc of radius `1/2` lie the shifted points. -/
theorem shift_mem (hρ : ρ ∈ Ioo (1 / 2) 1) {x : H.Surface} (hne : x ≠ H.puncture) :
    shift H ρ x ∈ (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ := by
  by_cases hs : x ∈ H.endChart.source
  · obtain ⟨-, h1, -, h2⟩ := shift_spec H hρ hs hne
    refine fun h => ((mem_disc_iff H h1 (by norm_num)).1 h).not_gt ?_
    rw [h2]
    exact (lt_mul_shiftScale hρ.1 (norm_pos_iff.2 (chart_ne_zero H hs hne))).1
  · rw [shift, if_neg hs]
    exact notMem_disc H hs (closedBall_subset_ball (by norm_num))

/-- The shift is continuous off the puncture. -/
theorem continuousOn_shift (hρ : ρ ∈ Ioo (1 / 2) 1) :
    ContinuousOn (shift H ρ) {H.puncture}ᶜ := by
  intro x hne
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hs : x ∈ H.endChart.source
  · have hz := chart_ne_zero H hs hne
    have h1 : ContinuousAt (fun w : ℂ => (shiftScale ρ ‖w‖ : ℂ) * w) (H.endChart x) := by
      simp only [shiftScale]
      fun_prop (disch := simp [hz])
    refine ((ContinuousAt.comp_of_eq (H.endChart.continuousAt_symm (mem_endChart_target H
      (mem_ball_zero_iff.1 (shift_spec H hρ hs hne).1))) h1 rfl).comp
        (H.endChart.continuousAt hs)).congr ?_
    filter_upwards [H.endChart.open_source.mem_nhds hs] with y hy
    simp [shift, hy]
  · refine continuousAt_id.congr ?_
    filter_upwards [(isClosed_disc H hρ.2).isOpen_compl.mem_nhds
      (notMem_disc H hs (closedBall_subset_ball hρ.2))] with y hy
    exact (shift_of_notMem H hρ.1 fun h => hy (image_mono ball_subset_closedBall h)).symm

/-- The inverse is continuous outside the closed disc of radius `1/2`. -/
theorem continuousOn_unshift (hρ : ρ ∈ Ioo (1 / 2) 1) :
    ContinuousOn (unshift H ρ) (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hs : x ∈ H.endChart.source
  · obtain ⟨h0, h1, -, -⟩ := unshift_spec H hρ hs hx
    have hz : H.endChart x ≠ 0 := fun e => by
      have := half_lt_norm H hs hx
      rw [e, norm_zero] at this
      linarith
    have h2 : ContinuousAt (fun w : ℂ => (unshiftScale ρ ‖w‖ : ℂ) * w) (H.endChart x) := by
      simp only [unshiftScale]
      fun_prop (disch := simp [hz])
    have h3 := H.endChart.map_source h0
    rw [h1] at h3
    refine ((ContinuousAt.comp_of_eq (H.endChart.continuousAt_symm h3) h2 rfl).comp
      (H.endChart.continuousAt hs)).congr ?_
    filter_upwards [H.endChart.open_source.mem_nhds hs] with y hy
    simp [unshift, hy]
  · refine continuousAt_id.congr ?_
    filter_upwards [(isClosed_disc H hρ.2).isOpen_compl.mem_nhds
      (notMem_disc H hs (closedBall_subset_ball hρ.2))] with y hy
    by_cases hys : y ∈ H.endChart.source
    · have hn : ρ < ‖H.endChart y‖ :=
        not_le.1 fun h => hy ((mem_disc_iff H hys hρ.2).2 h)
      have hu : unshiftScale ρ ‖H.endChart y‖ = 1 := by
        have := shiftScale_mul hρ.1 (r := ‖H.endChart y‖) (hρ.1.trans hn)
        have h1 := unshiftScale_mul hρ.1 (r := ‖H.endChart y‖)
          (by linarith [hρ.1] : 0 < ‖H.endChart y‖)
        rwa [shiftScale_of_le hρ.1 hn.le, mul_one, mul_one] at h1
      rw [id, unshift, if_pos hys, hu, Complex.ofReal_one, one_mul, H.endChart.left_inv hys]
    · rw [id, unshift, if_neg hys]

/-- An unshifted point is not the puncture. -/
theorem unshift_ne (hρ : ρ ∈ Ioo (1 / 2) 1) {x : H.Surface}
    (hx : x ∈ (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ) : unshift H ρ x ≠ H.puncture := by
  by_cases hs : x ∈ H.endChart.source
  · exact (unshift_spec H hρ hs hx).2.2.2
  · rw [unshift, if_neg hs]
    exact fun h => hs (h.symm ▸ H.endChart_spec.1)

/-- **The punctured surface is the outside of the closed disc of radius `1/2`.** -/
def shiftHomeomorph (hρ : ρ ∈ Ioo (1 / 2) 1) :
    ({H.puncture}ᶜ : Set H.Surface) ≃ₜ
      ((H.endChart.symm '' closedBall 0 (1 / 2))ᶜ : Set H.Surface) where
  toFun x := ⟨shift H ρ x, shift_mem H hρ x.2⟩
  invFun x := ⟨unshift H ρ x, unshift_ne H hρ x.2⟩
  left_inv x := Subtype.ext (by
    show unshift H ρ (shift H ρ x) = x
    by_cases hs : (x : H.Surface) ∈ H.endChart.source
    · obtain ⟨-, h1, h2, h3⟩ := shift_spec H hρ hs x.2
      rw [unshift, if_pos h1, h3, h2, ← mul_assoc, ← Complex.ofReal_mul,
        unshiftScale_mul hρ.1 (norm_pos_iff.2 (chart_ne_zero H hs x.2)), Complex.ofReal_one,
        one_mul, H.endChart.left_inv hs]
    · rw [shift, if_neg hs, unshift, if_neg hs])
  right_inv x := Subtype.ext (by
    show shift H ρ (unshift H ρ x) = x
    by_cases hs : (x : H.Surface) ∈ H.endChart.source
    · obtain ⟨h1, h2, h3, -⟩ := unshift_spec H hρ hs x.2
      rw [shift, if_pos h1, h3, h2, ← mul_assoc, ← Complex.ofReal_mul,
        shiftScale_mul hρ.1 (half_lt_norm H hs x.2), Complex.ofReal_one, one_mul,
        H.endChart.left_inv hs]
    · rw [unshift, if_neg hs, shift, if_neg hs])
  continuous_toFun := (continuousOn_shift H hρ).domRestrict.subtype_mk fun x => shift_mem H hρ x.2
  continuous_invFun :=
    (continuousOn_unshift H hρ).domRestrict.subtype_mk fun x => unshift_ne H hρ x.2

/-- The shift keeps every set made of radii. -/
theorem shift_mem_iff (hρ : ρ ∈ Ioo (1 / 2) 1) {A : Set H.Surface} (hA : IsRadial H A)
    {x : H.Surface} (hne : x ≠ H.puncture) : shift H ρ x ∈ A ↔ x ∈ A := by
  by_cases hs : x ∈ H.endChart.source
  · obtain ⟨hb, -, -, -⟩ := shift_spec H hρ hs hne
    have h := hA _ (H.endChart_spec.2.2.1 ▸ H.endChart.map_source hs) (chart_ne_zero H hs hne) _
      (zero_lt_one.trans_le (le_max_left _ _)) hb
    rw [H.endChart.left_inv hs] at h
    rw [shift, if_pos hs]
    exact h
  · rw [shift, if_neg hs]

/-- Outside the closed disc of radius `1/2` a set off curves made of radii is connected if it is
so on the punctured surface. -/
theorem isPreconnected_outer {A : Set H.Surface} (hA : IsRadial H A)
    (hU : IsPreconnected ({H.puncture} ∪ A)ᶜ) :
    IsPreconnected ((H.endChart.symm '' closedBall 0 (1 / 2))ᶜ \ A) := by
  have hρ : (3 / 4 : ℝ) ∈ Ioo (1 / 2) 1 := ⟨by norm_num, by norm_num⟩
  have h : shift H (3 / 4) '' ({H.puncture} ∪ A)ᶜ =
      (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ \ A := by
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hne : x ≠ H.puncture := fun h => hx (.inl h)
      exact ⟨shift_mem H hρ hne, fun h => hx (.inr ((shift_mem_iff H hρ hA hne).1 h))⟩
    · obtain ⟨⟨x, hx⟩, hxy⟩ := (shiftHomeomorph H hρ).surjective ⟨y, hy.1⟩
      have hxy' : shift H (3 / 4) x = y := congrArg Subtype.val hxy
      refine ⟨x, ?_, hxy'⟩
      rintro (h | h)
      · exact hx h
      · exact hy.2 (hxy' ▸ (shift_mem_iff H hρ hA hx).2 h)
  rw [← h]
  exact hU.image _ ((continuousOn_shift H hρ).mono fun x hx h => hx (.inl h))

end FloerTheory.BorderedUniqueness.Nice
