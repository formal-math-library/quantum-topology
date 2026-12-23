/-
The complement of a coloured curve: its covering by the curtain charts, and two loops that do not
commute up to homotopy when more than one colour is used.
-/
import Canon.Lemmas.Knot.ColouredCurve
import Canon.Lemmas.Topology.PotentialCovering
import Mathlib.Analysis.Convex.PathConnected

/-!
# The complement of a coloured curve

Let `C` be a `Knot.ColouredCurve`.  The potentials of the curtain charts of `C` glue to a covering
of the complement of `C` with fibre `ℤ/N`, on which a small loop around a strand of colour `a`
acts by the reflection `s ↦ 2 a - s`.  If `C` uses two different colours, two such loops act by
reflections that do not commute, so the loops do not commute up to homotopy: the fundamental
group of the complement is not commutative.

* `Knot.ColouredCurve.IsChart.jump_two`, `Knot.ColouredCurve.IsChart.jump`: near a point `y` of a
  chart at `x`, the potential at `x` is the potential at `y` times the value at `y` of the
  potential at `x`.
* `Knot.ColouredCurve.exists_generic`: just after every time there is a time at which the curve
  is straight and alone on its vertical line.
* `Knot.ColouredCurve.atlas`: the cover of the complement by the upper region and the boxes of
  the charts, with their potentials.
* `Knot.ColouredCurve.joinedIn_upper`: the upper region is path connected.
* `Knot.ColouredCurve.exists_meridian`: a path inside a box, between two points of the upper
  region, across the curtain of a strand.
* `Knot.ColouredCurve.exists_not_commute`: if the curve uses two colours, two loops of its
  complement do not commute up to homotopy.
-/

namespace Knot

open Set Topology

namespace ColouredCurve

namespace IsChart

variable {N : ℕ} {C : ColouredCurve N} {x y : ℂ × ℝ} {r S : ℝ}

/-- A point of the chart whose shadow lies on the line of a straight strand through the centre
line lies on the vertical line of a point of that strand. -/
theorem line_mem (h : C.IsChart x r S) (hy1 : ‖y.1 - x.1‖ < r) {t μ : ℝ}
    (ht : (C.curve t).1 = x.1) (hs : C.bwd t = -C.fwd t) (e : y.1 - x.1 = μ • (C.fwd t).1) :
    |μ| < S ∧ (C.curve (t + μ)).1 = y.1 := by
  obtain ⟨hstr, hrf, -⟩ := h.straight t ht
  have hpos : 0 < ‖(C.fwd t).1‖ := norm_pos_iff.2 (C.fwd_ne t)
  have hμS : |μ| < S := by
    rw [e, norm_smul, Real.norm_eq_abs] at hy1
    by_contra hge
    push Not at hge
    nlinarith
  refine ⟨hμS, ?_⟩
  rw [hstr.fst_signed hs hμS, ht, ← e]
  ring

/-- The jump of the potential of a chart with two strands above its centre. -/
theorem jump_two (h : C.IsChart x r S) (hy1 : ‖y.1 - x.1‖ < r) (hy2 : |y.2 - x.2| < r)
    {t₁ t₂ : ℝ} (ht₁ : C.Above x t₁) (ht₂ : C.Above x t₂)
    (hlt : (C.curve t₂).2 < (C.curve t₁).2) :
    ∀ᶠ y' in 𝓝 y, C.pot x y' = C.pot y y' * C.pot x y := by
  obtain ⟨hs₂, hs₁, hκ, hc1, hfox, hall⟩ := C.crossing t₂ t₁ (ht₂.1.trans ht₁.1.symm) hlt
  obtain ⟨hstr₁, -, -⟩ := h.straight t₁ ht₁.1
  obtain ⟨hstr₂, -, -⟩ := h.straight t₂ ht₂.1
  set κ := complexDet (C.fwd t₁).1 (C.fwd t₂).1 with hκdef
  have hκ' : complexDet (C.fwd t₂).1 (C.fwd t₁).1 = -κ := complexDet_comm _ _
  have hpx : ∀ y', C.pot x y' =
      (if complexDet (C.fwd t₁).1 (y'.1 - x.1) < 0 then colourRefl (C.colF t₁) else 1) *
        if complexDet (C.fwd t₂).1 (y'.1 - x.1) < 0 then
          colourRefl (if 0 < κ then C.colF t₂ else C.colB t₂) else 1 := by
    intro y'
    rw [C.pot_eq_pot2 ht₁ ht₂ hlt]
    have r1 := C.right_iff_of_bwd_eq hs₁ y'.1
    have r2 := C.right_iff_of_bwd_eq hs₂ y'.1
    rw [ht₁.1] at r1
    rw [ht₂.1] at r2
    exact C.pot2_eq_ite t₁ t₂ y'.1 r1 r2
  have hval₁ : ∀ σ : ℝ, complexDet (C.fwd t₁).1 (x.1 + σ • (C.fwd t₂).1 - x.1) = σ * κ := by
    intro σ
    rw [add_sub_cancel_left, complexDet_smul_right]
  have hval₂ : ∀ σ : ℝ, complexDet (C.fwd t₂).1 (x.1 + σ • (C.fwd t₁).1 - x.1) = -(σ * κ) := by
    intro σ
    rw [add_sub_cancel_left, complexDet_smul_right, hκ']
    ring
  have hval₁' : ∀ σ : ℝ, complexDet (C.fwd t₁).1 (x.1 + σ • (C.fwd t₁).1 - x.1) = 0 := by
    intro σ
    rw [add_sub_cancel_left, complexDet_smul_right, complexDet_self, mul_zero]
  have hval₂' : ∀ σ : ℝ, complexDet (C.fwd t₂).1 (x.1 + σ • (C.fwd t₂).1 - x.1) = 0 := by
    intro σ
    rw [add_sub_cancel_left, complexDet_smul_right, complexDet_self, mul_zero]
  by_cases hyx : y.1 = x.1
  · -- on the vertical line through the centre
    have hab₁ : C.Above y t₁ :=
      (h.above_iff hy1 hy2 ht₁.1 (by simpa using h.span_pos) (ht₁.1.trans hyx.symm)).2 ht₁
    have hab₂ : C.Above y t₂ :=
      (h.above_iff hy1 hy2 ht₂.1 (by simpa using h.span_pos) (ht₂.1.trans hyx.symm)).2 ht₂
    refine Filter.Eventually.of_forall fun y' => ?_
    have e1 : C.pot x y = 1 := by
      rw [hpx, hyx, sub_self, complexDet_zero_right, complexDet_zero_right, if_neg (lt_irrefl _),
        if_neg (lt_irrefl _), mul_one]
    rw [e1, mul_one, C.pot_eq_pot2 hab₁ hab₂ hlt, C.pot_eq_pot2 ht₁ ht₂ hlt]
  by_cases hab : ∃ t', C.Above y t'
  · obtain ⟨t', hab'⟩ := hab
    obtain ⟨n, σ, hσ, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := h.above_cases_two hy1 ht₁ ht₂ hlt hab'
    · -- below the upper strand
      have hσ0 : σ ≠ 0 := by
        rintro rfl
        rw [zero_smul, add_zero] at h4
        exact hyx h4
      have hab₀ : C.Above y (t₁ + σ) := by
        rw [h3, C.above_add_int_mul] at hab'
        exact hab'
      have hu : ∀ t'', C.Above y t'' → ∃ m : ℤ, t'' = t₁ + σ + m * C.period := by
        intro t'' hab''
        obtain ⟨m, σ', -, ⟨h3', h4'⟩ | ⟨h3', h4'⟩⟩ := h.above_cases_two hy1 ht₁ ht₂ hlt hab''
        · have e : (σ' - σ) • (C.fwd t₁).1 = 0 := by
            rw [sub_smul, sub_eq_zero]
            exact add_left_cancel (h4'.symm.trans h4)
          have e2 : σ' = σ := by
            rcases smul_eq_zero.1 e with h' | h'
            · linarith
            · exact absurd h' (C.fwd_ne t₁)
          exact ⟨m, by rw [h3', e2]⟩
        · exfalso
          have e : σ' • (C.fwd t₂).1 = σ • (C.fwd t₁).1 := add_left_cancel (h4'.symm.trans h4)
          have e2 : σ' * κ = 0 := by
            have := congrArg (complexDet (C.fwd t₁).1) e
            rw [complexDet_smul_right, complexDet_smul_right, complexDet_self, mul_zero] at this
            exact this
          rcases mul_eq_zero.1 e2 with h' | h'
          · rw [h', zero_smul] at e
            rcases smul_eq_zero.1 e.symm with h'' | h''
            · exact hσ0 h''
            · exact C.fwd_ne t₁ h''
          · exact hκ h'
      have e1 : ∀ y', C.pot y y' =
          if complexDet (C.fwd t₁).1 (y'.1 - x.1) < 0 then colourRefl (C.colF t₁) else 1 := fun y' => by
        rw [C.pot_eq_pot1 hab₀ hu, hstr₁.pot1_signed hs₁ hσ hσ0, ht₁.1, hc1, ite_self]
      have e2 : C.pot x y = if complexDet (C.fwd t₂).1 (y.1 - x.1) < 0 then
          colourRefl (if 0 < κ then C.colF t₂ else C.colB t₂) else 1 := by
        rw [hpx, h4, hval₁', if_neg (lt_irrefl _), one_mul]
      have hne : complexDet (C.fwd t₂).1 (y.1 - x.1) ≠ 0 := by
        rw [h4, hval₂]
        exact neg_ne_zero.2 (mul_ne_zero hσ0 hκ)
      filter_upwards [(continuous_fst.tendsto y).eventually (eventually_complexDet_lt_iff _ _ hne)]
        with y' hy'
      rw [hpx, e1, e2]
      congr 1
      exact if_congr hy' rfl rfl
    · -- below the lower strand
      have hσ0 : σ ≠ 0 := by
        rintro rfl
        rw [zero_smul, add_zero] at h4
        exact hyx h4
      have hab₀ : C.Above y (t₂ + σ) := by
        rw [h3, C.above_add_int_mul] at hab'
        exact hab'
      have hu : ∀ t'', C.Above y t'' → ∃ m : ℤ, t'' = t₂ + σ + m * C.period := by
        intro t'' hab''
        obtain ⟨m, σ', -, ⟨h3', h4'⟩ | ⟨h3', h4'⟩⟩ := h.above_cases_two hy1 ht₁ ht₂ hlt hab''
        · exfalso
          have e : σ' • (C.fwd t₁).1 = σ • (C.fwd t₂).1 := add_left_cancel (h4'.symm.trans h4)
          have e2 : σ * κ = 0 := by
            have := congrArg (complexDet (C.fwd t₁).1) e
            rw [complexDet_smul_right, complexDet_smul_right, complexDet_self, mul_zero] at this
            exact this.symm
          rcases mul_eq_zero.1 e2 with h' | h'
          · exact hσ0 h'
          · exact hκ h'
        · have e : (σ' - σ) • (C.fwd t₂).1 = 0 := by
            rw [sub_smul, sub_eq_zero]
            exact add_left_cancel (h4'.symm.trans h4)
          have e2 : σ' = σ := by
            rcases smul_eq_zero.1 e with h' | h'
            · linarith
            · exact absurd h' (C.fwd_ne t₂)
          exact ⟨m, by rw [h3', e2]⟩
      have e1 : ∀ y', C.pot y y' = if complexDet (C.fwd t₂).1 (y'.1 - x.1) < 0 then
          colourRefl (if 0 < σ then C.colF t₂ else C.colB t₂) else 1 := fun y' => by
        rw [C.pot_eq_pot1 hab₀ hu, hstr₂.pot1_signed hs₂ hσ hσ0, ht₂.1]
      have e2 : C.pot x y =
          if complexDet (C.fwd t₁).1 (y.1 - x.1) < 0 then colourRefl (C.colF t₁) else 1 := by
        rw [hpx, h4, hval₂', if_neg (lt_irrefl _), mul_one]
      have hP : complexDet (C.fwd t₁).1 (y.1 - x.1) < 0 ↔ σ * κ < 0 := by rw [h4, hval₁]
      have hne : complexDet (C.fwd t₁).1 (y.1 - x.1) ≠ 0 := by
        rw [h4, hval₁]
        exact mul_ne_zero hσ0 hκ
      filter_upwards [(continuous_fst.tendsto y).eventually (eventually_complexDet_lt_iff _ _ hne)]
        with y' hy'
      rw [hpx, e1, e2]
      by_cases hP1 : σ * κ < 0
      · rw [if_pos (hy'.2 (hP.2 hP1)), if_pos (hP.2 hP1)]
        by_cases hP2 : complexDet (C.fwd t₂).1 (y'.1 - x.1) < 0
        · rw [if_pos hP2, if_pos hP2]
          apply colourRefl_mul_of_add
          rcases lt_or_gt_of_ne hκ with hk | hk
          · have hs : 0 < σ := by
              by_contra hle
              push Not at hle
              nlinarith
            rw [if_neg (not_lt.2 hk.le), if_pos hs]
            exact hfox
          · have hs : σ < 0 := by
              by_contra hle
              push Not at hle
              nlinarith
            rw [if_pos hk, if_neg (not_lt.2 hs.le), add_comm]
            exact hfox
        · rw [if_neg hP2, if_neg hP2, mul_one, one_mul]
      · rw [if_neg fun h' => hP1 (hP.1 (hy'.1 h')), if_neg fun h' => hP1 (hP.1 h'), one_mul,
          mul_one]
        have hpos : 0 < σ * κ := lt_of_le_of_ne (not_lt.1 hP1) (mul_ne_zero hσ0 hκ).symm
        have hb : (if 0 < κ then C.colF t₂ else C.colB t₂) =
            if 0 < σ then C.colF t₂ else C.colB t₂ := by
          rcases lt_or_gt_of_ne hκ with hk | hk
          · have hs : σ < 0 := by
              by_contra hle
              push Not at hle
              nlinarith
            rw [if_neg (not_lt.2 hk.le), if_neg (not_lt.2 hs.le)]
          · have hs : 0 < σ := by
              by_contra hle
              push Not at hle
              nlinarith
            rw [if_pos hk, if_pos hs]
        rw [hb]
  · -- no strand above `y`
    push Not at hab
    have e1 : ∀ y', C.pot y y' = 1 := C.pot_eq_one hab
    have hne₁ : complexDet (C.fwd t₁).1 (y.1 - x.1) ≠ 0 := by
      intro e
      obtain ⟨μ, hμ⟩ := exists_smul_of_complexDet_eq_zero (C.fwd_ne t₁) e
      obtain ⟨h2, h3⟩ := h.line_mem hy1 ht₁.1 hs₁ hμ
      refine hab (t₁ + μ) ((h.above_iff hy1 hy2 ht₁.1 ?_ h3).2 ht₁)
      rw [add_sub_cancel_left]
      exact h2
    have hne₂ : complexDet (C.fwd t₂).1 (y.1 - x.1) ≠ 0 := by
      intro e
      obtain ⟨μ, hμ⟩ := exists_smul_of_complexDet_eq_zero (C.fwd_ne t₂) e
      obtain ⟨h2, h3⟩ := h.line_mem hy1 ht₂.1 hs₂ hμ
      refine hab (t₂ + μ) ((h.above_iff hy1 hy2 ht₂.1 ?_ h3).2 ht₂)
      rw [add_sub_cancel_left]
      exact h2
    filter_upwards [(continuous_fst.tendsto y).eventually (eventually_complexDet_lt_iff _ _ hne₁),
      (continuous_fst.tendsto y).eventually (eventually_complexDet_lt_iff _ _ hne₂)] with y' hy₁ hy₂
    rw [hpx, hpx, e1, one_mul, if_congr hy₁ rfl rfl, if_congr hy₂ rfl rfl]


/-- The jump of the potential of a chart: near a point `y` of the chart at `x`, the potential at
`x` is the potential at `y` times the value at `y` of the potential at `x`. -/
theorem jump (h : C.IsChart x r S) (hy1 : ‖y.1 - x.1‖ < r) (hy2 : |y.2 - x.2| < r) :
    ∀ᶠ y' in 𝓝 y, C.pot x y' = C.pot y y' * C.pot x y := by
  rcases C.above_cases x with h0 | ⟨t₁, ht₁, huniq⟩ | ⟨t₁, t₂, ht₁, ht₂, hlt⟩
  · refine Filter.Eventually.of_forall fun y' => ?_
    rw [C.pot_eq_one h0, C.pot_eq_one h0, C.pot_eq_one (h.not_above hy1 hy2 h0), one_mul]
  · exact h.jump_one hy1 hy2 ht₁ huniq
  · exact h.jump_two hy1 hy2 ht₁ ht₂ hlt

end IsChart

variable {N : ℕ} (C : ColouredCurve N)

/-! ### Generic times -/

/-- The heights of the curve are bounded. -/
theorem exists_height_bounds : ∃ L H : ℝ, ∀ t, L < (C.curve t).2 ∧ (C.curve t).2 < H := by
  have hc : Continuous fun t => (C.curve t).2 := continuous_snd.comp C.continuous_curve
  obtain ⟨a, ha⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C.period)).bddBelow_image hc.continuousOn
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C.period)).bddAbove_image hc.continuousOn
  refine ⟨a - 1, b + 1, fun t => ?_⟩
  obtain ⟨t', ht', e⟩ := C.curve_periodic.exists_mem_Ico₀ C.period_pos t
  rw [e]
  have h1 := ha (mem_image_of_mem _ (⟨ht'.1, ht'.2.le⟩ : t' ∈ Icc 0 C.period))
  have h2 := hb (mem_image_of_mem _ (⟨ht'.1, ht'.2.le⟩ : t' ∈ Icc 0 C.period))
  constructor <;> linarith

/-- Just after each time, the points of the curve are alone on their vertical lines. -/
theorem exists_forall_single (t₀ : ℝ) : ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, ∀ t',
    (C.curve t').1 = (C.curve (t₀ + s)).1 → ∃ n : ℤ, t' = t₀ + s + n * C.period := by
  obtain ⟨L, H, hLH⟩ := C.exists_height_bounds
  have hxK : ((C.curve t₀).1, L) ∉ range C.curve := by
    rintro ⟨t, ht⟩
    have := (hLH t).1
    rw [ht] at this
    exact lt_irrefl _ this
  obtain ⟨r, S, h⟩ := C.exists_isChart _ hxK
  have ht₀ : C.Above ((C.curve t₀).1, L) t₀ := ⟨rfl, (hLH t₀).1⟩
  obtain ⟨hstr, hrf, -⟩ := h.straight t₀ rfl
  have hpos : 0 < ‖(C.fwd t₀).1‖ := norm_pos_iff.2 (C.fwd_ne t₀)
  refine ⟨min S (r / ‖(C.fwd t₀).1‖), lt_min h.span_pos (div_pos h.pos hpos),
    fun s hs t' ht' => ?_⟩
  have hsS : s < S := hs.2.trans_le (min_le_left _ _)
  have hsr : s * ‖(C.fwd t₀).1‖ < r := by
    have := hs.2.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ hpos] at this
  have e0 : (C.curve (t₀ + s)).1 = (C.curve t₀).1 + s • (C.fwd t₀).1 := by
    rw [(hstr.at_add hs.1 hsS).1, Prod.fst_add, Prod.smul_fst]
  have hne : s • (C.fwd t₀).1 ≠ 0 := smul_ne_zero hs.1.ne' (C.fwd_ne t₀)
  have hy1 : ‖(((C.curve t₀).1 + s • (C.fwd t₀).1, L) : ℂ × ℝ).1 - (C.curve t₀).1‖ < r := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]
    exact hsr
  have hy2 : |(((C.curve t₀).1 + s • (C.fwd t₀).1, L) : ℂ × ℝ).2 - L| < r := by
    rw [sub_self, abs_zero]
    exact h.pos
  have hab' : C.Above ((C.curve t₀).1 + s • (C.fwd t₀).1, L) t' := ⟨ht'.trans e0, (hLH t').1⟩
  rcases C.above_cases ((C.curve t₀).1, L) with h0 | ⟨t₁, ht₁, huniq⟩ | ⟨t₁, t₂, ht₁, ht₂, hlt⟩
  · exact absurd ht₀ (h0 t₀)
  · have huniq' : ∀ t, C.Above ((C.curve t₀).1, L) t → ∃ n : ℤ, t = t₀ + n * C.period := by
      intro t ht
      obtain ⟨n, hn⟩ := huniq t ht
      obtain ⟨n₀, hn₀⟩ := huniq t₀ ht₀
      refine ⟨n - n₀, ?_⟩
      rw [hn, hn₀]
      push_cast
      ring
    obtain ⟨n, h' | ⟨μ, h1, h2, h3, h4⟩ | ⟨μ, h1, h2, h3, h4⟩⟩ :=
      h.above_cases_one hy1 hy2 ht₀ huniq' hab'
    · exact absurd (add_eq_left.1 h'.2) hne
    · have e : (μ - s) • (C.fwd t₀).1 = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact (add_left_cancel h4).symm
      have e2 : μ = s := by
        rcases smul_eq_zero.1 e with h' | h'
        · linarith
        · exact absurd h' (C.fwd_ne t₀)
      exact ⟨n, by rw [h3, e2]⟩
    · exfalso
      refine C.fwd_ne_smul_bwd t₀ (div_pos h1 hs.1) ?_
      have e : s • (C.fwd t₀).1 = μ • (C.bwd t₀).1 := add_left_cancel h4
      rw [div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ hs.1.ne', one_smul]
  · obtain ⟨hs₂, hs₁, hκ, -, -, hall⟩ := C.crossing t₂ t₁ (ht₂.1.trans ht₁.1.symm) hlt
    have hκ' : complexDet (C.fwd t₂).1 (C.fwd t₁).1 ≠ 0 := by
      rw [complexDet_comm]
      exact neg_ne_zero.2 hκ
    have key : ∀ (ta tb : ℝ) (n₀ : ℤ), t₀ = ta + n₀ * C.period →
        complexDet (C.fwd ta).1 (C.fwd tb).1 ≠ 0 → ∀ (n : ℤ) (σ : ℝ),
        (t' = ta + σ + n * C.period ∧
            (C.curve t₀).1 + s • (C.fwd t₀).1 = (C.curve t₀).1 + σ • (C.fwd ta).1) ∨
          (t' = tb + σ + n * C.period ∧
            (C.curve t₀).1 + s • (C.fwd t₀).1 = (C.curve t₀).1 + σ • (C.fwd tb).1) →
        ∃ m : ℤ, t' = t₀ + s + m * C.period := by
      intro ta tb n₀ hn₀ hcr n σ hc
      have ef : C.fwd t₀ = C.fwd ta := by rw [hn₀, C.fwd_periodic.int_mul n₀]
      rw [ef] at hc hne
      rcases hc with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have e : (σ - s) • (C.fwd ta).1 = 0 := by
          rw [sub_smul, sub_eq_zero]
          exact (add_left_cancel h4).symm
        have e2 : σ = s := by
          rcases smul_eq_zero.1 e with h' | h'
          · linarith
          · exact absurd h' (C.fwd_ne ta)
        refine ⟨n - n₀, ?_⟩
        rw [h3, e2, hn₀]
        push_cast
        ring
      · exfalso
        have e : s • (C.fwd ta).1 = σ • (C.fwd tb).1 := add_left_cancel h4
        have e2 : σ * complexDet (C.fwd ta).1 (C.fwd tb).1 = 0 := by
          have := congrArg (complexDet (C.fwd ta).1) e
          rw [complexDet_smul_right, complexDet_smul_right, complexDet_self, mul_zero] at this
          exact this.symm
        rcases mul_eq_zero.1 e2 with h' | h'
        · rw [h', zero_smul] at e
          exact hne e
        · exact hcr h'
    obtain ⟨n, σ, -, hc⟩ := h.above_cases_two hy1 ht₁ ht₂ hlt hab'
    rcases hall t₀ (ht₀.1.trans ht₂.1.symm) with ⟨n₀, hn₀⟩ | ⟨n₀, hn₀⟩
    · exact key t₂ t₁ n₀ hn₀ hκ' n σ hc.symm
    · exact key t₁ t₂ n₀ hn₀ hκ n σ hc

/-- Just after each time there is a time at which the curve is straight and alone on its vertical
line, with the colour after the given time on both sides. -/
theorem exists_generic (t₀ : ℝ) : ∃ t, C.bwd t = -C.fwd t ∧ C.colF t = C.colF t₀ ∧
    C.colB t = C.colF t₀ ∧
    ∀ t', (C.curve t').1 = (C.curve t).1 → ∃ n : ℤ, t' = t + n * C.period := by
  obtain ⟨S, hS, hstr⟩ := C.exists_straightOn t₀
  obtain ⟨δ, hδ, hu⟩ := C.exists_forall_single t₀
  have hm : 0 < min S δ := lt_min hS hδ
  have hsS : min S δ / 2 < S := by
    have := min_le_left S δ
    linarith
  have hsδ : min S δ / 2 < δ := by
    have := min_le_right S δ
    linarith
  obtain ⟨-, ef, eb, ecF, ecB⟩ := hstr.at_add (half_pos hm) hsS
  exact ⟨t₀ + min S δ / 2, by rw [eb, ef], ecF, ecB, hu _ ⟨half_pos hm, hsδ⟩⟩


/-! ### The atlas of the complement -/

/-- The radius of the chart chosen around a point off the curve. -/
noncomputable def rad (x : ↥(range C.curve)ᶜ) : ℝ :=
  (C.exists_isChart x.1 x.2).choose

/-- The chosen radius around a point off the curve is the radius of a chart. -/
theorem exists_isChart_rad (x : ↥(range C.curve)ᶜ) : ∃ S, C.IsChart x.1 (C.rad x) S :=
  (C.exists_isChart x.1 x.2).choose_spec

/-- The box of the chart chosen around a point off the curve. -/
def box (x : ↥(range C.curve)ᶜ) : Set ↥(range C.curve)ᶜ :=
  {y | ‖y.1.1 - x.1.1‖ < C.rad x ∧ |y.1.2 - x.1.2| < C.rad x}

/-- The points off the curve above which the curve does not pass. -/
def upper : Set ↥(range C.curve)ᶜ :=
  {y | ∀ t, ¬ C.Above y.1 t}

/-- A point off the curve lies in its own box. -/
theorem mem_box_self (x : ↥(range C.curve)ᶜ) : x ∈ C.box x := by
  obtain ⟨S, h⟩ := C.exists_isChart_rad x
  refine ⟨?_, ?_⟩
  · rw [sub_self, norm_zero]
    exact h.pos
  · rw [sub_self, abs_zero]
    exact h.pos

/-- The box of a chart is open in the complement of the curve. -/
theorem isOpen_box (x : ↥(range C.curve)ᶜ) : IsOpen (C.box x) := by
  have h1 : Continuous fun y : ↥(range C.curve)ᶜ => ‖y.1.1 - x.1.1‖ := by fun_prop
  have h2 : Continuous fun y : ↥(range C.curve)ᶜ => |y.1.2 - x.1.2| := by fun_prop
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

/-- The upper region, the points with no point of the curve above them, is open in the
complement of the curve. -/
theorem isOpen_upper : IsOpen C.upper := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨S, h⟩ := C.exists_isChart_rad y
  refine Filter.mem_of_superset ((C.isOpen_box y).mem_nhds (C.mem_box_self y)) fun z hz t => ?_
  exact h.not_above hz.1 hz.2 hy t

/-- Near a point `y` of the box of `x`, the potential based at `x` is the potential based at `y`
times a constant, the value at `y` of the potential based at `x`. -/
theorem eventually_pot {x y : ↥(range C.curve)ᶜ} (hy : y ∈ C.box x) :
    ∀ᶠ y' in 𝓝 y, C.pot x.1 y'.1 = C.pot y.1 y'.1 * C.pot x.1 y.1 := by
  obtain ⟨S, h⟩ := C.exists_isChart_rad x
  exact (continuous_subtype_val.tendsto y).eventually (h.jump hy.1 hy.2)

/-- The atlas of the complement of the curve: the upper region with the trivial potential, and
the boxes of the charts with their potentials. -/
noncomputable def atlas :
    PotentialCovering.Atlas (Option ↥(range C.curve)ᶜ) ↥(range C.curve)ᶜ (Equiv.Perm (ZMod N)) where
  baseSet i := i.elim C.upper C.box
  isOpen_baseSet := by
    rintro (_ | x)
    · exact C.isOpen_upper
    · exact C.isOpen_box x
  indexAt := some
  mem_baseSet_at := C.mem_box_self
  pot i y := i.elim 1 fun x => C.pot x.1 y.1
  pot_ratio := by
    rintro (_ | x) (_ | x') y ⟨hy, hy'⟩
    · exact Filter.Eventually.of_forall fun _ => rfl
    · filter_upwards [C.eventually_pot hy'] with y' h'
      change (C.pot x'.1 y'.1)⁻¹ * 1 = (C.pot x'.1 y.1)⁻¹ * 1
      rw [h', C.pot_eq_one hy, one_mul]
    · filter_upwards [C.eventually_pot hy] with y' h'
      change 1⁻¹ * C.pot x.1 y'.1 = 1⁻¹ * C.pot x.1 y.1
      rw [h', C.pot_eq_one hy', one_mul]
    · filter_upwards [C.eventually_pot hy, C.eventually_pot hy'] with y' h1 h2
      change (C.pot x'.1 y'.1)⁻¹ * C.pot x.1 y'.1 = (C.pot x'.1 y.1)⁻¹ * C.pot x.1 y.1
      rw [h1, h2]
      group


/-! ### Paths in the complement -/

/-- Two points whose segment lies in a set are joined by a path in this set. -/
theorem joinedIn_of_segment_subset {a b : ℂ × ℝ} {V : Set (ℂ × ℝ)} (h : segment ℝ a b ⊆ V) :
    JoinedIn V a b :=
  (((convex_segment a b).isPathConnected ⟨a, left_mem_segment ℝ a b⟩).joinedIn a
    (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b)).mono h

/-- The height of a point of a segment is at least any lower bound of the heights of its two
ends. -/
theorem le_snd_of_mem_segment {a b z : ℂ × ℝ} (hz : z ∈ segment ℝ a b) {c : ℝ} (ha : c ≤ a.2)
    (hb : c ≤ b.2) : c ≤ z.2 := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left ha hα
  have h2 := mul_le_mul_of_nonneg_left hb hβ
  have h3 : α * c + β * c = c := by rw [← add_mul, hαβ, one_mul]
  linarith

/-- The points of a vertical segment have the same shadow. -/
theorem fst_eq_of_mem_segment {a b z : ℂ × ℝ} (hz : z ∈ segment ℝ a b) (hab : a.1 = b.1) :
    z.1 = a.1 := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz
  simp only [Prod.fst_add, Prod.smul_fst]
  rw [← hab, ← add_smul, hαβ, one_smul]

variable {C}

/-- The points of the upper region: the points off the curve with no point of the curve above
them. -/
theorem mem_image_upper {z : ℂ × ℝ} :
    z ∈ Subtype.val '' C.upper ↔ z ∉ range C.curve ∧ ∀ t, ¬ C.Above z t := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨z, h1⟩, h2, rfl⟩

/-- The points above the curve belong to the upper region. -/
theorem mem_image_upper_of_le {H : ℝ} (hH : ∀ t, (C.curve t).2 < H) {z : ℂ × ℝ} (hz : H ≤ z.2) :
    z ∈ Subtype.val '' C.upper := by
  refine mem_image_upper.2 ⟨?_, fun t ht => ?_⟩
  · rintro ⟨t, rfl⟩
    exact absurd (hH t) (not_lt.2 hz)
  · exact absurd (ht.2.trans (hH t)) (not_lt.2 hz)

/-- The upper region is path connected. -/
theorem joinedIn_upper {H : ℝ} (hH : ∀ t, (C.curve t).2 < H) {x₀ y : ↥(range C.curve)ᶜ}
    (hx₀ : x₀.1 = (0, H)) (hy : y ∈ C.upper) : JoinedIn C.upper x₀ y := by
  have hx₀' : x₀ ∈ C.upper := by
    obtain ⟨z, hz, e⟩ := mem_image_upper_of_le hH (z := x₀.1) (by rw [hx₀])
    rwa [Subtype.val_injective e] at hz
  rw [← Topology.IsInducing.subtypeVal.joinedIn_image hx₀' hy, hx₀]
  have h1 : JoinedIn (Subtype.val '' C.upper) ((0 : ℂ), H) (0, max y.1.2 H) := by
    refine joinedIn_of_segment_subset fun z hz => mem_image_upper_of_le hH ?_
    exact le_snd_of_mem_segment hz le_rfl (le_max_right _ _)
  have h2 : JoinedIn (Subtype.val '' C.upper) ((0 : ℂ), max y.1.2 H) (y.1.1, max y.1.2 H) := by
    refine joinedIn_of_segment_subset fun z hz => mem_image_upper_of_le hH ?_
    exact le_snd_of_mem_segment hz (le_max_right _ _) (le_max_right _ _)
  have h3 : JoinedIn (Subtype.val '' C.upper) (y.1.1, max y.1.2 H) y.1 := by
    refine joinedIn_of_segment_subset fun z hz => mem_image_upper.2 ?_
    have e1 : z.1 = y.1.1 := fst_eq_of_mem_segment (a := (y.1.1, max y.1.2 H)) hz rfl
    have e2 : y.1.2 ≤ z.2 := le_snd_of_mem_segment hz (le_max_left _ _) le_rfl
    have hno : ∀ t, ¬ C.Above z t := fun t ht => hy t ⟨ht.1.trans e1, e2.trans_lt ht.2⟩
    refine ⟨?_, hno⟩
    rintro ⟨t, rfl⟩
    rcases e2.eq_or_lt with h' | h'
    · exact y.2 ⟨t, Prod.ext e1 h'.symm⟩
    · exact hy t ⟨e1, h'⟩
  exact (h1.trans h2).trans h3


variable (C)

/-! ### Meridians -/

/-- A meridian of the strand at a time at which the curve is straight and alone on its vertical
line: two points of the upper region, joined inside the box of a chart, at which the potential
of the chart differs by the reflection at the colour of the strand. -/
theorem exists_meridian {t : ℝ} (hs : C.bwd t = -C.fwd t)
    (huniq : ∀ t', (C.curve t').1 = (C.curve t).1 → ∃ n : ℤ, t' = t + n * C.period) :
    ∃ x p q : ↥(range C.curve)ᶜ, p ∈ C.upper ∧ q ∈ C.upper ∧ JoinedIn (C.box x) p q ∧
      C.pot x.1 q.1 * (C.pot x.1 p.1)⁻¹ = colourRefl (C.colF t) := by
  obtain ⟨L, H, hLH⟩ := C.exists_height_bounds
  have hK : ∀ z : ℂ × ℝ, z.2 = L → z ∉ range C.curve := by
    rintro z hz ⟨t', rfl⟩
    exact absurd (hLH t').1 (by rw [hz]; exact lt_irrefl _)
  set w := (C.curve t).1 with hw
  set x : ↥(range C.curve)ᶜ := ⟨(w, L), hK _ rfl⟩ with hx
  obtain ⟨S, h⟩ := C.exists_isChart_rad x
  have hab : C.Above x.1 t := ⟨rfl, (hLH t).1⟩
  have huniq' : ∀ t', C.Above x.1 t' → ∃ n : ℤ, t' = t + n * C.period :=
    fun t' ht' => huniq t' ht'.1
  have hpx : ∀ y, C.pot x.1 y =
      if complexDet (C.fwd t).1 (y.1 - w) < 0 then colourRefl (C.colF t) else 1 := fun y => by
    rw [C.pot_eq_pot1 hab huniq', C.pot1_of_bwd_eq hs]
  set u := (C.fwd t).1 * Complex.I with hu
  have hnu : ‖u‖ = ‖(C.fwd t).1‖ := by rw [hu, norm_mul, Complex.norm_I, mul_one]
  have hpos : 0 < ‖(C.fwd t).1‖ := norm_pos_iff.2 (C.fwd_ne t)
  have hcu : complexDet (C.fwd t).1 u = ‖(C.fwd t).1‖ ^ 2 := complexDet_mul_I _
  set ε := C.rad x / (2 * ‖(C.fwd t).1‖) with hε
  have hε0 : 0 < ε := div_pos h.pos (by positivity)
  have hεr : ε * ‖(C.fwd t).1‖ < C.rad x := by
    have e : ε * ‖(C.fwd t).1‖ = C.rad x / 2 := by
      rw [hε]
      field_simp
    rw [e]
    linarith [h.pos]
  have hbox : ∀ θ : ℝ, |θ| ≤ ε → ‖w + θ • u - w‖ < C.rad x ∧ |L - L| < C.rad x := by
    intro θ hθ
    refine ⟨?_, ?_⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hnu]
      exact (mul_le_mul_of_nonneg_right hθ hpos.le).trans_lt hεr
    · rw [sub_self, abs_zero]
      exact h.pos
  have hup : ∀ θ : ℝ, θ ≠ 0 → |θ| ≤ ε → ∀ t', ¬ C.Above (w + θ • u, L) t' := by
    intro θ hθ0 hθ t' hab'
    have hcr : complexDet (C.fwd t).1 (θ • u) ≠ 0 := by
      rw [complexDet_smul_right, hcu]
      exact mul_ne_zero hθ0 (pow_ne_zero 2 hpos.ne')
    obtain ⟨n, h' | ⟨μ, h1, h2, h3, h4⟩ | ⟨μ, h1, h2, h3, h4⟩⟩ :=
      h.above_cases_one (y := (w + θ • u, L)) (hbox θ hθ).1 (hbox θ hθ).2 hab huniq' hab'
    · apply hcr
      have e : θ • u = 0 := add_eq_left.1 h'.2
      rw [e, complexDet_zero_right]
    · apply hcr
      have e : θ • u = μ • (C.fwd t).1 := add_left_cancel h4
      rw [e, complexDet_smul_right, complexDet_self, mul_zero]
    · apply hcr
      have e : θ • u = μ • (C.bwd t).1 := add_left_cancel h4
      rw [e, hs, Prod.fst_neg, smul_neg, complexDet_neg_right, complexDet_smul_right, complexDet_self, mul_zero,
        neg_zero]
  have hε' : |ε| ≤ ε := (abs_of_pos hε0).le
  have hε'' : |-ε| ≤ ε := by rw [abs_neg, abs_of_pos hε0]
  refine ⟨x, ⟨(w + ε • u, L), hK _ rfl⟩, ⟨(w + (-ε) • u, L), hK _ rfl⟩, hup ε hε0.ne' hε',
    hup (-ε) (neg_ne_zero.2 hε0.ne') hε'', ?_, ?_⟩
  · have hpb : (⟨(w + ε • u, L), hK _ rfl⟩ : ↥(range C.curve)ᶜ) ∈ C.box x := hbox ε hε'
    have hqb : (⟨(w + (-ε) • u, L), hK _ rfl⟩ : ↥(range C.curve)ᶜ) ∈ C.box x := hbox (-ε) hε''
    rw [← Topology.IsInducing.subtypeVal.joinedIn_image hpb hqb]
    refine joinedIn_of_segment_subset fun z hz => ?_
    have hconv : Convex ℝ (Metric.ball w (C.rad x) ×ˢ Metric.ball L (C.rad x)) :=
      (convex_ball _ _).prod (convex_ball _ _)
    have hz' := hconv.segment_subset (x := (w + ε • u, L)) (y := (w + (-ε) • u, L))
      ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact (hbox ε hε').1,
        by rw [Metric.mem_ball, Real.dist_eq]; exact (hbox ε hε').2⟩
      ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact (hbox (-ε) hε'').1,
        by rw [Metric.mem_ball, Real.dist_eq]; exact (hbox (-ε) hε'').2⟩ hz
    have hz1 : ‖z.1 - w‖ < C.rad x := by
      have := hz'.1
      rwa [Metric.mem_ball, dist_eq_norm] at this
    have hz2 : |z.2 - L| < C.rad x := by
      have := hz'.2
      rwa [Metric.mem_ball, Real.dist_eq] at this
    exact ⟨⟨z, h.not_mem_of_mem hz1 hz2⟩, ⟨hz1, hz2⟩, rfl⟩
  · rw [hpx, hpx]
    have hsq := pow_pos hpos 2
    have e1 : complexDet (C.fwd t).1 (w + (-ε) • u - w) < 0 := by
      rw [add_sub_cancel_left, complexDet_smul_right, hcu]
      nlinarith
    have e2 : ¬ complexDet (C.fwd t).1 (w + ε • u - w) < 0 := by
      rw [add_sub_cancel_left, complexDet_smul_right, hcu]
      exact not_lt.2 (by positivity)
    rw [if_pos e1, if_neg e2, inv_one, mul_one]

/-- **The complement of a curve with a colouring by more than one colour has a noncommutative
fundamental group**: two of its loops at a common base point do not commute up to homotopy. -/
theorem exists_not_commute (hN : Odd N) (hc : ∃ t t', C.colF t ≠ C.colF t') :
    ∃ (x₀ : ↥(range C.curve)ᶜ) (a b : Path x₀ x₀), ¬ (a.trans b).Homotopic (b.trans a) := by
  obtain ⟨t₀, t₀', hne⟩ := hc
  obtain ⟨t, hs, hcF, -, hu⟩ := C.exists_generic t₀
  obtain ⟨t', hs', hcF', -, hu'⟩ := C.exists_generic t₀'
  obtain ⟨x, p, q, hp, hq, hpq, e⟩ := C.exists_meridian hs hu
  obtain ⟨x', p', q', hp', hq', hpq', e'⟩ := C.exists_meridian hs' hu'
  obtain ⟨L, H, hLH⟩ := C.exists_height_bounds
  have hH : ∀ t, (C.curve t).2 < H := fun t => (hLH t).2
  have hx₀ : ((0 : ℂ), H) ∉ range C.curve := by
    rintro ⟨t, ht⟩
    have := hH t
    rw [ht] at this
    exact lt_irrefl _ this
  let _ : TopologicalSpace (ZMod N) := ⊥
  have : DiscreteTopology (ZMod N) := ⟨rfl⟩
  refine ⟨⟨(0, H), hx₀⟩, ?_⟩
  refine C.atlas.exists_not_homotopic (F := ZMod N) none (some x) (some x') (fun _ _ => rfl)
    (fun y hy => joinedIn_upper hH rfl hy) hp hq hpq hp' hq' hpq' (0 : ZMod N) ?_
  change (C.pot x'.1 q'.1 * (C.pot x'.1 p'.1)⁻¹) • (C.pot x.1 q.1 * (C.pot x.1 p.1)⁻¹) •
    (0 : ZMod N) ≠ (C.pot x.1 q.1 * (C.pot x.1 p.1)⁻¹) • (C.pot x'.1 q'.1 *
      (C.pot x'.1 p'.1)⁻¹) • (0 : ZMod N)
  rw [e, e', hcF, hcF']
  exact colourRefl_mul_apply_ne hN hne

end ColouredCurve

end Knot
