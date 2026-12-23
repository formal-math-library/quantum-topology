import Canon.Lemmas.Tangle.HelixCurves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Critical points of the height along a hump strand

The height `h (1 - t) - h / 2 * sin (2 π t)` of a hump strand has the derivative
`-h (1 + π cos (2 π t))`, which vanishes at exactly two parameters between `0` and `1`: the strand
runs down to a minimum, up to a maximum and down again.
-/

namespace TangleB

open Set

/-- The derivative of the height along a hump strand. -/
theorem hasDerivAt_humpStrand_height (x b h s : ℝ) :
    HasDerivAt (fun t => (humpStrand x b h t).2.2)
      (-h * (1 + Real.pi * Real.cos (2 * Real.pi * s))) s := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun t : ℝ => h * (1 - t)) (-h) s :=
    (((hasDerivAt_id' s).const_sub 1).const_mul h).congr_deriv (by ring)
  have h3 := h2.sub ((h1.sin).const_mul (h / 2))
  exact h3.congr_deriv (by ring)

/-- The parameters `s` strictly between `0` and `1` at which the cosine of `2 π s` takes a given
value strictly between `-1` and `1`. -/
theorem setOf_cos_two_pi_mul_eq {c : ℝ} (h1 : -1 < c) (h2 : c < 1) :
    {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ Real.cos (2 * Real.pi * s) = c}
      = {Real.arccos c / (2 * Real.pi), 1 - Real.arccos c / (2 * Real.pi)} := by
  have hpi := Real.pi_pos
  have ha0 : 0 < Real.arccos c := Real.arccos_pos.mpr h2
  have ha1 : Real.arccos c < Real.pi := Real.arccos_lt_pi.mpr h1
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hs0, hs1⟩, hc⟩
    rcases le_or_gt (2 * Real.pi * s) Real.pi with hu | hu
    · left
      have h3 := Real.arccos_cos (by positivity : 0 ≤ 2 * Real.pi * s) hu
      rw [hc] at h3
      rw [h3]
      field_simp
    · right
      have h4 : Real.cos (2 * Real.pi - 2 * Real.pi * s) = c := by
        rw [Real.cos_two_pi_sub, hc]
      have h3 := Real.arccos_cos (x := 2 * Real.pi - 2 * Real.pi * s) (by nlinarith)
        (by linarith)
      rw [h4] at h3
      rw [h3]
      field_simp
      ring
  · have hq0 : 0 < Real.arccos c / (2 * Real.pi) := by positivity
    have hq1 : Real.arccos c / (2 * Real.pi) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have e : 2 * Real.pi * (Real.arccos c / (2 * Real.pi)) = Real.arccos c := by
      field_simp
    rintro (rfl | rfl)
    · refine ⟨⟨hq0, by linarith⟩, ?_⟩
      rw [e, Real.cos_arccos h1.le h2.le]
    · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [mul_sub, mul_one, e, Real.cos_two_pi_sub, Real.cos_arccos h1.le h2.le]

/-- The critical points of the height of a hump strand strictly between the ends of the strand:
the two parameters at which the cosine of `2 π s` is `-1/π`. -/
theorem critical_humpStrand (x b : ℝ) {h : ℝ} (hh : h ≠ 0) :
    {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ deriv (fun t => (humpStrand x b h t).2.2) s = 0}
      = {Real.arccos (-(1 / Real.pi)) / (2 * Real.pi),
        1 - Real.arccos (-(1 / Real.pi)) / (2 * Real.pi)} := by
  have hpi := Real.two_le_pi
  have hset : {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ deriv (fun t => (humpStrand x b h t).2.2) s = 0}
      = {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ Real.cos (2 * Real.pi * s) = -(1 / Real.pi)} := by
    ext s
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    rw [(hasDerivAt_humpStrand_height x b h s).deriv, mul_eq_zero, neg_eq_zero]
    constructor
    · rintro (h0 | h0)
      · exact absurd h0 hh
      · field_simp
        linarith
    · intro h0
      right
      rw [h0]
      field_simp
      ring
  rw [hset]
  refine setOf_cos_two_pi_mul_eq ?_ ?_
  · rw [neg_lt_neg_iff, div_lt_one (by positivity)]
    linarith
  · have : 0 < 1 / Real.pi := by positivity
    linarith

/-- The second derivative of the height along a hump strand. -/
theorem deriv_deriv_humpStrand_height (x b h s : ℝ) :
    deriv (deriv fun t => (humpStrand x b h t).2.2) s =
      2 * Real.pi ^ 2 * h * Real.sin (2 * Real.pi * s) := by
  have e : (deriv fun t => (humpStrand x b h t).2.2) =
      fun s => -h * (1 + Real.pi * Real.cos (2 * Real.pi * s)) :=
    funext fun s => (hasDerivAt_humpStrand_height x b h s).deriv
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun t : ℝ => -h * (1 + Real.pi * Real.cos (2 * Real.pi * t)))
      (-h * (Real.pi * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)))) s :=
    (((h1.cos).const_mul Real.pi).const_add 1).const_mul (-h)
  rw [h2.deriv]
  ring

/-- The critical points of the height along a hump strand are non-degenerate. -/
theorem humpStrand_height_nondegenerate (x b : ℝ) {h : ℝ} (hh : h ≠ 0) (s : ℝ)
    (h0 : deriv (fun t => (humpStrand x b h t).2.2) s = 0) :
    deriv (deriv fun t => (humpStrand x b h t).2.2) s ≠ 0 := by
  rw [(hasDerivAt_humpStrand_height x b h s).deriv] at h0
  rw [deriv_deriv_humpStrand_height]
  have hpi := Real.pi_pos
  have hpi3 := Real.two_le_pi
  have hc : Real.pi * Real.cos (2 * Real.pi * s) = -1 := by
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd (neg_eq_zero.mp h1) hh
    · linarith
  intro h2
  have hs : Real.sin (2 * Real.pi * s) = 0 := by
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (mul_ne_zero (by positivity) hh)
    · exact h3
  have h4 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  rw [hs] at h4
  have h5 : Real.pi ^ 2 * Real.cos (2 * Real.pi * s) ^ 2 = 1 := by
    rw [← mul_pow, hc]
    norm_num
  have h6 : Real.cos (2 * Real.pi * s) ^ 2 = 1 := by linarith
  rw [h6] at h5
  nlinarith

/-- The height of a hump strand has exactly two critical points strictly between the two ends
of the strand. -/
theorem ncard_critical_humpStrand (x b : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Set.ncard {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ deriv (fun t => (humpStrand x b h t).2.2) s = 0}
      = 2 := by
  have hpi := Real.two_le_pi
  have ha1 : Real.arccos (-(1 / Real.pi)) < Real.pi := by
    rw [Real.arccos_lt_pi, neg_lt_neg_iff, div_lt_one (by positivity)]
    linarith
  rw [critical_humpStrand x b hh]
  apply Set.ncard_pair
  intro h'
  have hq1 : Real.arccos (-(1 / Real.pi)) / (2 * Real.pi) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- The height of a hump strand of positive height has exactly one local maximum strictly
between the ends of the strand: the strand runs down to a minimum, up to a maximum, and down
again. -/
theorem ncard_isLocalMax_humpStrand (x b : ℝ) {h : ℝ} (hh : 0 < h) :
    Set.ncard {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax (fun t => (humpStrand x b h t).2.2) s}
      = 1 := by
  have hpi := Real.pi_pos
  have hpi2 := Real.two_le_pi
  set f : ℝ → ℝ := fun t => (humpStrand x b h t).2.2 with hf
  set a := Real.arccos (-(1 / Real.pi)) with ha
  have hc1 : -1 < -(1 / Real.pi) := by
    rw [neg_lt_neg_iff, div_lt_one hpi]
    linarith
  have hc2 : -(1 / Real.pi) < 1 := by
    have : 0 < 1 / Real.pi := by positivity
    linarith
  have ha0 : 0 < a := Real.arccos_pos.mpr hc2
  have ha1 : a < Real.pi := Real.arccos_lt_pi.mpr hc1
  have hcosa : Real.cos a = -(1 / Real.pi) := Real.cos_arccos hc1.le hc2.le
  have hderiv : ∀ s, deriv f s = -h * (1 + Real.pi * Real.cos (2 * Real.pi * s)) :=
    fun s => (hasDerivAt_humpStrand_height x b h s).deriv
  have hdiff : Differentiable ℝ f :=
    fun s => (hasDerivAt_humpStrand_height x b h s).differentiableAt
  -- the sign of the derivative from the cosine
  have hpos : ∀ s, Real.cos (2 * Real.pi * s) < -(1 / Real.pi) → 0 < deriv f s := by
    intro s hs
    rw [hderiv]
    have : 1 + Real.pi * Real.cos (2 * Real.pi * s) < 0 := by
      have := mul_lt_mul_of_pos_left hs hpi
      rw [mul_neg, mul_one_div_cancel hpi.ne'] at this
      linarith
    nlinarith
  have hneg : ∀ s, -(1 / Real.pi) < Real.cos (2 * Real.pi * s) → deriv f s < 0 := by
    intro s hs
    rw [hderiv]
    have : 0 < 1 + Real.pi * Real.cos (2 * Real.pi * s) := by
      have := mul_lt_mul_of_pos_left hs hpi
      rw [mul_neg, mul_one_div_cancel hpi.ne'] at this
      linarith
    nlinarith
  set t₁ := a / (2 * Real.pi) with ht₁
  set t₂ := 1 - a / (2 * Real.pi) with ht₂
  have ht₁0 : 0 < t₁ := by positivity
  have ht₁h : t₁ < 1 / 2 := by
    rw [ht₁, div_lt_iff₀ (by positivity)]
    linarith
  have e1 : ∀ s, 2 * Real.pi * s = a ↔ s = t₁ := by
    intro s
    rw [ht₁, eq_div_iff (by positivity)]
    constructor <;> intro h' <;> linarith
  -- between the two critical points the height increases
  have hmid : ∀ s ∈ Ioo t₁ t₂, 0 < deriv f s := by
    intro s hs
    apply hpos
    have h1 : a < 2 * Real.pi * s := by
      have := hs.1
      rw [ht₁, div_lt_iff₀ (by positivity)] at this
      linarith
    have h2 : 2 * Real.pi * s < 2 * Real.pi - a := by
      have := hs.2
      rw [ht₂] at this
      have h3 : 2 * Real.pi * s < 2 * Real.pi * (1 - a / (2 * Real.pi)) :=
        mul_lt_mul_of_pos_left this (by positivity)
      have h4 : 2 * Real.pi * (1 - a / (2 * Real.pi)) = 2 * Real.pi - a := by
        field_simp
      linarith
    rcases le_or_gt (2 * Real.pi * s) Real.pi with h3 | h3
    · rw [← hcosa]
      exact Real.strictAntiOn_cos ⟨ha0.le, ha1.le⟩ ⟨by linarith, h3⟩ h1
    · rw [← hcosa, ← Real.cos_two_pi_sub (2 * Real.pi * s)]
      exact Real.strictAntiOn_cos ⟨ha0.le, ha1.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  -- after the second critical point it decreases
  have hlast : ∀ s ∈ Ioo t₂ 1, deriv f s < 0 := by
    intro s hs
    apply hneg
    have h2 : 2 * Real.pi - a < 2 * Real.pi * s := by
      have := hs.1
      rw [ht₂] at this
      have h3 : 2 * Real.pi * (1 - a / (2 * Real.pi)) < 2 * Real.pi * s :=
        mul_lt_mul_of_pos_left this (by positivity)
      have h4 : 2 * Real.pi * (1 - a / (2 * Real.pi)) = 2 * Real.pi - a := by
        field_simp
      linarith
    have h5 : 2 * Real.pi * s < 2 * Real.pi := by
      have := hs.2
      nlinarith
    rw [← hcosa, ← Real.cos_two_pi_sub (2 * Real.pi * s)]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨ha0.le, ha1.le⟩ (by linarith)
  have hset : {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax f s} = {t₂} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs, hmax⟩
      have hcrit : s ∈ {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ deriv f s = 0} := ⟨hs, hmax.deriv_eq_zero⟩
      rw [hf, critical_humpStrand x b hh.ne'] at hcrit
      rcases hcrit with hcrit | hcrit
      · -- the first critical point is not a local maximum
        exfalso
        have hs1 : s = t₁ := hcrit
        subst hs1
        have hmono : StrictMonoOn f (Icc t₁ t₂) :=
          strictMonoOn_of_deriv_pos (convex_Icc _ _) hdiff.continuous.continuousOn
            (by rw [interior_Icc]; exact hmid)
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmax
        have hlt : t₁ < t₂ := by rw [ht₂]; linarith
        set y := t₁ + min (ε / 2) (t₂ - t₁) with hy
        have hy1 : t₁ < y := by
          rw [hy]
          have : 0 < min (ε / 2) (t₂ - t₁) := lt_min (by positivity) (by linarith)
          linarith
        have hy2 : y ≤ t₂ := by
          rw [hy]
          have := min_le_right (ε / 2) (t₂ - t₁)
          linarith
        have hy3 : dist y t₁ < ε := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          have := min_le_left (ε / 2) (t₂ - t₁)
          rw [hy]
          linarith
        have := hball hy3
        have := hmono ⟨le_rfl, hlt.le⟩ ⟨hy1.le, hy2⟩ hy1
        linarith
      · exact hcrit
    · rintro rfl
      have ht₂0 : t₁ < t₂ := by rw [ht₂]; linarith
      have ht₂1 : t₂ < 1 := by rw [ht₂]; linarith
      refine ⟨⟨by linarith, ht₂1⟩, ?_⟩
      exact isLocalMax_of_deriv_Ioo ht₂0 ht₂1 hdiff.continuous.continuousAt
        hdiff.differentiableOn hdiff.differentiableOn (fun s hs => (hmid s hs).le)
        (fun s hs => (hlast s hs).le)
  rw [hset, Set.ncard_singleton]

end TangleB
