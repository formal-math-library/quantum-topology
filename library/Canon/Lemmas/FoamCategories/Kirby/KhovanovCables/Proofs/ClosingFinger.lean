/-
A growing finger closes up.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.GrowthRest

/-!
# Growing fingers close up

When the end of the growing finger comes back to its beginning, the gap between them is at first
crossed by two arcs that turn back, and after one moment by two arcs that run through.

## Main definitions

* `FoamCat.KirbyColour.gapShare δ b`: how far a window at the distance `b` from another has passed
  without it.

## Main results

* `FoamCat.KirbyColour.growth_eq_of_gap`: all the rest of the finger is at rest meanwhile.
* `FoamCat.KirbyColour.exists_closing_time`: the moment.
-/

open Set
open Lasagna.GlTwo

noncomputable section

namespace FoamCat.KirbyColour

/-- The rested profile increases while it does not rest. -/
theorem restProfile_lt {s t : ℝ} (h : s < t) (hs : s < 7 / 8) (ht : 1 / 8 < t) :
    restProfile s < restProfile t := by
  have h1 : StrictMonoOn restProfile (Icc (1 / 8) (7 / 8)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_restProfile.continuous.continuousOn
      fun x hx => by
        rw [interior_Icc] at hx
        exact deriv_restProfile_pos hx.1 hx.2
  refine (monotone_restProfile (le_max_left s (1 / 8))).trans_lt ((h1 ?_ ?_ ?_).trans_le
    (monotone_restProfile (min_le_left t (7 / 8))))
  · exact ⟨le_max_right _ _, max_le hs.le (by norm_num)⟩
  · exact ⟨le_min ht.le (by norm_num), min_le_right _ _⟩
  · exact max_lt (lt_min h hs) (lt_min ht (by norm_num))

/-! ### Two windows close to each other -/

/-- The window about `0` is passed at the points near it. -/
theorem turnShare_lt {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < Real.pi) {x y : ℝ} (h : x < y) (hx : x < δ)
    (hy : -δ < y) : turnShare δ x < turnShare δ y := by
  have h1 : StrictMonoOn (turnShare δ) (Icc (-δ) δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_turnShare δ).continuous.continuousOn
      fun x hx => ?_
    rw [interior_Icc, mem_Ioo, ← abs_lt] at hx
    rw [(hasDerivAt_turnShare δ x).deriv]
    refine div_pos (expNegInvGlue.pos_of_pos (sub_pos.2 ?_)) (integral_windowBump_pos hδ hδ')
    rw [← Real.cos_abs x]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg x) hδ'.le hx
  have hm := monotone_turnShare hδ hδ'
  refine (hm (le_max_left x (-δ))).trans_lt ((h1 ?_ ?_ ?_).trans_le (hm (min_le_left y δ)))
  · exact ⟨le_max_right _ _, max_le hx.le (by linarith)⟩
  · exact ⟨le_min hy.le (by linarith), min_le_right _ _⟩
  · exact max_lt (lt_min h hx) (lt_min hy (by linarith))

/-- How much of the window about `-b` is passed at a point, but not yet of that about `0`. -/
def gapShare (δ b x : ℝ) : ℝ := turnShare δ (x + b) - turnShare δ x

theorem turningWave_two_pi_sub {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < Real.pi) (b x : ℝ) :
    turningWave δ (2 * Real.pi - b, x) = 1 - 2 * gapShare δ b x := by
  have h := turnShare_add_two_pi hδ hδ' (x - (2 * Real.pi - b))
  rw [show x - (2 * Real.pi - b) + 2 * Real.pi = x + b by ring] at h
  simp only [turningWave, gapShare, h]
  ring

theorem gapShare_neg_sub (δ b x : ℝ) : gapShare δ b (-b - x) = gapShare δ b x := by
  rw [gapShare, gapShare, show -b - x + b = -x by ring, show -b - x = -(x + b) by ring,
    turnShare_neg, turnShare_neg]
  ring

theorem gapShare_half (δ b : ℝ) : gapShare δ b (-b / 2) = 2 * turnShare δ (b / 2) := by
  rw [gapShare, show -b / 2 + b = b / 2 by ring, neg_div, turnShare_neg]
  ring

section

variable {δ b : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 6)
include hδ hδ'

theorem turnShare_eq_neg_half {x : ℝ} (h1 : -3 ≤ x) (h2 : x ≤ -δ) : turnShare δ x = -(1 / 2) := by
  have hp := Real.pi_gt_three
  rw [← turnShare_eq_half hδ (by linarith) (show δ ≤ -x by linarith) (by linarith), turnShare_neg,
    neg_neg]

theorem gapShare_of_le (hb : 0 ≤ b) {x : ℝ} (h1 : -3 ≤ x) (h2 : x ≤ -b - δ) :
    gapShare δ b x = 0 := by
  rw [gapShare, turnShare_eq_neg_half hδ hδ' (by linarith) (by linarith),
    turnShare_eq_neg_half hδ hδ' h1 (by linarith), sub_self]

variable (hb' : b ≤ 1)
include hb'

/-- Up to the middle between the windows the share increases until it is `1`. -/
theorem strictMonoOn_gapShare (hb : 0 < b) :
    StrictMonoOn (gapShare δ b) (Icc (-b - δ) (min (-b / 2) (δ - b))) := by
  have hp := Real.pi_gt_three
  have hd : ∀ x, HasDerivAt (gapShare δ b) (windowBump δ (x + b) / (∫ t in (0)..(2 * Real.pi),
      windowBump δ t) - windowBump δ x / ∫ t in (0)..(2 * Real.pi), windowBump δ t) x := fun x =>
    ((hasDerivAt_turnShare δ (x + b)).comp_add_const x b).sub (hasDerivAt_turnShare δ x)
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Icc, mem_Ioo, lt_min_iff] at hx
  rw [(hd x).deriv, ← sub_div]
  refine div_pos (sub_pos.2 ?_) (integral_windowBump_pos hδ (by linarith))
  have hcos : ∀ c, |x + b| < c → c ≤ Real.pi → Real.cos c < Real.cos (x + b) := fun c h h' => by
    rw [← Real.cos_abs (x + b)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) h' h
  have h1 := hcos δ (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith)
  have h2 := hcos (-x) (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith)
  rw [Real.cos_neg] at h2
  rcases le_or_gt (Real.cos x) (Real.cos δ) with h3 | h3
  · rw [windowBump_eq_zero_iff.2 h3]
    exact expNegInvGlue.pos_of_pos (sub_pos.2 h1)
  · exact expNegInvGlue_lt_of_pos_of_lt (sub_pos.2 h3) (sub_lt_sub_right h2 _)

/-- If the share in the middle is less than one half, it is so everywhere. -/
theorem gapShare_lt (hb : 0 ≤ b) (h : turnShare δ (b / 2) < 1 / 4) {x : ℝ} (h1 : -2 ≤ x)
    (h2 : x ≤ 1) : gapShare δ b x < 1 / 2 := by
  have hp := Real.pi_gt_three
  wlog hx : x ≤ -b / 2 generalizing x
  · rw [← gapShare_neg_sub]
    exact this (by linarith) (by linarith) (by linarith)
  rcases le_or_gt x (-b - δ) with h3 | h3
  · rw [gapShare_of_le hδ hδ' hb (by linarith) h3]
    norm_num
  have h4 : b / 2 < δ := by
    by_contra! h4
    rw [turnShare_eq_half hδ (by linarith) h4 (by linarith)] at h
    norm_num at h
  rcases hb.eq_or_lt with rfl | hb
  · simp [gapShare]
  have h6 := (strictMonoOn_gapShare hδ hδ' hb' hb).monotoneOn (a := x) (b := -b / 2)
  rw [min_eq_left (by linarith)] at h6
  refine (h6 ⟨h3.le, hx⟩ ⟨by linarith, le_rfl⟩ hx).trans_lt ?_
  rw [gapShare_half]
  linarith

/-- If the share in the middle is more than one half, there are just two points at which it is one
half. -/
theorem exists_gapShare_eq (hb : 0 ≤ b) (h : 1 / 4 < turnShare δ (b / 2)) :
    ∃ c, -b - δ < c ∧ c < -b / 2 ∧
      ∀ x, -2 ≤ x → x ≤ 1 → (1 / 2 < gapShare δ b x ↔ c < x ∧ x < -b - c) ∧
        (gapShare δ b x = 1 / 2 ↔ x = c ∨ x = -b - c) := by
  have hp := Real.pi_gt_three
  rcases hb.eq_or_lt with rfl | hb
  · rw [zero_div, turnShare_zero] at h
    linarith
  have hm := strictMonoOn_gapShare hδ hδ' hb' hb
  have hc : Continuous (gapShare δ b) :=
    ((contDiff_turnShare δ).continuous.comp (continuous_id.add continuous_const)).sub
      (contDiff_turnShare δ).continuous
  have h3 : ∀ x, min (-b / 2) (δ - b) ≤ x → x ≤ -b / 2 → 1 / 2 < gapShare δ b x := by
    intro x h1 h2
    rcases min_le_iff.1 h1 with h1 | h1
    · rw [le_antisymm h2 h1, gapShare_half]
      linarith
    · have h4 := turnShare_lt hδ (by linarith) (show x < 0 by linarith) (by linarith) (by linarith)
      rw [turnShare_zero] at h4
      rw [gapShare, turnShare_eq_half hδ (by linarith) (by linarith) (by linarith)]
      linarith
  set m := min (-b / 2) (δ - b)
  have hm' : -b - δ < m := lt_min (by linarith) (by linarith)
  have h0 : gapShare δ b (-b - δ) = 0 := gapShare_of_le hδ hδ' hb.le (by linarith) le_rfl
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Ioo hm'.le hc.continuousOn
    (show (1 / 2 : ℝ) ∈ Ioo (gapShare δ b (-b - δ)) (gapShare δ b m) from
      ⟨by rw [h0]; norm_num, h3 m le_rfl (min_le_left _ _)⟩)
  have hc3 : c < -b / 2 := hc1.2.trans_le (min_le_left _ _)
  have key : ∀ x, -2 ≤ x → x ≤ -b / 2 → (1 / 2 < gapShare δ b x ↔ c < x) ∧
      (gapShare δ b x = 1 / 2 ↔ x = c) := by
    intro x h1 h2
    rcases le_or_gt x (-b - δ) with h4 | h4
    · rw [gapShare_of_le hδ hδ' hb.le (by linarith) h4]
      exact ⟨iff_of_false (by norm_num) (by linarith [hc1.1]),
        iff_of_false (by norm_num) (by linarith [hc1.1])⟩
    rcases le_or_gt x m with h5 | h5
    · rw [← hc2]
      exact ⟨hm.lt_iff_lt ⟨hc1.1.le, hc1.2.le⟩ ⟨h4.le, h5⟩,
        hm.injOn.eq_iff ⟨h4.le, h5⟩ ⟨hc1.1.le, hc1.2.le⟩⟩
    · have h6 := h3 x h5.le h2
      exact ⟨iff_of_true h6 (hc1.2.trans h5), iff_of_false h6.ne' (hc1.2.trans h5).ne'⟩
  refine ⟨c, hc1.1, hc3, fun x h1 h2 => ?_⟩
  rcases le_total x (-b / 2) with h4 | h4
  · obtain ⟨h5, h6⟩ := key x h1 h4
    rw [h5, h6]
    exact ⟨(and_iff_left (by linarith)).symm, (or_iff_left (by linarith)).symm⟩
  · obtain ⟨h5, h6⟩ := key (-b - x) (by linarith) (by linarith)
    rw [gapShare_neg_sub] at h5 h6
    rw [h5, h6]
    constructor
    · exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.2]⟩
    · exact ⟨fun h => .inr (by linarith), fun h => by rcases h with h | h <;> linarith⟩

end

/-! ### The gap -/

variable {ε r δ t₀ β : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 6) (ht₀ : 7 / 8 ≤ 3 * t₀ - 1) (ht₁ : t₀ ≤ 1)
  (hβ : fingerEnd δ t₀ = 2 * Real.pi - β) (hβ₀ : 4 * δ ≤ β) (hβ₁ : β ≤ 1)
include hδ hδ' hβ

/-- The gap becomes smaller. -/
theorem two_pi_sub_fingerEnd_mem {t : ℝ} (ht : t₀ ≤ t) : 2 * Real.pi - fingerEnd δ t ∈ Icc 0 β := by
  have h := mul_le_mul_of_nonneg_left
    (monotone_restProfile (show 3 * t₀ - 2 ≤ 3 * t - 2 by linarith))
    (show 0 ≤ 2 * Real.pi - 4 * δ by linarith [Real.pi_gt_three])
  refine ⟨sub_nonneg.2 (fingerEnd_mem hδ hδ' t).2, ?_⟩
  simp only [fingerEnd] at hβ ⊢
  linarith

include ht₀

/-- Outside the gap of the width `β`, and its margins of width `δ`, the finger is at rest. -/
theorem growth_eq_of_gap {t θ : ℝ} (ht : t₀ ≤ t)
    (hθ : ∀ k : ℤ, β / 2 + δ < |θ + β / 2 - k * (2 * Real.pi)|) :
    growth ε r δ (t, θ) = growth ε r δ (t₀, θ) := by
  obtain ⟨h1, h2⟩ := two_pi_sub_fingerEnd_mem hδ hδ' hβ ht
  rw [growth_of_ge ht₀, growth_of_ge (by linarith)]
  congr 1
  refine turningWave_eq_of_forall fun c hc => windowBump_eq_zero_of_forall hδ fun k => ?_
  rw [uIcc_of_ge (by linarith)] at hc
  have h3 := hθ (k + 1)
  have h4 := abs_sub_abs_le_abs_sub (θ + β / 2 - (k + 1 : ℤ) * (2 * Real.pi))
    (c - (2 * Real.pi - β / 2))
  have h5 : |c - (2 * Real.pi - β / 2)| ≤ β / 2 := abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  rw [show θ + β / 2 - (k + 1 : ℤ) * (2 * Real.pi) - (c - (2 * Real.pi - β / 2)) =
    θ - c - k * (2 * Real.pi) by push_cast; ring] at h4
  linarith

include ht₁ hβ₀ hβ₁

/-- **The finger closes up** at one moment `τ`. -/
theorem exists_closing_time (hr : 0 < r) : ∃ τ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (t < τ → Knot.IsCutProfile fun q =>
      growth ε r δ (t₀ + restProfile t * (1 - t₀), -β / 2 + (β / 2 + δ) * q)) ∧
    (τ < t → Knot.IsThroughProfile fun q =>
      growth ε r δ (t₀ + restProfile t * (1 - t₀), -β / 2 + (β / 2 + δ) * q)) := by
  have hp := Real.pi_gt_three
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set s : ℝ → ℝ := fun t => t₀ + restProfile t * (1 - t₀) with hs
  -- the width of the gap
  set b : ℝ → ℝ := fun t => 2 * Real.pi - fingerEnd δ (s t) with hbdef
  have hs0 : ∀ t, t₀ ≤ s t := fun t => le_add_of_nonneg_right
    (mul_nonneg (restProfile_mem_Icc t).1 (sub_nonneg.2 ht₁))
  have hb : ∀ t, b t ∈ Icc 0 β := fun t => two_pi_sub_fingerEnd_mem hδ hδ' hβ (hs0 t)
  have hg : ∀ t x, growth ε r δ (s t, x) = r ^ 2 * (1 - 2 * gapShare δ (b t) x) := fun t x => by
    rw [growth_of_ge (by linarith [hs0 t]), ← turningWave_two_pi_sub hδ (by linarith),
      sub_sub_cancel]
  have hcb : Continuous b := continuous_const.sub ((contDiff_fingerEnd δ).continuous.comp
    (continuous_const.add (contDiff_restProfile.continuous.mul continuous_const)))
  have hb0 : b 0 = β := by
    simp only [hbdef, hs, restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num), zero_mul, add_zero,
      hβ, sub_sub_cancel]
  have hb1 : b 1 = 0 := by
    simp only [hbdef, hs, restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num), one_mul,
      add_sub_cancel, fingerEnd_of_ge (show (7 / 8 : ℝ) ≤ 3 * 1 - 2 by norm_num), sub_self]
  obtain ⟨τ, hτ, hτ'⟩ := intermediate_value_Ioo' (f := fun t => turnShare δ (b t / 2)) zero_le_one
    ((contDiff_turnShare δ).continuous.comp (hcb.div_const 2)).continuousOn
    (show (1 / 4 : ℝ) ∈ Ioo _ _ by
      rw [hb0, hb1, zero_div, turnShare_zero,
        turnShare_eq_half hδ (by linarith) (by linarith) (by linarith)]
      norm_num)
  beta_reduce at hτ'
  have hτ0 : 0 < b τ := by
    refine (hb τ).1.lt_of_ne fun h => ?_
    rw [← h, zero_div, turnShare_zero] at hτ'
    norm_num at hτ'
  have hτδ : b τ / 2 < δ := by
    by_contra! h
    rw [turnShare_eq_half hδ (by linarith) h (by linarith [(hb τ).2])] at hτ'
    norm_num at hτ'
  -- neither the time nor the end of the finger rests about the moment `τ`
  have hms : Monotone s := fun u v h => add_le_add_right
    (mul_le_mul_of_nonneg_right (monotone_restProfile h) (sub_nonneg.2 ht₁)) t₀
  have ht₁' : t₀ < 1 := ht₁.lt_of_ne fun h => by
    rw [h, fingerEnd_of_ge (by norm_num)] at hβ
    linarith
  have h1 : 1 / 8 < τ := by
    by_contra! h
    have : b τ = b 0 := by
      simp only [hbdef, hs, restProfile_of_le h,
        restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num)]
    linarith
  have h2 : τ < 7 / 8 := by
    by_contra! h
    have : b τ = b 1 := by
      simp only [hbdef, hs, restProfile_of_ge h,
        restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]
    linarith
  have h3 : 1 / 8 < 3 * s τ - 2 := by
    by_contra! h
    have : b τ = 2 * Real.pi - 4 * δ := by simp only [hbdef, fingerEnd_of_le h]
    linarith
  have h4 : 3 * s τ - 2 < 7 / 8 := by
    by_contra! h
    have : b τ = 0 := by simp only [hbdef, fingerEnd_of_ge h, sub_self]
    linarith
  have hlt : ∀ {u v}, u < v → u ≤ τ → τ ≤ v → b v < b u := by
    intro u v h hu hv
    have h5 : s u < s v := by
      have := mul_lt_mul_of_pos_right (restProfile_lt h (hu.trans_lt h2) (h1.trans_le hv))
        (sub_pos.2 ht₁')
      simp only [hs]
      linarith
    have h6 := restProfile_lt (show 3 * s u - 2 < 3 * s v - 2 by linarith)
      (by linarith [hms hu]) (by linarith [hms hv])
    have h7 := mul_lt_mul_of_pos_left h6 (show 0 < 2 * Real.pi - 4 * δ by linarith)
    simp only [hbdef, fingerEnd]
    linarith
  have hw : 0 < β / 2 + δ := by linarith
  refine ⟨τ, hτ, fun t ht => ⟨fun h => ?_, fun h q hq => ?_⟩⟩
  · have h5 : 1 / 4 < turnShare δ (b t / 2) := by
      rw [← hτ']
      exact turnShare_lt hδ (by linarith) (by linarith [hlt h h.le le_rfl]) hτδ
        (by linarith [(hb t).1])
    obtain ⟨c, hc1, hc2, hc⟩ := exists_gapShare_eq hδ hδ' ((hb t).2.trans hβ₁) (hb t).1 h5
    have hbt := (hb t).2
    refine ⟨(c + β / 2) / (β / 2 + δ), (-b t - c + β / 2) / (β / 2 + δ), ?_, ?_, ?_, fun q hq => ?_⟩
    · rw [lt_div_iff₀ hw]
      linarith
    · exact div_lt_div_of_pos_right (by linarith) hw
    · rw [div_lt_one hw]
      linarith
    · have h6 := mul_le_mul_of_nonneg_left hq.1 hw.le
      have h7 := mul_le_mul_of_nonneg_left hq.2 hw.le
      obtain ⟨h8, h9⟩ := hc (-β / 2 + (β / 2 + δ) * q) (by linarith) (by linarith)
      simp only [show ∀ x, growth ε r δ (t₀ + restProfile t * (1 - t₀), x) = _ from hg t]
      rw [div_lt_iff₀ hw, lt_div_iff₀ hw, eq_div_iff hw.ne', eq_div_iff hw.ne']
      constructor
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨h10, h11⟩ := h8.1 (by linarith [(pos_iff_neg_of_mul_neg h).1 hr2])
          constructor <;> linarith
        · exact mul_neg_of_pos_of_neg hr2
            (by linarith [h8.2 ⟨by linarith [h.1], by linarith [h.2]⟩])
      · rw [mul_eq_zero, or_iff_right hr2.ne']
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rcases h9.1 (by linarith) with h | h
          · exact .inl (by linarith)
          · exact .inr (by linarith)
        · have := h9.2 (h.imp (fun h => by linarith) fun h => by linarith)
          linarith
  · have h5 : turnShare δ (b t / 2) < 1 / 4 := by
      rw [← hτ']
      exact turnShare_lt hδ (by linarith) (by linarith [hlt h le_rfl h.le])
        (by linarith [hlt h le_rfl h.le]) (by linarith)
    have h6 := mul_le_mul_of_nonneg_left hq.1 hw.le
    have h7 := mul_le_mul_of_nonneg_left hq.2 hw.le
    have h8 := gapShare_lt hδ hδ' ((hb t).2.trans hβ₁) (hb t).1 h5
      (x := -β / 2 + (β / 2 + δ) * q) (by linarith) (by linarith)
    exact (mul_pos hr2 (by linarith)).trans_eq (hg t _).symm

end FoamCat.KirbyColour

end
