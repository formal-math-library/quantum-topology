/-
The levels of the projective plane for the times of three changes of a crossing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LineCoordinate
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Triple
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Levels for the times of three changes

During the three changes of a crossing the direction of the diagonal turns once around the circle,
but it rests between the changes.  There is a coordinate of the circle less a point which never
rests, which follows the direction near the middles of the changes, and which between them is on the
same arc.

## Main results

* `FurtherProofs.SkeinTriangle.inv_direction_turnAxis`: the direction as a time on the clock.
* `FurtherProofs.SkeinTriangle.exists_isClock`: the coordinate.
-/

open InstantonFloer.CubeExample
open FurtherProofs.InstantonKnot (direction direction_real_mul)
open FurtherProofs.InstantonKnot.Circuit
open scoped ContDiff Manifold Topology
open Set Filter

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-- The way from the middle of a change, in the times of the clock. -/
def turnTime (s : ℝ) : ℝ := 3 / (2 * Real.pi) * Real.arctan (√3 * s)

theorem strictMono_turnTime : StrictMono turnTime := fun s t h =>
  mul_lt_mul_of_pos_left (Real.arctan_strictMono (mul_lt_mul_of_pos_left h (by positivity)))
    (by positivity)

theorem turnTime_one : turnTime 1 = 1 / 2 := by
  rw [turnTime, mul_one, Real.arctan_sqrt_three]
  field_simp

theorem turnTime_neg (s : ℝ) : turnTime (-s) = -turnTime s := by
  rw [turnTime, turnTime, mul_neg, Real.arctan_neg, mul_neg]

theorem turnTime_zero : turnTime 0 = 0 := by
  rw [turnTime, mul_zero, Real.arctan_zero, mul_zero]

/-- **The direction of the diagonal**, as a time on the clock. -/
theorem inv_direction_turnAxis (j : Fin 3) (t : ℝ) :
    (direction (turnAxis j t))⁻¹ = clock (5 / 2 - j + turnTime (saddleTime t)) := by
  set T := saddleTime t with hT
  set a := Real.arctan (√3 * T) with ha
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √(1 + (√3 * T) ^ 2) := by positivity
  have h1 : ((Circle.exp (-a) : Circle) : ℂ) = ⟨Real.cos a, -Real.sin a⟩ := by
    rw [Circle.coe_exp]
    exact Complex.ext ((Complex.exp_ofReal_mul_I_re _).trans (Real.cos_neg a))
      ((Complex.exp_ofReal_mul_I_im _).trans (Real.sin_neg a))
  have h2 : (root 1 : ℂ) + T * (1 - root 2) =
      √(1 + (√3 * T) ^ 2) * (root 1 * Circle.exp (-a)) := by
    rw [h1, ha, Real.cos_arctan, Real.sin_arctan]
    apply Complex.ext <;> simp [coe_root]
    · field_simp
      linear_combination (-T) * h3
    · field_simp
      ring
  have h4 : turnAxis j t = (√(1 + (√3 * T) ^ 2) / 2 : ℝ) *
      ((root (j + 1) * root 1 * Circle.exp (-a) : Circle) : ℂ) := by
    show (root (j + 1) : ℂ) * (root 1 + T * (1 - root 2)) / 2 = _
    rw [h2]
    push_cast
    ring
  rw [h4, direction_real_mul (by positivity), clock, turnTime, root, root, ← Circle.exp_add,
    ← Circle.exp_add, ← Circle.exp_neg, Circle.exp_eq_exp]
  refine ⟨![-2, -2, -1] j, ?_⟩
  fin_cases j <;> simp <;> field_simp <;> ring

/-- The times of an arc. -/
theorem clock_mem_arc_iff {k : Fin 3} {u : ℝ} :
    clock u ∈ arc k ↔ ∃ n : ℤ, |u - (k + n * 3)| < 1 / 2 := by
  rw [← image_clock]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨n, hn⟩ := clock_eq_clock_iff.1 h.symm
    refine ⟨n, ?_⟩
    rw [hn, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  · rintro ⟨n, hn⟩
    rw [abs_lt] at hn
    exact ⟨2 * (u - (k + n * 3)), ⟨by linarith [hn.1], by linarith [hn.2]⟩,
      clock_eq_clock_iff.2 ⟨-n, by push_cast; ring⟩⟩

/-- Times nearest to the same integer are on the same arc. -/
theorem clock_mem_arc_congr {u v : ℝ} (k : Fin 3) (N : ℤ) (hu : |u - N| < 1 / 2)
    (hv : |v - N| < 1 / 2) : clock u ∈ arc k ↔ clock v ∈ arc k := by
  refine clock_mem_arc_iff.trans (Iff.trans (exists_congr fun n => ?_) clock_mem_arc_iff.symm)
  have h {u v : ℝ} (hu : |u - N| < 1 / 2) (hv : |v - N| < 1 / 2)
      (hn : |u - (k + n * 3)| < 1 / 2) : |v - (k + n * 3)| < 1 / 2 := by
    have h1 : |((N - ((k : ℕ) + n * 3) : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [abs_lt] at hu hn ⊢
      constructor <;> linarith
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero] at h1
    rw [h1] at hv
    exact_mod_cast hv
  exact ⟨h hu hv, h hv hu⟩

/-- The turns grow all the time. -/
private theorem contDiff_turnTime {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (a b : ℝ) :
    ContDiff ℝ ∞ (fun t => a + l * turnTime (m * t + b)) ∧
      ∀ t, 0 < deriv (fun t => a + l * turnTime (m * t + b)) t := by
  refine ⟨contDiff_const.add (contDiff_const.mul (contDiff_const.mul
    (Real.contDiff_arctan.comp (by fun_prop)))), fun t => ?_⟩
  have h1 : HasDerivAt (fun t => √3 * (m * t + b)) (√3 * m) t :=
    ((((hasDerivAt_id t).const_mul m).add_const b).const_mul √3).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => a + l * turnTime (m * t + b)) _ t :=
    ((h1.arctan.const_mul (3 / (2 * Real.pi))).const_mul l).const_add a
  rw [h2.deriv]
  positivity

/-- A time on the clock for every time of three changes, with no rests. -/
private theorem exists_time {τ : Fin 3 → ℝ} (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0) :
    ∃ V : ℝ → ℝ, ContDiff ℝ ∞ V ∧ (∀ t, 0 < deriv V t) ∧ range V = Ioo 0 3 ∧
      ∀ (j : Fin 3), ∀ t ∈ Icc (τ j + 3 / 8) (τ j + 5 / 8),
        V t = 5 / 2 - j + turnTime (2 * (t - τ j) - 1) := by
  let R (t : ℝ) : ℝ := 3 / 2 + 2 * turnTime (1 * t + 0)
  let B (j : Fin 3) (t : ℝ) : ℝ := 5 / 2 - j + 1 * turnTime (2 * t + -(2 * τ j + 1))
  have hR : ContDiff ℝ ∞ R ∧ ∀ t, 0 < deriv R t := contDiff_turnTime two_pos one_pos _ _
  have hB (j : Fin 3) : ContDiff ℝ ∞ (B j) ∧ ∀ t, 0 < deriv (B j) t :=
    contDiff_turnTime one_pos two_pos _ _
  have hR0 (t : ℝ) : 0 < R t := by
    have h1 := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan (√3 * (1 * t + 0)))
      (show 0 < 3 / Real.pi by positivity)
    have h2 : 3 / Real.pi * -(Real.pi / 2) = -(3 / 2) := by field_simp
    have h3 : R t = 3 / 2 + 3 / Real.pi * Real.arctan (√3 * (1 * t + 0)) := by
      simp only [R, turnTime]
      ring
    linarith
  have hR1 (t : ℝ) : R (-t) = 3 - R t := by
    simp only [R, one_mul, add_zero, turnTime_neg]
    ring
  have hR2 {ε : ℝ} (hε : 0 < ε) (c : ℝ) : ∃ a < c, R a < ε := by
    have h1 : Tendsto R atBot (𝓝 (3 / 2 + 2 * (3 / (2 * Real.pi) * -(Real.pi / 2)))) := by
      refine ((((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ?_).const_mul
        _).const_mul _).const_add _
      simp only [one_mul, add_zero]
      exact tendsto_id.const_mul_atBot (by positivity)
    have h2 : 3 / 2 + 2 * (3 / (2 * Real.pi) * -(Real.pi / 2)) = 0 := by
      field_simp
      ring
    rw [h2] at h1
    exact ((eventually_lt_atBot c).and (h1.eventually (gt_mem_nhds hε))).exists
  have hb (s : ℝ) (hs : |s| < 1) : |turnTime s| < 1 / 2 := by
    rw [abs_lt] at hs ⊢
    rw [← turnTime_one, ← turnTime_neg]
    exact ⟨strictMono_turnTime hs.1, strictMono_turnTime hs.2⟩
  have hB' (j : Fin 3) : 2 - j < B j (τ j + 3 / 8) ∧ B j (τ j + 5 / 8) < 3 - j := by
    have h1 := (abs_lt.1 (hb (2 * (τ j + 3 / 8) + -(2 * τ j + 1))
      (abs_lt.2 ⟨by linarith, by linarith⟩))).1
    have h2 := (abs_lt.1 (hb (2 * (τ j + 5 / 8) + -(2 * τ j + 1))
      (abs_lt.2 ⟨by linarith, by linarith⟩))).2
    constructor <;> simp only [B] <;> linarith
  have hB₂ : 0 < B 2 (τ 2 + 3 / 8) ∧ B 2 (τ 2 + 5 / 8) < 1 := by convert hB' 2 using 2 <;> norm_num
  have hB₁ : 1 < B 1 (τ 1 + 3 / 8) ∧ B 1 (τ 1 + 5 / 8) < 2 := by convert hB' 1 using 2 <;> norm_num
  have hB₀ : 2 < B 0 (τ 0 + 3 / 8) ∧ B 0 (τ 0 + 5 / 8) < 3 := by convert hB' 0 using 2 <;> norm_num
  obtain ⟨a, ha, ha'⟩ := hR2 hB₂.1 (τ 2 + 3 / 8)
  obtain ⟨b, hb, hb'⟩ := hR2 (sub_pos.2 hB₀.2) (-(τ 0 + 5 / 8))
  obtain ⟨V₁, hV₁, hV₁', l₁, r₁⟩ := RibbonGraphB.exists_smooth_increasing_glue hR.1 (hB 2).1
    hR.2 (hB 2).2 ha ha'
  obtain ⟨V₂, hV₂, hV₂', l₂, r₂⟩ := RibbonGraphB.exists_smooth_increasing_glue hV₁ (hB 1).1 hV₁'
    (hB 1).2 (show τ 2 + 5 / 8 < τ 1 + 3 / 8 by linarith)
    (by rw [r₁ _ (by linarith)]; exact hB₂.2.trans hB₁.1)
  obtain ⟨V₃, hV₃, hV₃', l₃, r₃⟩ := RibbonGraphB.exists_smooth_increasing_glue hV₂ (hB 0).1 hV₂'
    (hB 0).2 (show τ 1 + 5 / 8 < τ 0 + 3 / 8 by linarith)
    (by rw [r₂ _ (by linarith)]; exact hB₁.2.trans hB₀.1)
  obtain ⟨V, hV, hV', l, r⟩ := RibbonGraphB.exists_smooth_increasing_glue hV₃ hR.1 hV₃'
    hR.2 (lt_neg_of_lt_neg hb) (by
      rw [r₃ _ (by linarith)]
      exact (lt_sub_comm.1 hb').trans_eq (hR1 b).symm)
  have h2 := (strictMono_of_deriv_pos hV').monotone
  have h3 (t : ℝ) (h : t ≤ a) : V t = R t := by
    rw [l t (by linarith), l₃ t (by linarith), l₂ t (by linarith), l₁ t h]
  refine ⟨V, hV, hV', Subset.antisymm ?_ fun u hu => ?_, fun j t ht => ?_⟩
  · rintro _ ⟨t, rfl⟩
    have h4 := h2 (min_le_left t a)
    have h5 := h2 (le_max_left t (-b))
    rw [h3 _ (min_le_right t a)] at h4
    rw [r _ (le_max_right t (-b)), ← neg_neg (max t (-b)), hR1] at h5
    exact ⟨(hR0 _).trans_le h4, by linarith [hR0 (-max t (-b))]⟩
  · obtain ⟨s, hs, hs'⟩ := hR2 hu.1 a
    obtain ⟨t, ht, ht'⟩ := hR2 (sub_pos.2 hu.2) b
    refine mem_range_of_exists_le_of_exists_ge hV.continuous ⟨s, (h3 s hs.le).trans_le hs'.le⟩
      ⟨-t, ?_⟩
    rw [r _ (neg_le_neg ht.le), hR1]
    linarith
  · have h4 : V t = B j t :=
      match j, ht with
      | 0, h => (l t h.2).trans (r₃ t h.1)
      | 1, h => (l t (by linarith [h.2])).trans ((l₃ t h.2).trans (r₂ t h.1))
      | 2, h => (l t (by linarith [h.2])).trans ((l₃ t (by linarith [h.2])).trans
          ((l₂ t h.2).trans (r₁ t h.1)))
    rw [h4]
    simp only [B, one_mul]
    ring_nf

/-- **Levels for the times.** -/
theorem exists_isClock {τ : Fin 3 → ℝ} (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0) :
    ∃ c, IsClock τ c ∧ Manifold3.realLine.Preserves Surface.circleOrientation c := by
  obtain ⟨V, hV, hV', hr, hm⟩ := exists_time h₁ h₀
  obtain ⟨c, hc, hc', ho, h⟩ := exists_coordinate 0 hV hV' hr
  have hct (t : ℝ) : c t = clock (V t) := by
    rw [h]
    simp
  have hroot : root 0 = 1 := by simp [root]
  refine ⟨c, ⟨hc, by rw [hc', hroot], fun j => ?_, fun t k => ?_⟩, ho⟩
  · filter_upwards [Icc_mem_nhds (show τ j + 3 / 8 < τ j + 1 / 2 by linarith)
      (show τ j + 1 / 2 < τ j + 5 / 8 by linarith)] with t ht
    have h1 : change τ t = j := match j, ht with
      | 0, h => by rw [change, if_neg (by linarith [h.1]), if_neg (by linarith [h.1])]
      | 1, h => by rw [change, if_neg (by linarith [h.1]), if_pos (by linarith [h.2])]
      | 2, h => by rw [change, if_pos (by linarith [h.2])]
    rw [hct, hm j t ht, tripleAxis, h1, inv_direction_turnAxis, saddleTime_of_sq_le (by
      nlinarith [ht.1, ht.2])]
  · have hmono := strictMono_of_deriv_pos hV'
    have h1 (j : Fin 3) : V (τ j + 1 / 2) = 5 / 2 - j := by
      rw [hm j _ ⟨by linarith, by linarith⟩]
      ring_nf
      rw [turnTime_zero, add_zero]
    have h2 : V t ∈ Ioo 0 3 := hr ▸ mem_range_self t
    have h3 : 3 / 2 - (change τ t : ℕ) < V t ∧ V t < 7 / 2 - (change τ t : ℕ) := by
      have h4 := h1 0
      have h5 := h1 1
      have h6 := h1 2
      rw [change]
      split_ifs with h7 h8 <;> norm_num at h4 h5 h6 ⊢
      · exact ⟨by linarith [h2.1], by linarith [hmono (show t < τ 1 + 1 / 2 by linarith)]⟩
      · exact ⟨by linarith [hmono (show τ 2 + 1 / 2 < t by linarith)],
          by linarith [hmono (show t < τ 0 + 1 / 2 by linarith)]⟩
      · exact ⟨by linarith [hmono (show τ 1 + 1 / 2 < t by linarith)], by linarith [h2.2]⟩
    have h4 := abs_le.1 (abs_saddleTime_le (t - τ (change τ t)))
    have h5 := strictMono_turnTime.monotone h4.1
    have h6 := strictMono_turnTime.monotone h4.2
    rw [turnTime_neg, turnTime_one] at h5
    rw [turnTime_one] at h6
    rw [hct, tripleAxis, inv_direction_turnAxis]
    rcases lt_trichotomy t (τ (change τ t) + 1 / 2) with h8 | h8 | h8
    · have h9 := strictMono_turnTime (saddleTime_neg (sub_lt_iff_lt_add'.2 h8))
      have h10 := hmono h8
      rw [turnTime_zero] at h9
      rw [h1] at h10
      refine clock_mem_arc_congr k (2 - (change τ t : ℕ)) ?_ ?_ <;> push_cast <;>
        exact abs_lt.2 ⟨by linarith [h3.1], by linarith⟩
    · rw [(congrArg V h8).trans (h1 _), sub_eq_of_eq_add' h8, saddleTime_of_sq_le (by norm_num)]
      norm_num [turnTime_zero]
    · have h9 := strictMono_turnTime (saddleTime_pos (lt_sub_iff_add_lt'.2 h8))
      have h10 := hmono h8
      rw [turnTime_zero] at h9
      rw [h1] at h10
      refine clock_mem_arc_congr k (3 - (change τ t : ℕ)) ?_ ?_ <;> push_cast <;>
        exact abs_lt.2 ⟨by linarith [h3.2], by linarith⟩

end FurtherProofs.SkeinTriangle
