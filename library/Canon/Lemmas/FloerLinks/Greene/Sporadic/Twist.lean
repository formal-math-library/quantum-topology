/-
A closed curve on the surface of genus two twisted along the lane of a braid.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Reading
import Canon.Lemmas.FloerLinks.Greene.Sporadic.LaneStrip

/-!
# Twists along the lane

A closed curve that crosses the braid once, straight in the coordinates of the lane, is twisted
`j` times by running `j` times around the lane while it crosses a thin enough strip.

## Main results

* `IsCrossing.exists_isThin`: all small enough widths are thin.
* `IsThin.exists_knot`: the twisted curve is a knot on the surface.
* `IsThin.homotopic`: its class.
* `IsThin.disjoint`, `IsCrossing.eventually_twistCurve_notMem`: what it misses.
-/

open Set Filter Manifold3 Manifold3.TunnelOne
open scoped Manifold Topology ContDiff Real

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid
open Knot.SphereTunnel (S3)

variable {w : ℕ} {a : ℤ} {n : ℕ} {c : ℝ → S3} {t₀ T₀ κ σ η : ℝ} {j : ℤ}

/-- The closed curve `c` crosses the middle line of the lane only at the parameter `t₀`, where it
is the straight line of direction `(κ, σ)` through `(T₀, 0)`. -/
structure IsCrossing (w : ℕ) (a : ℤ) (n : ℕ) (c : ℝ → S3) (t₀ T₀ κ σ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ fun t => (c t : EuclideanSpace ℝ (Fin 4))
  periodic : Function.Periodic c (2 * π)
  injective : ∀ s t, c s = c t → ∃ m : ℤ, s - t = m * (2 * π)
  velocity : ∀ t, deriv (fun t => (c t : EuclideanSpace ℝ (Fin 4))) t ≠ 0
  mem_frontier : ∀ t, c t ∈ frontier sideOne
  slope_ne : σ ≠ 0
  near : ∀ᶠ s in 𝓝 0, c (t₀ + s) = lanePoint w a n (T₀ + κ * s, σ * s)
  meet : ∀ t T, c t = lanePoint w a n (T, 0) → ∃ m : ℤ, t - t₀ = m * (2 * π)

/-- The parameter after the crossing, within half a period. -/
def phase (t₀ t : ℝ) : ℝ := toIcoMod Real.two_pi_pos (-π) (t - t₀)

/-- The profile of a twist: `0` before `-1/2`, `1` after `1/2`. -/
def twistStep (x : ℝ) : ℝ := Real.smoothTransition (x + 1 / 2)

/-- The place in the lane of the curve twisted `j` times, `s` after the crossing. -/
def twistPlace (w : ℕ) (T₀ κ σ : ℝ) (j : ℤ) (η s : ℝ) : ℝ × ℝ :=
  (T₀ + κ * s + w * j * twistStep (s / η), σ * s)

/-- The curve twisted `j` times over the width `η`. -/
def twistCurve (w : ℕ) (a : ℤ) (n : ℕ) (c : ℝ → S3) (t₀ T₀ κ σ : ℝ) (j : ℤ) (η t : ℝ) : S3 :=
  if |phase t₀ t| < η then lanePoint w a n (twistPlace w T₀ κ σ j η (phase t₀ t)) else c t

/-- The width `η` is thin for a crossing: within it the curve is straight and meets the strip of
its width only there, and the strip is a chart of the surface. -/
structure IsThin (w : ℕ) (a : ℤ) (n : ℕ) (c : ℝ → S3) (t₀ T₀ κ σ η : ℝ) : Prop where
  crossing : IsCrossing w a n c t₀ T₀ κ σ
  width_pos : 0 < w
  pos : 0 < η
  small : η < π
  straight : ∀ s, |s| < η → c (t₀ + s) = lanePoint w a n (T₀ + κ * s, σ * s)
  meet : ∀ t T r, |r| < |σ| * η → c t = lanePoint w a n (T, r) →
    ∃ m : ℤ, |t - t₀ - m * (2 * π)| < η
  chart : ∀ p : ℝ × ℝ, |p.2| < |σ| * η →
    ContDiffAt ℝ ∞ (fun p => (lanePoint w a n p : EuclideanSpace ℝ (Fin 4))) p ∧
      Function.Injective (fderiv ℝ
        (fun p => (lanePoint w a n p : EuclideanSpace ℝ (Fin 4))) p) ∧
      lanePoint w a n p ∈ frontier sideOne
  injOn : ∀ p q : ℝ × ℝ, |p.2| < |σ| * η → |q.2| < |σ| * η →
    lanePoint w a n p = lanePoint w a n q → p.2 = q.2 ∧ ∃ m : ℤ, p.1 = q.1 + w * m

/-- The phase lies in the half open period about `0`. -/
theorem phase_mem (t₀ t : ℝ) : -π ≤ phase t₀ t ∧ phase t₀ t < π := by
  have h := toIcoMod_mem_Ico Real.two_pi_pos (-π) (t - t₀)
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

/-- A parameter is the crossing moved by its phase, up to periods. -/
theorem exists_phase (t₀ t : ℝ) : ∃ m : ℤ, t = t₀ + phase t₀ t + m * (2 * π) := by
  refine ⟨toIcoDiv Real.two_pi_pos (-π) (t - t₀), ?_⟩
  have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-π) (t - t₀)
  rw [zsmul_eq_mul] at this
  rw [phase]
  linarith

/-- Within half a period of a copy of the crossing the phase is the distance to it. -/
theorem phase_eq {t : ℝ} {m : ℤ} (h : |t - t₀ - m * (2 * π)| < π) :
    phase t₀ t = t - t₀ - m * (2 * π) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  refine (toIcoMod_eq_iff Real.two_pi_pos).2 ⟨⟨h1.le, by linarith⟩, m, ?_⟩
  rw [zsmul_eq_mul]
  ring

/-- The lane repeats after whole periods. -/
theorem lanePoint_shift (hw : 0 < w) (T r : ℝ) (m : ℤ) :
    lanePoint w a n (T + w * m, r) = lanePoint w a n (T, r) :=
  periodic_shift (fun p => lanePoint_add_period hw p) (T, r) m

/-- Next to the middle the twist has been made fully or not at all. -/
theorem lanePoint_twistPlace (hw : 0 < w) (hη : 0 < η) {s : ℝ} (h : η / 2 ≤ |s|) :
    lanePoint w a n (twistPlace w T₀ κ σ j η s) = lanePoint w a n (T₀ + κ * s, σ * s) := by
  rw [twistPlace, twistStep]
  rcases le_abs'.1 h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by
      have := (div_le_iff₀ hη).2 (show s ≤ -(1 / 2) * η by linarith)
      linarith), mul_zero, add_zero]
  · rw [Real.smoothTransition.one_of_one_le (by
      have := (le_div_iff₀ hη).2 (show 1 / 2 * η ≤ s by linarith)
      linarith), mul_one, lanePoint_shift hw]

/-- The place of the twisted curve in the lane depends smoothly on the parameter. -/
theorem contDiff_twistPlace : ContDiff ℝ ∞ (twistPlace w T₀ κ σ j η) :=
  ((contDiff_const.add (contDiff_const.mul contDiff_id)).add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).add contDiff_const)))).prodMk
      (contDiff_const.mul contDiff_id)

/-- **All small enough widths are thin.** -/
theorem IsCrossing.exists_isThin (h : IsCrossing w a n c t₀ T₀ κ σ) (hw : 0 < w) (hn : 0 < n) :
    ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ → IsThin w a n c t₀ T₀ κ σ η := by
  obtain ⟨ε, hε, hchart, hinj⟩ := exists_lane (a := a) hw hn
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 h.near
  have hσ : 0 < |σ| := abs_pos.2 h.slope_ne
  set d := min (min δ π) (ε / |σ|)
  have hd : 0 < d := lt_min (lt_min hδ Real.pi_pos) (div_pos hε hσ)
  -- away from the crossing the curve misses a strip
  have hfar : ∀ y ∈ Icc (d / 2) (2 * π - d / 2) ×ˢ Icc (0 : ℝ) w,
      ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), y), c (t₀ + z.2.1) ≠ lanePoint w a n (z.2.2, z.1) := by
    rintro ⟨u, T⟩ ⟨hu, -⟩
    have hne : c (t₀ + u) ≠ lanePoint w a n (T, 0) := fun e => by
      obtain ⟨m, hm⟩ := h.meet _ _ e
      have h1 : (0 : ℝ) < m := pos_of_mul_pos_left (by linarith [hu.1]) Real.two_pi_pos.le
      have h2 : (m : ℝ) < 1 := by
        by_contra hle
        nlinarith [hu.2, Real.pi_pos, not_lt.1 hle]
      have h1' : 0 < m := by exact_mod_cast h1
      have h2' : m < 1 := by exact_mod_cast h2
      omega
    have hl : ContinuousAt (lanePoint w a n) (T, 0) :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.2
        (hchart (T, 0) (by simpa using hε)).1.continuousAt
    have hz : ContinuousAt (fun z : ℝ × ℝ × ℝ => (c (t₀ + z.2.1), lanePoint w a n (z.2.2, z.1)))
        ((0 : ℝ), u, T) :=
      ((Topology.IsInducing.subtypeVal.continuous_iff.2 h.smooth.continuous).continuousAt.comp
        (f := fun z : ℝ × ℝ × ℝ => t₀ + z.2.1) (by fun_prop)).prodMk
        (ContinuousAt.comp (g := lanePoint w a n) (f := fun z : ℝ × ℝ × ℝ => (z.2.2, z.1))
          (x := ((0 : ℝ), u, T)) hl (Continuous.continuousAt (by fun_prop)))
    exact hz.preimage_mem_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)
  obtain ⟨ρ, hρ, hmiss⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun r y => c (t₀ + y.1) ≠ lanePoint w a n (y.2, r)) hfar)
  refine ⟨min (d / 2) (min ε ρ / |σ|), lt_min (by linarith) (div_pos (lt_min hε hρ) hσ),
    fun η hη0 hη => ?_⟩
  have hη1 : η ≤ d / 2 := hη.trans (min_le_left _ _)
  have hη2 : |σ| * η ≤ min ε ρ := by
    have := (le_div_iff₀ hσ).1 (hη.trans (min_le_right _ _))
    linarith
  have hd1 : d ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hd2 : d ≤ π := (min_le_left _ _).trans (min_le_right _ _)
  have hstraight : ∀ s, |s| < d → c (t₀ + s) = lanePoint w a n (T₀ + κ * s, σ * s) :=
    fun s hs => hnear (by rw [Real.dist_eq, sub_zero]; linarith)
  refine ⟨h, hw, hη0, by linarith, fun s hs => hstraight s (by linarith), ?_,
    fun p hp => hchart p (by linarith [min_le_left ε ρ]),
    fun p q hp hq => hinj p q (by linarith [min_le_left ε ρ]) (by linarith [min_le_left ε ρ])⟩
  intro t T r hr he
  obtain ⟨m, hm⟩ := exists_phase t₀ t
  obtain ⟨p1, p2⟩ := phase_mem t₀ t
  have hct : c t = c (t₀ + phase t₀ t) := by
    conv_lhs => rw [hm]
    exact h.periodic.int_mul m _
  by_cases hs : |phase t₀ t| < d / 2
  · rw [hct, hstraight _ (by linarith)] at he
    have hb : |σ * phase t₀ t| < ε := by
      rw [abs_mul]
      have := (le_div_iff₀ hσ).1 (min_le_right (min δ π) (ε / |σ|))
      nlinarith
    obtain ⟨h1, -⟩ := hinj _ _ hb (by linarith [min_le_left ε ρ]) he
    simp only at h1
    refine ⟨m, ?_⟩
    rw [show t - t₀ - m * (2 * π) = phase t₀ t by linarith]
    rw [← h1, abs_mul] at hr
    exact lt_of_mul_lt_mul_left hr hσ.le
  exfalso
  have hT : toIcoMod (show (0 : ℝ) < w by exact_mod_cast hw) 0 T ∈ Icc (0 : ℝ) w := by
    obtain ⟨q1, q2⟩ := toIcoMod_mem_Ico' (show (0 : ℝ) < w by exact_mod_cast hw) T
    exact ⟨q1, q2.le⟩
  obtain ⟨u, hu, huc⟩ : ∃ u ∈ Icc (d / 2) (2 * π - d / 2), c t = c (t₀ + u) := by
    rcases le_or_gt 0 (phase t₀ t) with h0 | h0
    · rw [abs_of_nonneg h0] at hs
      exact ⟨_, ⟨not_lt.1 hs, by linarith⟩, hct⟩
    · rw [abs_of_neg h0] at hs
      refine ⟨phase t₀ t + 2 * π, ⟨by linarith, by linarith [not_lt.1 hs]⟩, ?_⟩
      rw [hct, ← add_assoc]
      exact (h.periodic _).symm
  refine hmiss (y := r) (by rw [Real.dist_eq, sub_zero]; linarith [min_le_right ε ρ])
    (u, _) ⟨hu, hT⟩ ?_
  rw [← huc, he]
  refine Eq.trans ?_ (lanePoint_shift hw _ r
    (toIcoDiv (show (0 : ℝ) < w by exact_mod_cast hw) 0 T))
  congr 2
  have := toIcoMod_add_toIcoDiv_zsmul (show (0 : ℝ) < w by exact_mod_cast hw) 0 T
  rw [zsmul_eq_mul] at this
  simp only [zsmul_eq_mul]
  linarith

namespace IsThin

variable (h : IsThin w a n c t₀ T₀ κ σ η)

include h

/-- Parameters in the width stay within its strip. -/
theorem width_mul {s : ℝ} (hs : |s| < η) : |σ * s| < |σ| * η := by
  rw [abs_mul]
  exact mul_lt_mul_of_pos_left hs (abs_pos.2 h.crossing.slope_ne)

/-- Within the width of a copy of the crossing the twisted curve runs in the lane. -/
theorem twistCurve_add {s : ℝ} (m : ℤ) (hs : |s| < η) :
    twistCurve w a n c t₀ T₀ κ σ j η (t₀ + s + m * (2 * π)) =
      lanePoint w a n (twistPlace w T₀ κ σ j η s) := by
  have hp : phase t₀ (t₀ + s + m * (2 * π)) = s := by
    rw [phase_eq (m := m) (by
      rw [show t₀ + s + m * (2 * π) - t₀ - m * (2 * π) = s by ring]
      exact hs.trans h.small)]
    ring
  rw [twistCurve, hp, if_pos hs]

/-- Outside half the width the twisted curve is the curve. -/
theorem twistCurve_eq {t : ℝ} (hs : η / 2 ≤ |phase t₀ t|) :
    twistCurve w a n c t₀ T₀ κ σ j η t = c t := by
  rw [twistCurve]
  split
  · rename_i hlt
    rw [lanePoint_twistPlace h.width_pos h.pos hs, ← h.straight _ hlt]
    obtain ⟨m, hm⟩ := exists_phase t₀ t
    conv_rhs => rw [hm]
    exact (h.crossing.periodic.int_mul m _).symm
  · rfl

/-- The twisted curve closes after a period. -/
theorem twistCurve_periodic :
    Function.Periodic (twistCurve w a n c t₀ T₀ κ σ j η) (2 * π) := fun t => by
  have hp : phase t₀ (t + 2 * π) = phase t₀ t := by
    rw [phase, phase, show t + 2 * π - t₀ = t - t₀ + 2 * π by ring, toIcoMod_add_right]
  rw [twistCurve, twistCurve, hp, h.crossing.periodic t]

/-- The twisted curve lies on the surface. -/
theorem mem_frontier (t : ℝ) : twistCurve w a n c t₀ T₀ κ σ j η t ∈ frontier sideOne := by
  rw [twistCurve]
  split
  · rename_i hlt
    exact (h.chart _ (h.width_mul hlt)).2.2
  · exact h.crossing.mem_frontier t

/-- Near every parameter the twisted curve is the curve or runs in the lane. -/
theorem eventually_eq (t : ℝ) :
    twistCurve w a n c t₀ T₀ κ σ j η =ᶠ[𝓝 t] c ∨
      ∃ m : ℤ, |t - t₀ - m * (2 * π)| < η ∧ twistCurve w a n c t₀ T₀ κ σ j η =ᶠ[𝓝 t]
        fun S => lanePoint w a n (twistPlace w T₀ κ σ j η (S - t₀ - m * (2 * π))) := by
  by_cases hs : |phase t₀ t| < η
  · obtain ⟨m, hm⟩ := exists_phase t₀ t
    have e : t - t₀ - m * (2 * π) = phase t₀ t := by linarith
    refine Or.inr ⟨m, e ▸ hs, ?_⟩
    filter_upwards [(isOpen_lt (f := fun S => |S - t₀ - m * (2 * π)|) (by fun_prop)
      continuous_const).mem_nhds (show |t - t₀ - m * (2 * π)| < η by rwa [e])] with S hS
    conv_lhs => rw [show S = t₀ + (S - t₀ - m * (2 * π)) + m * (2 * π) by ring]
    exact h.twistCurve_add m hS
  · refine Or.inl ?_
    filter_upwards [Metric.ball_mem_nhds t (half_pos h.pos)] with S hS
    refine h.twistCurve_eq (le_of_not_gt fun hlt => hs ?_)
    obtain ⟨m, hm⟩ := exists_phase t₀ S
    rw [Metric.mem_ball, Real.dist_eq] at hS
    have hb : |t - t₀ - m * (2 * π)| < η := by
      rw [show t - t₀ - m * (2 * π) = phase t₀ S - (S - t) by linarith]
      linarith [abs_sub (phase t₀ S) (S - t)]
    rwa [phase_eq (hb.trans h.small)]

/-- The twisted curve is smooth. -/
theorem contDiff_twistCurve :
    ContDiff ℝ ∞ fun t => (twistCurve w a n c t₀ T₀ κ σ j η t : EuclideanSpace ℝ (Fin 4)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases h.eventually_eq (j := j) t with e | ⟨m, hm, e⟩
  · exact h.crossing.smooth.contDiffAt.congr_of_eventuallyEq (e.fun_comp Subtype.val)
  · exact (((h.chart _ (h.width_mul hm)).1).comp
      (f := fun S => twistPlace w T₀ κ σ j η (S - t₀ - m * (2 * π))) t
      (contDiff_twistPlace.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)).contDiffAt
      ).congr_of_eventuallyEq (e.fun_comp Subtype.val)

/-- The twisted curve is immersed. -/
theorem deriv_twistCurve_ne_zero (t : ℝ) :
    deriv (fun t => (twistCurve w a n c t₀ T₀ κ σ j η t : EuclideanSpace ℝ (Fin 4))) t ≠ 0 := by
  rcases h.eventually_eq (j := j) t with e | ⟨m, hm, e⟩
  · rw [show deriv (fun t => (twistCurve w a n c t₀ T₀ κ σ j η t : EuclideanSpace ℝ (Fin 4))) t =
      deriv (fun t => (c t : EuclideanSpace ℝ (Fin 4))) t from
      (e.fun_comp Subtype.val).deriv_eq]
    exact h.crossing.velocity t
  · obtain ⟨hs, hi, -⟩ := h.chart (twistPlace w T₀ κ σ j η (t - t₀ - m * (2 * π))) (h.width_mul hm)
    have hP : HasDerivAt (fun S => twistPlace w T₀ κ σ j η (S - t₀ - m * (2 * π)))
        (deriv (fun S => twistPlace w T₀ κ σ j η (S - t₀ - m * (2 * π))) t) t :=
      (((contDiff_twistPlace (w := w) (T₀ := T₀) (κ := κ) (σ := σ) (j := j) (η := η)).comp
        ((contDiff_id.sub contDiff_const).sub contDiff_const)).differentiable
          (by simp) t).hasDerivAt
    intro h0
    have hd := ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hP
      ).congr_of_eventuallyEq (e.fun_comp Subtype.val)
    have hz := hd.deriv.symm.trans h0
    have := congrArg Prod.snd (hi (hz.trans (map_zero _).symm))
    have h2 : HasDerivAt (fun S => σ * (S - t₀ - m * (2 * π))) (σ * 1) t :=
      (((hasDerivAt_id t).sub_const t₀).sub_const _).const_mul σ
    have h3 : HasDerivAt (fun S => σ * (S - t₀ - m * (2 * π)))
        (deriv (fun S => twistPlace w T₀ κ σ j η (S - t₀ - m * (2 * π))) t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hP
    rw [← h2.unique h3, Prod.snd_zero, mul_one] at this
    exact h.crossing.slope_ne this

/-- The twisted curve is simple. -/
theorem twistCurve_injective {s t : ℝ}
    (he : twistCurve w a n c t₀ T₀ κ σ j η s = twistCurve w a n c t₀ T₀ κ σ j η t) :
    ∃ m : ℤ, s - t = m * (2 * π) := by
  obtain ⟨k, hk⟩ := exists_phase t₀ s
  obtain ⟨l, hl⟩ := exists_phase t₀ t
  have mixed : ∀ u v : ℝ, ¬ |phase t₀ u| < η → |phase t₀ v| < η →
      c u ≠ lanePoint w a n (twistPlace w T₀ κ σ j η (phase t₀ v)) := fun u v hu hv e => by
    obtain ⟨m, hm⟩ := h.meet u _ _ (h.width_mul hv) e
    exact hu (by rwa [phase_eq (hm.trans h.small)])
  simp only [twistCurve] at he
  split_ifs at he with hs ht ht
  · obtain ⟨h1, -⟩ := h.injOn _ _ (h.width_mul hs) (h.width_mul ht) he
    have := mul_left_cancel₀ h.crossing.slope_ne h1
    exact ⟨k - l, by push_cast; linarith⟩
  · exact absurd he.symm (mixed t s ht hs)
  · exact absurd he (mixed s t hs ht)
  · exact h.crossing.injective s t he

/-- **The twisted curve is a knot on the surface.** -/
theorem exists_knot : ∃ k : Knot.Link (𝓡 3) S3 1,
    (∀ t, k 0 t = twistCurve w a n c t₀ T₀ κ σ j η t) ∧ ∀ t, k 0 t ∈ frontier sideOne :=
  ⟨Knot.Link.ofSphereCurve (fun _ t => (twistCurve w a n c t₀ T₀ κ σ j η t : _))
    (fun _ => h.contDiff_twistCurve) (fun _ t => (twistCurve w a n c t₀ T₀ κ σ j η t).2)
    (fun _ t => congrArg Subtype.val (h.twistCurve_periodic t))
    (fun _ => h.deriv_twistCurve_ne_zero)
    (fun i i' _ _ e => ⟨Subsingleton.elim i i', h.twistCurve_injective (Subtype.ext e)⟩),
    fun _ => Subtype.ext rfl, fun t => h.mem_frontier t⟩

/-- **Twists of disjoint curves through different places of the lane are disjoint.** -/
theorem disjoint {c' : ℝ → S3} {t₁ T₁ : ℝ} (h' : IsThin w a n c' t₁ T₁ κ σ η)
    (hcc : ∀ s t, c s ≠ c' t) (hT : ∀ m : ℤ, T₀ ≠ T₁ + w * m) (s t : ℝ) :
    twistCurve w a n c t₀ T₀ κ σ j η s ≠ twistCurve w a n c' t₁ T₁ κ σ j η t := by
  intro he
  simp only [twistCurve] at he
  split_ifs at he with hs ht ht
  · obtain ⟨h1, m, hm⟩ := h.injOn _ _ (h.width_mul hs) (h'.width_mul ht) he
    have := mul_left_cancel₀ h.crossing.slope_ne h1
    simp only [twistPlace, this] at hm
    exact hT m (by linarith)
  · obtain ⟨m, hm⟩ := h'.meet t _ _ (h.width_mul hs) he.symm
    exact ht (by rwa [phase_eq (hm.trans h'.small)])
  · obtain ⟨m, hm⟩ := h.meet s _ _ (h'.width_mul ht) he
    exact hs (by rwa [phase_eq (hm.trans h.small)])
  · exact hcc s t he

end IsThin

/-- Paths with lifts to a simply connected space with the same ends are homotopic. -/
theorem homotopic_of_lift {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [SimplyConnectedSpace S] (G : C(S, X)) {a b : X} {A B : S} (p q : Path a b) (p' q' : Path A B)
    (hp : ∀ u, G (p' u) = p u) (hq : ∀ u, G (q' u) = q u) : p.Homotopic q := by
  have ha : a = G A := by rw [← p.source, ← hp, p'.source]
  have hb : b = G B := by rw [← p.target, ← hp, p'.target]
  have e : ∀ (r : Path a b) (r' : Path A B), (∀ u, G (r' u) = r u) →
      r = (r'.map G.continuous).cast ha hb := fun r r' hr => by
    ext u
    exact (hr u).symm
  rw [e p p' hp, e q q' hq]
  exact (SimplyConnectedSpace.paths_homotopic p' q').map G

/-- A parameter between two ends of a piece is on it. -/
theorem combination_mem {s t : ℝ} (h : s ≤ t) (u : unitInterval) :
    (1 - (u : ℝ)) * s + u * t ∈ Icc s t := by
  have h0 := u.2.1
  have h1 := u.2.2
  constructor <;> nlinarith

/-- **The class of a twisted curve**: along the curve to the crossing, `j` times along the middle
line of the lane, and on along the curve. -/
theorem IsThin.homotopic (h : IsThin w a n c t₀ T₀ κ σ η) (j : ℤ)
    (zk zc zb : C(ℝ, ↥(frontier sideOne)))
    (hk : ∀ t, (zk t : S3) = twistCurve w a n c t₀ T₀ κ σ j η t)
    (hc : ∀ t, (zc t : S3) = c t) (hb : ∀ T, (zb T : S3) = lanePoint w a n (T, 0)) :
    ∃ (e₀ : zk (t₀ - π) = zc (t₀ - π)) (e₁ : zk (t₀ + π) = zc (t₀ + π)) (e₂ : zc t₀ = zb T₀)
      (e₃ : zc t₀ = zb (T₀ + w * j)),
      (pathOn zk (t₀ - π) (t₀ + π)).Homotopic
        ((((pathOn zc (t₀ - π) t₀).trans ((pathOn zb T₀ (T₀ + w * j)).cast e₂ e₃)).trans
          (pathOn zc t₀ (t₀ + π))).cast e₀ e₁) := by
  have hη := h.pos
  have hηπ := h.small
  -- the curves agree off the middle
  have hout : ∀ t, η / 2 ≤ |t - t₀| → |t - t₀| ≤ π → zk t = zc t := by
    intro t h1 h2
    refine Subtype.ext ?_
    rw [hk, hc]
    refine h.twistCurve_eq ?_
    rcases h2.lt_or_eq with h2 | h2
    · rw [phase_eq (m := 0) (by simpa using h2)]
      simpa using h1
    · rcases (abs_eq Real.pi_pos.le).1 h2 with e | e
      · have hp : phase t₀ t = -π := (toIcoMod_eq_iff Real.two_pi_pos).2
          ⟨⟨le_rfl, by linarith [Real.pi_pos]⟩, 1, by rw [one_zsmul]; linarith⟩
        rw [hp, abs_neg, abs_of_pos Real.pi_pos]
        linarith
      · rw [phase, e, toIcoMod_apply_left, abs_neg, abs_of_pos Real.pi_pos]
        linarith
  have hin : ∀ s, |s| < η → (zk (t₀ + s) : S3) = lanePoint w a n (twistPlace w T₀ κ σ j η s) :=
    fun s hs => by
      rw [hk, ← h.twistCurve_add (j := j) 0 hs]
      simp
  have hstr : ∀ s, |s| < η → (zc (t₀ + s) : S3) = lanePoint w a n (T₀ + κ * s, σ * s) :=
      fun s hs => by
    rw [hc, h.straight s hs]
  have e₂ : zc t₀ = zb T₀ := Subtype.ext (by
    rw [hb]; simpa using hstr 0 (by simpa using hη))
  have e₃ : zc t₀ = zb (T₀ + w * j) := e₂.trans (Subtype.ext (by
    rw [hb, hb, lanePoint_shift h.width_pos]))
  have e₀ : zk (t₀ - π) = zc (t₀ - π) := hout _ (by
    rw [show t₀ - π - t₀ = -π by ring, abs_neg, abs_of_pos Real.pi_pos]; linarith) (by
    rw [show t₀ - π - t₀ = -π by ring, abs_neg, abs_of_pos Real.pi_pos])
  have e₁ : zk (t₀ + π) = zc (t₀ + π) := hout _ (by
    rw [add_sub_cancel_left, abs_of_pos Real.pi_pos]; linarith) (by
    rw [add_sub_cancel_left, abs_of_pos Real.pi_pos])
  refine ⟨e₀, e₁, e₂, e₃, ?_⟩
  set m₀ := t₀ - η / 2 with hm₀
  set m₁ := t₀ + η / 2 with hm₁
  have em₀ : zk m₀ = zc m₀ := hout _ (by
    rw [hm₀, show t₀ - η / 2 - t₀ = -(η / 2) by ring, abs_neg, abs_of_pos (half_pos hη)]) (by
    rw [hm₀, show t₀ - η / 2 - t₀ = -(η / 2) by ring, abs_neg, abs_of_pos (half_pos hη)]; linarith)
  have em₁ : zk m₁ = zc m₁ := hout _ (by
    rw [hm₁, add_sub_cancel_left, abs_of_pos (half_pos hη)]) (by
    rw [hm₁, add_sub_cancel_left, abs_of_pos (half_pos hη)]; linarith)
  set B := (pathOn zb T₀ (T₀ + w * j)).cast e₂ e₃
  -- the middle lifts to the strip
  set S : Set (ℝ × ℝ) := {p | |p.2| < |σ| * η}
  have hScvx : Convex ℝ S := fun p hp q hq a b ha hb hab => by
    show |a * p.2 + b * q.2| < _
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    simp only [S, mem_ofPred_eq] at hp hq
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hq
    · calc a * |p.2| + b * |q.2| < a * (|σ| * η) + b * (|σ| * η) := by
            linarith [mul_lt_mul_of_pos_left hp ha', mul_le_mul_of_nonneg_left hq.le hb]
        _ = |σ| * η := by rw [← add_mul, hab, one_mul]
  have hS0 : ((T₀, 0) : ℝ × ℝ) ∈ S := by
    simpa [S] using mul_pos (abs_pos.2 h.crossing.slope_ne) hη
  have : ContractibleSpace S := hScvx.contractibleSpace ⟨_, hS0⟩
  let G : C(S, ↥(frontier sideOne)) := ⟨fun p => ⟨lanePoint w a n p, (h.chart p p.2).2.2⟩, by
    refine Continuous.subtype_mk ?_ _
    refine continuous_iff_continuousAt.2 fun p => ?_
    exact ContinuousAt.comp (g := lanePoint w a n)
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2 (h.chart p p.2).1.continuousAt)
      continuous_subtype_val.continuousAt⟩
  let clamp : ℝ → ℝ := fun s => max (-(η / 2)) (min (η / 2) s)
  have hcl : ∀ s, |clamp s| < η := fun s => by
    rw [abs_lt]
    constructor
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hcl' : ∀ s ∈ Icc (-(η / 2)) (η / 2), clamp s = s := fun s hs => by
    simp only [clamp, min_eq_right hs.2, max_eq_right hs.1]
  let str : C(ℝ, S) := ⟨fun s => ⟨(T₀ + κ * clamp s, σ * clamp s), h.width_mul (hcl s)⟩,
      by fun_prop⟩
  let tw : C(ℝ, S) := ⟨fun s => ⟨twistPlace w T₀ κ σ j η (clamp s), h.width_mul (hcl s)⟩,
    ((contDiff_twistPlace (w := w) (T₀ := T₀) (κ := κ) (σ := σ) (j := j) (η := η)).continuous.comp
      (show Continuous clamp by fun_prop)).subtype_mk _⟩
  let hor : C(ℝ, S) := ⟨fun T => ⟨(T, 0), by simpa [S] using hS0⟩, by fun_prop⟩
  have hl : -(η / 2) ≤ η / 2 := by linarith
  have hlo : clamp (-(η / 2)) = -(η / 2) := hcl' _ ⟨le_rfl, hl⟩
  have hhi : clamp (η / 2) = η / 2 := hcl' _ ⟨hl, le_rfl⟩
  have h0 : clamp 0 = 0 := hcl' _ ⟨by linarith, by linarith⟩
  have s₀ : twistStep (-(η / 2) / η) = 0 := by
    rw [twistStep, show -(η / 2) / η + 1 / 2 = 0 by field_simp; ring]
    exact Real.smoothTransition.zero
  have s₁ : twistStep (η / 2 / η) = 1 := by
    rw [twistStep, show η / 2 / η + 1 / 2 = 1 by field_simp; ring]
    exact Real.smoothTransition.one
  have eA : str (-(η / 2)) = tw (-(η / 2)) := Subtype.ext (by
    simp [str, tw, twistPlace, hlo, s₀])
  have eM : str 0 = hor T₀ := Subtype.ext (by simp [str, hor, h0])
  -- the last piece of the model starts after `j` periods
  let str' : C(ℝ, S) := ⟨fun s => ⟨(T₀ + w * j + κ * clamp s, σ * clamp s), h.width_mul (hcl s)⟩,
    by fun_prop⟩
  have eN : str' 0 = hor (T₀ + w * j) := Subtype.ext (by simp [str', hor, h0])
  have eB : str' (η / 2) = tw (η / 2) := Subtype.ext (by
    simp [str', tw, twistPlace, hhi, s₁]; ring)
  have hmid : (pathOn zk m₀ m₁).Homotopic
      ((((pathOn zc m₀ t₀).trans B).trans (pathOn zc t₀ m₁)).cast em₀ em₁) := by
    refine homotopic_of_lift G _ _ ((pathOn tw (-(η / 2)) (η / 2)).cast eA eB)
      (((pathOn str (-(η / 2)) 0).trans ((pathOn hor T₀ (T₀ + w * j)).cast eM eN)).trans
        (pathOn str' 0 (η / 2))) (fun u => ?_) (fun u => ?_)
    · refine Subtype.ext ?_
      show lanePoint w a n ((pathOn tw _ _ u).1) = _
      rw [pathOn_apply, pathOn_apply]
      have hv := combination_mem hl u
      rw [show (1 - (u : ℝ)) * m₀ + u * m₁ =
        t₀ + ((1 - (u : ℝ)) * -(η / 2) + u * (η / 2)) by rw [hm₀, hm₁]; ring,
        hin _ (by rw [← hcl' _ hv]; exact hcl _)]
      show lanePoint w a n (twistPlace _ _ _ _ _ _ (clamp _)) = _
      rw [hcl' _ hv]
    · refine Subtype.ext ?_
      simp only [Path.cast_coe, Path.trans_apply]
      split_ifs <;> simp only [B, Path.cast_coe, pathOn_apply]
      · rename_i u1 u2
        obtain ⟨v, hv'⟩ : ∃ v : unitInterval, (v : ℝ) = 2 * (2 * u) :=
          ⟨⟨2 * (2 * u), by linarith [u.2.1], by linarith⟩, rfl⟩
        rw [← hv']
        have hv := combination_mem (show -(η / 2) ≤ 0 by linarith) v
        rw [show (1 - (v : ℝ)) * m₀ + v * t₀ = t₀ + ((1 - (v : ℝ)) * -(η / 2) + v * 0) by
          rw [hm₀]; ring, hstr _ (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)]
        show lanePoint w a n (T₀ + κ * clamp _, σ * clamp _) = _
        rw [hcl' _ ⟨hv.1, by linarith [hv.2]⟩]
      · rw [hb]
        rfl
      · rename_i u1
        obtain ⟨v, hv'⟩ : ∃ v : unitInterval, (v : ℝ) = 2 * u - 1 :=
          ⟨⟨2 * u - 1, by linarith, by linarith [u.2.2]⟩, rfl⟩
        rw [← hv']
        have hv := combination_mem (show 0 ≤ η / 2 by linarith) v
        rw [show (1 - (v : ℝ)) * t₀ + v * m₁ = t₀ + ((1 - (v : ℝ)) * 0 + v * (η / 2)) by
          rw [hm₁]; ring, hstr _ (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)]
        show lanePoint w a n (T₀ + w * j + κ * clamp _, σ * clamp _) = _
        rw [hcl' _ ⟨by linarith [hv.1], hv.2⟩, add_right_comm, lanePoint_shift h.width_pos]
  have hfirst : pathOn zk (t₀ - π) m₀ = (pathOn zc (t₀ - π) m₀).cast e₀ em₀ := by
    refine Path.ext (funext fun u => ?_)
    simp only [Path.cast_coe, pathOn_apply]
    obtain ⟨v1, v2⟩ := combination_mem (show t₀ - π ≤ m₀ by rw [hm₀]; linarith) u
    refine hout _ ?_ ?_ <;> rw [abs_of_nonpos (by linarith)] <;> linarith
  have hlast : pathOn zk m₁ (t₀ + π) = (pathOn zc m₁ (t₀ + π)).cast em₁ e₁ := by
    refine Path.ext (funext fun u => ?_)
    simp only [Path.cast_coe, pathOn_apply]
    obtain ⟨v1, v2⟩ := combination_mem (show m₁ ≤ t₀ + π by rw [hm₁]; linarith) u
    refine hout _ ?_ ?_ <;> rw [abs_of_nonneg (by linarith)] <;> linarith
  have assoc : ∀ {x₀ x₁ x₂ x₃ : ↥(frontier sideOne)} (p : Path x₀ x₁) (q : Path x₁ x₂)
      (r : Path x₂ x₃), ((p.trans q).trans r).Homotopic (p.trans (q.trans r)) :=
    fun p q r => ⟨Path.Homotopy.transAssoc p q r⟩
  refine ((pathOn_trans zk _ m₀ _).symm.trans (Path.Homotopic.hcomp (Path.Homotopic.refl _)
    ((pathOn_trans zk m₀ m₁ _).symm.trans
      (Path.Homotopic.hcomp hmid (Path.Homotopic.refl _))))).trans ?_
  rw [hfirst, hlast]
  simp only [← Path.cast_trans]
  -- both sides are the same five pieces
  have main : ((pathOn zc (t₀ - π) m₀).trans
      ((((pathOn zc m₀ t₀).trans B).trans (pathOn zc t₀ m₁)).trans
        (pathOn zc m₁ (t₀ + π)))).Homotopic
      (((pathOn zc (t₀ - π) t₀).trans B).trans (pathOn zc t₀ (t₀ + π))) := by
    refine (Path.Homotopic.hcomp (Path.Homotopic.refl _)
      ((assoc _ _ _).trans (Path.Homotopic.hcomp (Path.Homotopic.refl _)
        (pathOn_trans zc _ _ _)))).trans ?_
    refine (assoc _ _ _).symm.trans (Path.Homotopic.hcomp ?_ (Path.Homotopic.refl _))
    exact (assoc _ _ _).symm.trans
      (Path.Homotopic.hcomp (pathOn_trans zc _ _ _) (Path.Homotopic.refl _))
  exact main

/-- **Thin twists miss a closed set** that the curve and the middle line miss. -/
theorem IsCrossing.eventually_twistCurve_notMem (h : IsCrossing w a n c t₀ T₀ κ σ) (hw : 0 < w)
    (hn : 0 < n) {A : Set S3} (hA : IsClosed A) (hc : ∀ t, c t ∉ A)
    (hb : ∀ T, lanePoint w a n (T, 0) ∉ A) :
    ∃ η₁ > 0, ∀ η, IsThin w a n c t₀ T₀ κ σ η → η ≤ η₁ →
      ∀ (j : ℤ) (t : ℝ), twistCurve w a n c t₀ T₀ κ σ j η t ∉ A := by
  obtain ⟨ε, hε, hchart, -⟩ := exists_lane (a := a) hw hn
  have hloc : ∀ T, ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)), lanePoint w a n p ∉ A := fun T =>
    (Topology.IsInducing.subtypeVal.continuousAt_iff.2
      (hchart (T, 0) (by simpa using hε)).1.continuousAt).preimage_mem_nhds
        (hA.isOpen_compl.mem_nhds (hb T))
  obtain ⟨ρ, hρ, hmiss⟩ := exists_strip (show (0 : ℝ) < w by exact_mod_cast hw)
    (fun p => by rw [lanePoint_add_period hw]) hloc
  have hσ : 0 < |σ| := abs_pos.2 h.slope_ne
  refine ⟨ρ / |σ|, div_pos hρ hσ, fun η hthin hη j t => ?_⟩
  rw [twistCurve]
  split
  · rename_i hlt
    have := (le_div_iff₀ hσ).1 hη
    exact hmiss _ (lt_of_lt_of_le (hthin.width_mul hlt) (by linarith))
  · exact hc t

end FloerLinks.Greene.Sporadic
