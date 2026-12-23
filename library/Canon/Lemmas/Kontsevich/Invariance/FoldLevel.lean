/-
The levels of the critical points of the height near a birth or death.
-/
import Canon.Lemmas.Kontsevich.Invariance.Defs

/-!
# The levels near a birth or death

At a simple birth or death of a pair of critical points of the height, the degenerate critical
point is isolated among the critical points of its knot, and it is the only critical point on
its level.  By compactness the same holds nearby: on a small window of parameters the heights of
the nearby knots stay close to the level of the birth, and the critical points outside the
window lie on levels at a definite distance from it.

## Main results

* `Kontsevich.Invariance.exists_forall_ne_zero_of_deriv_deriv_ne_zero`: a zero of a smooth
  function at which the first derivative vanishes and the second does not is isolated.
* `Kontsevich.Invariance.exists_fold_level`: the levels near a birth or death.
-/

open Set

open scoped ContDiff Topology

namespace Kontsevich

namespace Invariance

/-- A zero of a smooth function of one real variable at which the first derivative vanishes and
the second derivative does not is isolated: on a punctured interval around it the function has
no zero. -/
theorem exists_forall_ne_zero_of_deriv_deriv_ne_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {s₀ : ℝ}
    (h0 : φ s₀ = 0) (h1 : deriv φ s₀ = 0) (h2 : deriv (deriv φ) s₀ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ s, 0 < |s - s₀| → |s - s₀| ≤ r → φ s ≠ 0 := by
  have hd0 : Differentiable ℝ φ := (contDiff_infty_iff_deriv.1 hφ).1
  have hφ1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2
  have hd1 : Differentiable ℝ (deriv φ) := (contDiff_infty_iff_deriv.1 hφ1).1
  have hφ2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.1 hφ1).2
  -- the second derivative keeps its sign near `s₀`
  have hpos : ∀ᶠ s in 𝓝 s₀, 0 < deriv (deriv φ) s₀ * deriv (deriv φ) s :=
    (continuous_const.mul hφ2.continuous).continuousAt.eventually
      (lt_mem_nhds (mul_self_pos.2 h2))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hpos
  have hnear : ∀ s, |s - s₀| ≤ ε / 2 → 0 < deriv (deriv φ) s₀ * deriv (deriv φ) s := fun s hs =>
    hball (by rw [Real.dist_eq]; linarith)
  -- so the first derivative, times the second derivative at `s₀`, increases strictly
  have hmono : StrictMonoOn (fun s => deriv (deriv φ) s₀ * deriv φ s)
      (Icc (s₀ - ε / 2) (s₀ + ε / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_const.mul hφ1.continuous).continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [deriv_const_mul _ (hd1 x)]
    exact hnear x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hmid : s₀ ∈ Icc (s₀ - ε / 2) (s₀ + ε / 2) := ⟨by linarith, by linarith⟩
  refine ⟨ε / 2, half_pos hε, fun s hs hsr => ?_⟩
  have hsI : s ∈ Icc (s₀ - ε / 2) (s₀ + ε / 2) :=
    ⟨by linarith [(abs_le.1 hsr).1], by linarith [(abs_le.1 hsr).2]⟩
  suffices hmain : 0 < deriv (deriv φ) s₀ * φ s from fun hs0 => by
    rw [hs0, mul_zero] at hmain
    exact lt_irrefl _ hmain
  rcases lt_or_gt_of_ne (sub_ne_zero.1 (abs_pos.1 hs)) with hlt | hgt
  · -- on the left of `s₀` the function, times the second derivative at `s₀`, decreases
    have hanti : StrictAntiOn (fun s => deriv (deriv φ) s₀ * φ s) (Icc (s₀ - ε / 2) s₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (continuous_const.mul hd0.continuous).continuousOn fun x hx => ?_
      rw [interior_Icc] at hx
      rw [deriv_const_mul _ (hd0 x)]
      have := hmono ⟨hx.1.le, by linarith [hx.2]⟩ hmid hx.2
      simpa [h1] using this
    have := hanti ⟨hsI.1, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
    simpa [h0] using this
  · -- on the right of `s₀` it increases
    have hinc : StrictMonoOn (fun s => deriv (deriv φ) s₀ * φ s) (Icc s₀ (s₀ + ε / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuous_const.mul hd0.continuous).continuousOn fun x hx => ?_
      rw [interior_Icc] at hx
      rw [deriv_const_mul _ (hd0 x)]
      have := hmono hmid ⟨by linarith [hx.1], hx.2.le⟩ hx.1
      simpa [h1] using this
    have := hinc ⟨le_rfl, by linarith⟩ ⟨hgt.le, hsI.2⟩ hgt
    simpa [h0] using this

/-- **The levels near a birth or death.**  There is `η > 0` such that for every small radius
`r` and the times `w` near `e`: the heights of `F w` on the window `|s - s₀| ≤ r` are within
`η / 2` of the level of the birth, and the critical points outside the window, up to the
period, are on levels at distance at least `η` from it. -/
theorem exists_fold_level {F : ℝ → Knot3} (hF : IsSmoothFamily F) {e s₀ : ℝ}
    (h : IsBirthDeathAt F e s₀) :
    ∃ r₀ η : ℝ, 0 < r₀ ∧ 0 < η ∧ ∀ r, 0 < r → r ≤ r₀ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ w, |w - e| ≤ ρ₀ →
      (∀ s, |s - s₀| ≤ r → |(F w).height 0 s - (F e).height 0 s₀| < η / 2) ∧
      ∀ t, (∀ k : ℤ, r < |t + k * (2 * Real.pi) - s₀|) → deriv ((F w).height 0) t = 0 →
        η ≤ |(F w).height 0 t - (F e).height 0 s₀| := by
  -- the height and its derivative along the knot are continuous in the time and the parameter
  have hH : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).height 0 p.2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hF
  have hHc : Continuous fun p : ℝ × ℝ => (F p.1).height 0 p.2 := hH.continuous
  have hg : Continuous fun p : ℝ × ℝ => deriv ((F p.1).height 0) p.2 := by
    have hc : Continuous fun p : ℝ × ℝ =>
        fderiv ℝ (fun q : ℝ × ℝ => (F q.1).height 0 q.2) p ((0 : ℝ), (1 : ℝ)) :=
      (hH.continuous_fderiv (by simp)).clm_apply continuous_const
    have he : (fun p : ℝ × ℝ => deriv ((F p.1).height 0) p.2) = fun p : ℝ × ℝ =>
        fderiv ℝ (fun q : ℝ × ℝ => (F q.1).height 0 q.2) p ((0 : ℝ), (1 : ℝ)) := by
      funext p
      have hd : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact (((hH.differentiable (by simp)).differentiableAt (x := (p.1, p.2))).hasFDerivAt
        |>.comp_hasDerivAt p.2 hd).deriv
    rw [he]
    exact hc
  -- both have the period of the circle
  have hper : ∀ w, Function.Periodic ((F w).height 0) (2 * Real.pi) := fun w t =>
    congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) ((F w).periodic 0 t)
  have hperd : ∀ w, Function.Periodic (deriv ((F w).height 0)) (2 * Real.pi) := fun w x => by
    have h1 : (fun y => (F w).height 0 (y + 2 * Real.pi)) = (F w).height 0 := funext (hper w)
    rw [← deriv_comp_add_const, h1]
  -- the degenerate critical point is isolated among the critical points of the knot `F e`
  have hsm : ContDiff ℝ ∞ ((F e).height 0) :=
    hH.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun s : ℝ => (e, s))
  have hsm1 : ContDiff ℝ ∞ (deriv ((F e).height 0)) := (contDiff_infty_iff_deriv.1 hsm).2
  have hflat : deriv (deriv ((F e).height 0)) s₀ = 0 := by
    have := h.flat
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
  have hcubic : deriv (deriv (deriv ((F e).height 0))) s₀ ≠ 0 := by
    have := h.cubic
    rwa [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at this
  obtain ⟨r₁, hr₁, hiso⟩ := exists_forall_ne_zero_of_deriv_deriv_ne_zero hsm1 h.crit hflat hcubic
  -- the other critical points of `F e`, up to the period, are at a distance from its level
  have hZc : IsCompact (Icc (s₀ + r₁) (s₀ + 2 * Real.pi - r₁) ∩
      {t | deriv ((F e).height 0) t = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hsm1.continuous continuous_const)
  have hZne : ∀ t ∈ Icc (s₀ + r₁) (s₀ + 2 * Real.pi - r₁) ∩ {t | deriv ((F e).height 0) t = 0},
      (F e).height 0 t ≠ (F e).height 0 s₀ := by
    rintro t ⟨⟨ht1, ht2⟩, ht0⟩ heq
    obtain ⟨k, hk⟩ := h.level t ht0 heq
    rcases le_or_gt k 0 with hk0 | hk0
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      nlinarith [Real.pi_pos]
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      nlinarith [Real.pi_pos]
  obtain ⟨η, hη, hZη⟩ : ∃ η : ℝ, 0 < η ∧
      ∀ t ∈ Icc (s₀ + r₁) (s₀ + 2 * Real.pi - r₁) ∩ {t | deriv ((F e).height 0) t = 0},
        2 * η ≤ |(F e).height 0 t - (F e).height 0 s₀| := by
    rcases (Icc (s₀ + r₁) (s₀ + 2 * Real.pi - r₁) ∩
      {t | deriv ((F e).height 0) t = 0}).eq_empty_or_nonempty with hZ | hZ
    · exact ⟨1, one_pos, fun t ht => absurd ht (by rw [hZ]; exact notMem_empty t)⟩
    · obtain ⟨t₀, ht₀, hmin⟩ := hZc.exists_isMinOn hZ
        (f := fun t => |(F e).height 0 t - (F e).height 0 s₀|)
        (continuous_abs.comp (hsm.continuous.sub continuous_const)).continuousOn
      refine ⟨|(F e).height 0 t₀ - (F e).height 0 s₀| / 2,
        half_pos (abs_pos.2 (sub_ne_zero.2 (hZne t₀ ht₀))), fun t ht => ?_⟩
      have := isMinOn_iff.1 hmin t ht
      linarith
  -- near `s₀` the height of `F e` is close to the level
  obtain ⟨δ, hδ, hδc⟩ : ∃ δ > 0, ∀ s, |s - s₀| < δ →
      |(F e).height 0 s - (F e).height 0 s₀| < η / 4 := by
    obtain ⟨δ, hδ, hc⟩ := Metric.continuous_iff.1 hsm.continuous s₀ (η / 4) (by positivity)
    exact ⟨δ, hδ, fun s hs => by simpa [Real.dist_eq] using hc s (by rwa [Real.dist_eq])⟩
  refine ⟨min r₁ (δ / 2), η, lt_min hr₁ (half_pos hδ), hη, fun r hr hrr₀ => ?_⟩
  have hrr₁ : r ≤ r₁ := hrr₀.trans (min_le_left _ _)
  have hrδ : r < δ := by linarith [hrr₀.trans (min_le_right _ _)]
  -- the window: a neighbourhood of the time `e` on which the heights stay near the level
  have hUA : IsOpen {p : ℝ × ℝ | |(F p.1).height 0 p.2 - (F e).height 0 s₀| < η / 2} :=
    isOpen_lt (continuous_abs.comp (hHc.sub continuous_const)) continuous_const
  obtain ⟨u, v, hu, -, hue, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := e))
    (isCompact_Icc (a := s₀ - r) (b := s₀ + r)) hUA (by
      rintro ⟨w, s⟩ ⟨hw, hs⟩
      have hw' : w = e := hw
      have hs' : s ∈ Icc (s₀ - r) (s₀ + r) := hs
      subst hw'
      have := hδc s (lt_of_le_of_lt (abs_le.2 ⟨by linarith [hs'.1], by linarith [hs'.2]⟩) hrδ)
      show |(F w).height 0 s - (F w).height 0 s₀| < η / 2
      linarith)
  -- outside the window: a neighbourhood of the time `e` without critical points near the level
  have hUB : IsOpen {p : ℝ × ℝ | deriv ((F p.1).height 0) p.2 ≠ 0 ∨
      η < |(F p.1).height 0 p.2 - (F e).height 0 s₀|} :=
    (isOpen_ne_fun hg continuous_const).union
      (isOpen_lt continuous_const (continuous_abs.comp (hHc.sub continuous_const)))
  obtain ⟨u', v', hu', -, hue', hv', huv'⟩ := generalized_tube_lemma
    (isCompact_singleton (x := e)) (isCompact_Icc (a := s₀ + r) (b := s₀ + 2 * Real.pi - r)) hUB
    (by
      rintro ⟨w, t⟩ ⟨hw, ht⟩
      have hw' : w = e := hw
      have ht' : t ∈ Icc (s₀ + r) (s₀ + 2 * Real.pi - r) := ht
      subst hw'
      by_cases hcrit : deriv ((F w).height 0) t = 0
      · refine Or.inr ?_
        have h1 : s₀ + r₁ ≤ t := by
          by_contra hlt
          rw [not_le] at hlt
          exact hiso t (abs_pos.2 (by linarith [ht'.1]))
            (abs_le.2 ⟨by linarith [ht'.1], by linarith⟩) hcrit
        have h2 : t ≤ s₀ + 2 * Real.pi - r₁ := by
          by_contra hlt
          rw [not_le] at hlt
          refine hiso (t - 2 * Real.pi) (abs_pos.2 (by linarith [ht'.2]))
            (abs_le.2 ⟨by linarith, by linarith [ht'.2]⟩) ?_
          rw [(hperd w).sub_eq t]
          exact hcrit
        have := hZη t ⟨⟨h1, h2⟩, hcrit⟩
        show η < |(F w).height 0 t - (F w).height 0 s₀|
        linarith
      · exact Or.inl hcrit)
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 hu e (hue rfl)
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.1 hu' e (hue' rfl)
  refine ⟨min ε₁ ε₂ / 2, half_pos (lt_min hε₁ hε₂), fun w hw => ⟨fun s hs => ?_, ?_⟩⟩
  · have hwu : w ∈ u := hb₁ (by
      rw [Metric.mem_ball, Real.dist_eq]
      linarith [min_le_left ε₁ ε₂, lt_min hε₁ hε₂])
    exact huv (show (w, s) ∈ u ×ˢ v from
      ⟨hwu, hv ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩⟩)
  · intro t ht hcrit
    have hwu : w ∈ u' := hb₂ (by
      rw [Metric.mem_ball, Real.dist_eq]
      linarith [min_le_right ε₁ ε₂, lt_min hε₁ hε₂])
    -- move `t` by periods into the interval from `s₀` to `s₀ + 2 π`
    have hpi : 0 < 2 * Real.pi := by positivity
    have hfl := Int.floor_le ((t - s₀) / (2 * Real.pi))
    have hfl' := Int.lt_floor_add_one ((t - s₀) / (2 * Real.pi))
    rw [le_div_iff₀ hpi] at hfl
    rw [div_lt_iff₀ hpi] at hfl'
    have hk1 := ht (-⌊(t - s₀) / (2 * Real.pi)⌋)
    have hk2 := ht (-⌊(t - s₀) / (2 * Real.pi)⌋ - 1)
    push_cast at hk1 hk2
    rw [abs_of_nonneg (by linarith)] at hk1
    rw [abs_of_nonpos (by linarith)] at hk2
    have hmem : t + ((-⌊(t - s₀) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) ∈
        Icc (s₀ + r) (s₀ + 2 * Real.pi - r) := by
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hcase := huv' (show (w, t + ((-⌊(t - s₀) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi)) ∈
      u' ×ˢ v' from ⟨hwu, hv' hmem⟩)
    rcases hcase with h3 | h3
    · exact absurd (((hperd w).int_mul _ t).trans hcrit) h3
    · have h4 : η < |(F w).height 0 (t + ((-⌊(t - s₀) / (2 * Real.pi)⌋ : ℤ) : ℝ) *
          (2 * Real.pi)) - (F e).height 0 s₀| := h3
      rw [(hper w).int_mul _ t] at h4
      exact h4.le

end Invariance

end Kontsevich
