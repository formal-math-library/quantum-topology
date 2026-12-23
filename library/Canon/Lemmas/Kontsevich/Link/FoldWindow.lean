/-
The window of a birth of a pair of critical points on a component of a link.
-/
import Canon.Lemmas.Kontsevich.Link.Window
import Canon.Lemmas.Kontsevich.Invariance.FoldHeight
import Canon.Lemmas.Kontsevich.Invariance.FoldGraph
import Canon.Lemmas.Kontsevich.Invariance.FoldSep
import Canon.Lemmas.Kontsevich.Invariance.FoldLevel
import Canon.Lemmas.Kontsevich.MirrorImage

/-!
# The window of a birth on a component of a link

Let a smooth family `F` of links have a simple birth or death of a pair of critical points of
the height at the time `e`, on the component `i` and at the parameter `s₀`.  The knots of the
component `i` form a family of knots with a birth, which has a window
(`Canon/Lemmas/Kontsevich/Invariance/FoldHeight.lean` and the files next to it).  A window of
the family of links asks more: the other components stay away from the inner part of the window
and their critical levels stay away from the level of the birth.  Both hold by compactness: the
components of a link are disjoint, and at the time `e` the degenerate critical point is the only
critical point of the link on its level.

## Main results

* `Kontsevich.LinkInvariance.exists_level_other`: near the time of a birth the critical levels
  of the other components stay away from the level of the birth.
* `Kontsevich.LinkInvariance.exists_level_in`: the heights of the parameters near `s₀`, at the
  times near `e`, are as near to the level of the birth as one likes.
* `Kontsevich.LinkInvariance.exists_sep_other`: a piece of a component stays away from the other
  components, uniformly for the times in a compact interval.
* `Kontsevich.LinkInvariance.exists_isFoldWindow`: at a birth or death of a smooth family of
  links there is a window.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

variable {k : ℕ}

/-- The heights of a component of a smooth family of links are smooth in the time and the
parameter together. -/
theorem IsSmoothFamily.contDiff_height {F : ℝ → Link3 k} (hF : IsSmoothFamily F) (j : Fin k) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).height j p.2 :=
  (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp (hF j)

/-- The derivatives of the heights of a component of a smooth family of links are continuous in
the time and the parameter together. -/
theorem IsSmoothFamily.continuous_deriv_height {F : ℝ → Link3 k} (hF : IsSmoothFamily F)
    (j : Fin k) : Continuous fun p : ℝ × ℝ => deriv ((F p.1).height j) p.2 :=
  (Reidemeister.Smooth.contDiff_deriv_moving (γ := fun w => (F w).height j)
    (hF.contDiff_height j)).continuous

/-- Every parameter has a translate by a multiple of the period in `[0, 2π]`. -/
theorem exists_int_add_mem_Icc_zero (t : ℝ) :
    ∃ n : ℤ, t + n * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
  rw [zsmul_eq_mul, zero_add] at hn
  exact ⟨n, hn.1, hn.2.le⟩

/-- **The critical levels of the other components near a birth.**  At the time of a birth on the
component `i` no critical point of another component lies on the level of the birth.  So there
is `η > 0` such that, for the times near that of the birth, the critical points of the other
components lie on levels at distance at least `η` from the level of the birth. -/
theorem exists_level_other {F : ℝ → Link3 k} (hF : IsSmoothFamily F) {e : ℝ} {i : Fin k}
    {s₀ : ℝ} (h : IsBirthDeathAt F e i s₀) :
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ w, |w - e| ≤ ρ → ∀ j, j ≠ i → ∀ t,
      deriv ((F w).height j) t = 0 → η ≤ |(F w).height j t - (F e).height i s₀| := by
  have key : ∀ j : Fin k, ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ (j ≠ i → ∀ w, |w - e| ≤ ρ → ∀ t,
      deriv ((F w).height j) t = 0 → η ≤ |(F w).height j t - (F e).height i s₀|) := by
    intro j
    by_cases hj : j = i
    · exact ⟨1, 1, one_pos, one_pos, fun hne => absurd hj hne⟩
    have hHc : Continuous fun p : ℝ × ℝ => (F p.1).height j p.2 :=
      (hF.contDiff_height j).continuous
    have hg : Continuous fun p : ℝ × ℝ => deriv ((F p.1).height j) p.2 :=
      hF.continuous_deriv_height j
    have hsm : Continuous ((F e).height j) := ((F e).contDiff_height j).continuous
    have hsm1 : Continuous (deriv ((F e).height j)) :=
      hg.comp (continuous_const.prodMk continuous_id : Continuous fun s : ℝ => (e, s))
    -- the critical points of the component `j` at the time `e`, in a period
    have hZc : IsCompact (Icc 0 (2 * Real.pi) ∩ {t | deriv ((F e).height j) t = 0}) :=
      isCompact_Icc.inter_right (isClosed_eq hsm1 continuous_const)
    have hZne : ∀ t ∈ Icc 0 (2 * Real.pi) ∩ {t | deriv ((F e).height j) t = 0},
        (F e).height j t ≠ (F e).height i s₀ := by
      rintro t ⟨-, ht0⟩ heq
      exact hj (h.level j t ht0 heq).1
    obtain ⟨η, hη, hZη⟩ : ∃ η : ℝ, 0 < η ∧
        ∀ t ∈ Icc 0 (2 * Real.pi) ∩ {t | deriv ((F e).height j) t = 0},
          2 * η ≤ |(F e).height j t - (F e).height i s₀| := by
      rcases (Icc 0 (2 * Real.pi) ∩
        {t | deriv ((F e).height j) t = 0}).eq_empty_or_nonempty with hZ | hZ
      · exact ⟨1, one_pos, fun t ht => absurd ht (by rw [hZ]; exact notMem_empty t)⟩
      · obtain ⟨t₀, ht₀, hmin⟩ := hZc.exists_isMinOn hZ
          (f := fun t => |(F e).height j t - (F e).height i s₀|)
          (continuous_abs.comp (hsm.sub continuous_const)).continuousOn
        refine ⟨|(F e).height j t₀ - (F e).height i s₀| / 2,
          half_pos (abs_pos.2 (sub_ne_zero.2 (hZne t₀ ht₀))), fun t ht => ?_⟩
        have := isMinOn_iff.1 hmin t ht
        linarith
    -- a neighbourhood of the time `e` without critical points of the component near the level
    have hU : IsOpen {p : ℝ × ℝ | deriv ((F p.1).height j) p.2 ≠ 0 ∨
        η < |(F p.1).height j p.2 - (F e).height i s₀|} :=
      (isOpen_ne_fun hg continuous_const).union
        (isOpen_lt continuous_const (continuous_abs.comp (hHc.sub continuous_const)))
    obtain ⟨u, v, hu, -, hue, hv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := e)) (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) hU (by
        rintro ⟨w, t⟩ ⟨hw, ht⟩
        have hw' : w = e := hw
        have ht' : t ∈ Icc 0 (2 * Real.pi) := ht
        subst hw'
        by_cases hcrit : deriv ((F w).height j) t = 0
        · refine Or.inr ?_
          have := hZη t ⟨ht', hcrit⟩
          show η < |(F w).height j t - (F w).height i s₀|
          linarith
        · exact Or.inl hcrit)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hu e (hue rfl)
    refine ⟨η, ε / 2, hη, half_pos hε, fun _ w hw t hcrit => ?_⟩
    have hwu : w ∈ u := hb (by
      rw [Metric.mem_ball, Real.dist_eq]
      linarith)
    obtain ⟨n, hn⟩ := exists_int_add_mem_Icc_zero t
    rcases huv (show (w, t + n * (2 * Real.pi)) ∈ u ×ˢ v from ⟨hwu, hv hn⟩) with h3 | h3
    · exact absurd (((integral.periodic_deriv_height (F w) j).int_mul n t).trans hcrit) h3
    · have h4 : η < |(F w).height j (t + n * (2 * Real.pi)) - (F e).height i s₀| := h3
      rw [((F w).periodic_height j).int_mul n t] at h4
      exact h4.le
  choose η ρ hη hρ H using key
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i, Finset.mem_univ i⟩
  refine ⟨Finset.univ.inf' hne η, Finset.univ.inf' hne ρ,
    (Finset.lt_inf'_iff hne).2 fun j _ => hη j, (Finset.lt_inf'_iff hne).2 fun j _ => hρ j,
    fun w hw j hj t ht => ?_⟩
  exact (Finset.inf'_le η (Finset.mem_univ j)).trans
    (H j hj w (hw.trans (Finset.inf'_le ρ (Finset.mem_univ j))) t ht)

/-- **The levels of a small window.**  The heights of a component of a smooth family of links,
at the parameters near `s₀` and the times near `e`, are within `η / 2` of the height at `s₀`
and `e`, for any `η > 0`. -/
theorem exists_level_in {F : ℝ → Link3 k} (hF : IsSmoothFamily F) (e : ℝ) (i : Fin k) (s₀ : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ r ρ : ℝ, 0 < r ∧ 0 < ρ ∧ ∀ w, |w - e| ≤ ρ → ∀ s, |s - s₀| ≤ r →
      |(F w).height i s - (F e).height i s₀| < η / 2 := by
  obtain ⟨δ, hδ, hc⟩ := Metric.continuous_iff.1 (hF.contDiff_height i).continuous (e, s₀)
    (η / 2) (half_pos hη)
  refine ⟨δ / 2, δ / 2, half_pos hδ, half_pos hδ, fun w hw s hs => ?_⟩
  have hd : dist (w, s) (e, s₀) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (by linarith) (by linarith)
  simpa [Real.dist_eq] using hc (w, s) hd

/-- **A piece of a component is far from the other components.**  In a smooth family of links
the points of the parameters within `1` of `s₀` on the component `i` stay at a distance at
least `d > 0` from the other components, uniformly for the times within `1` of `e`. -/
theorem exists_sep_other {F : ℝ → Link3 k} (hF : IsSmoothFamily F) (e : ℝ) (i : Fin k)
    (s₀ : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ w, |w - e| ≤ 1 → ∀ s, |s - s₀| ≤ 1 → ∀ j, j ≠ i → ∀ t,
      d ≤ dist (F w i s) (F w j t) := by
  have key : ∀ j : Fin k, ∃ d : ℝ, 0 < d ∧ (j ≠ i → ∀ w, |w - e| ≤ 1 → ∀ s, |s - s₀| ≤ 1 →
      ∀ t, d ≤ dist (F w i s) (F w j t)) := by
    intro j
    by_cases hj : j = i
    · exact ⟨1, one_pos, fun hne => absurd hj hne⟩
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    -- the compact set of the times, the parameters of the piece and a period of the other
    have hC : IsCompact (Icc (e - 1) (e + 1) ×ˢ
        (Icc (s₀ - 1) (s₀ + 1) ×ˢ Icc (0 : ℝ) (2 * Real.pi))) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hne : (Icc (e - 1) (e + 1) ×ˢ
        (Icc (s₀ - 1) (s₀ + 1) ×ˢ Icc (0 : ℝ) (2 * Real.pi))).Nonempty :=
      ⟨(e, s₀, 0), mk_mem_prod ⟨by linarith, by linarith⟩
        (mk_mem_prod ⟨by linarith, by linarith⟩ ⟨le_refl _, hpi.le⟩)⟩
    have hφ : Continuous fun p : ℝ × ℝ × ℝ => dist (F p.1 i p.2.1) (F p.1 j p.2.2) :=
      ((hF i).continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).dist
        ((hF j).continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    obtain ⟨p₀, hp₀, hmin⟩ := hC.exists_isMinOn hne hφ.continuousOn
    refine ⟨dist (F p₀.1 i p₀.2.1) (F p₀.1 j p₀.2.2), dist_pos.2 fun h => ?_,
      fun _ w hw s hs t => ?_⟩
    · -- the minimum is positive: the components of a link are disjoint
      exact hj ((F p₀.1).injective h).1.symm
    · obtain ⟨n, hn⟩ := exists_int_add_mem_Icc_zero t
      rw [← ((F w).periodic j).int_mul n t]
      rw [abs_le] at hw hs
      exact isMinOn_iff.1 hmin (w, s, t + n * (2 * Real.pi))
        (mk_mem_prod ⟨by linarith [hw.1], by linarith [hw.2]⟩
          (mk_mem_prod ⟨by linarith [hs.1], by linarith [hs.2]⟩ hn))
  choose d hd H using key
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i, Finset.mem_univ i⟩
  exact ⟨Finset.univ.inf' hne d, (Finset.lt_inf'_iff hne).2 fun j _ => hd j,
    fun w hw s hs j hj t => (Finset.inf'_le d (Finset.mem_univ j)).trans (H j hj w hw s hs t)⟩

/-- **The window of a birth on a link.**  At a birth or death of a smooth family of links there
is a window: the window of the birth of the knots of the component, with a smaller radius and
narrower levels so that the other components stay away from it and their critical levels stay
away from the level of the birth. -/
theorem exists_isFoldWindow {F : ℝ → Link3 k} (hF : IsSmoothFamily F) {e : ℝ} {i : Fin k}
    {s₀ : ℝ} (h : IsBirthDeathAt F e i s₀) :
    ∃ r ρ ν₀ ν₁ d c η : ℝ, IsFoldWindow F e i s₀ r ρ ν₀ ν₁ d c η := by
  have hFi := hF.component i
  have hi := h.component
  obtain ⟨rH, hrH, hH⟩ := Invariance.exists_fold_height hFi hi
  obtain ⟨ν₀, ν₁, rG, ρG, cG, hrG, hρG, hcG, hG⟩ := Invariance.exists_fold_graph hFi hi
  obtain ⟨rL, ηK, hrL, hηK, hL⟩ := Invariance.exists_fold_level hFi hi
  obtain ⟨ηO, ρO, hηO, hρO, hO⟩ := exists_level_other hF h
  obtain ⟨rI, ρI, hrI, hρI, hI⟩ := exists_level_in hF e i s₀ (lt_min hηK hηO)
  have hr0 : 0 < min (min rH rG) (min (min rL rI) (1 / 2)) :=
    lt_min (lt_min hrH hrG) (lt_min (lt_min hrL hrI) (by norm_num))
  have hr1 : min (min rH rG) (min (min rL rI) (1 / 2)) < 1 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hrI' : min (min rH rG) (min (min rL rI) (1 / 2)) ≤ rI :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨ρH, cH, hρH, hcH, hcollar, hpair, hnopair, hshrink⟩ :=
    hH _ hr0 ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨dK, hdK, hsep⟩ := Invariance.exists_fold_sep hFi e s₀ hr0 hr1
  obtain ⟨dO, hdO, hsepO⟩ := exists_sep_other hF e i s₀
  obtain ⟨ρL, hρL, hlev⟩ :=
    hL _ hr0 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hρle1 : min (min ρH ρG) (min (min ρL ρI) (min ρO 1)) ≤ ρH :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hρle2 : min (min ρH ρG) (min (min ρL ρI) (min ρO 1)) ≤ ρG :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hρle3 : min (min ρH ρG) (min (min ρL ρI) (min ρO 1)) ≤ ρL :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρle4 : min (min ρH ρG) (min (min ρL ρI) (min ρO 1)) ≤ ρI :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρle5 : min (min ρH ρG) (min (min ρL ρI) (min ρO 1)) ≤ ρO :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρle6 : min (min ρH ρG) (min (min ρL ρI) (min ρO 1)) ≤ 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨min (min rH rG) (min (min rL rI) (1 / 2)),
    min (min ρH ρG) (min (min ρL ρI) (min ρO 1)), ν₀, ν₁, min dK dO, min cH cG, min ηK ηO,
    ?_, fun w hw s hs j hj t => ?_, fun w hw j hj t ht => ?_⟩
  · exact
      { r_pos := hr0
        r_lt := hr1
        ρ_pos := lt_min (lt_min hρH hρG) (lt_min (lt_min hρL hρI) (lt_min hρO one_pos))
        d_pos := lt_min hdK hdO
        c_pos := lt_min hcH hcG
        η_pos := lt_min hηK hηO
        collar := fun w hw s hs1 hs2 =>
          (min_le_left _ _).trans (hcollar w (hw.trans hρle1) s hs1 hs2)
        pair := fun w hw hwb => hpair w (hw.trans hρle1) hwb
        nopair := fun w hw hwb => hnopair w (hw.trans hρle1) hwb
        shrink := hshrink
        graph := fun w hw s hs =>
          (min_le_right _ _).trans (hG w (hw.trans hρle2) s
            (hs.trans ((min_le_left _ _).trans (min_le_right _ _))))
        sep := fun w hw s hs t ht =>
          (min_le_left _ _).trans (hsep w (hw.trans hρle6) s hs t ht)
        level_in := fun w hw s hs => hI w (hw.trans hρle4) s (hs.trans hrI')
        level_out := fun w hw t ht hcrit =>
          (min_le_left _ _).trans ((hlev w (hw.trans hρle3)).2 t ht hcrit) }
  · refine (min_le_right _ _).trans (hsepO w (hw.trans hρle6) s (hs.trans ?_) j hj t)
    linarith
  · exact (min_le_right _ _).trans (hO w (hw.trans hρle5) j hj t ht)

end LinkInvariance

end Kontsevich

end
