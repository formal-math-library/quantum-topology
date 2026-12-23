/-
The loops of any analytic diagram of the torus.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Connectivity
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Loops

/-!
# Loops along the arcs

Near the puncture an arc runs on one ray on each side, on two different rays.  So each arc, or
the arc run in the other sense, is a loop which leaves backwards by its back end.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isLoopPair`: every diagram has a pair of loops.
-/

open scoped Topology Real
open Set Filter BorderedFloer BorderedFloer.AnalyticDiagramTest BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable (H : AnalyticBorderedDiagram torusCircle)

/-- The unit vector of an end. -/
private def endDir (q : Fin (4 * 1)) : ℂ :=
  Complex.exp ((H.angle q : ℂ) * Complex.I)

/-- On a short interval on one side of the puncture an arc keeps to one ray. -/
private theorem exists_side (s : Fin 2) {g : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn g (Icc 0 δ))
    (hg : ∀ t ∈ Ioc 0 δ, g t ∈ Metric.ball (0 : ℂ) 1 ∧ g t ≠ 0 ∧
      H.endChart.symm (g t) ∈ range (H.arc s)) :
    ∃ q, torusCircle.matching q = s ∧ ∀ t ∈ Ioc 0 δ, g t = (‖g t‖ : ℂ) * endDir H q := by
  have hray : ∀ t ∈ Ioc 0 δ,
      ∃ q, torusCircle.matching q = s ∧ g t = (‖g t‖ : ℂ) * endDir H q := fun t ht => by
    obtain ⟨hb, hne, hm⟩ := hg t ht
    exact ((H.arc_rays s _ hb).1 hm).resolve_left hne
  obtain ⟨q, hq, hqe⟩ := hray δ ⟨hδ, le_rfl⟩
  refine ⟨q, hq, fun t ht => ?_⟩
  have hdir : ∀ {t}, t ∈ Ioc 0 δ → ∀ {q}, g t = (‖g t‖ : ℂ) * endDir H q →
      g t / (‖g t‖ : ℂ) = endDir H q := fun {t} ht {q} he => by
    conv_lhs => arg 1; rw [he]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hg t ht).2.1))
  have hconst := isPreconnected_Ioc.constant_of_mapsTo (T := range (endDir H))
    (finite_range _).isDiscrete (f := fun t => g t / (‖g t‖ : ℂ))
    ((hc.mono Ioc_subset_Icc_self).div
      (Complex.continuous_ofReal.comp_continuousOn (hc.mono Ioc_subset_Icc_self).norm)
      fun t ht => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hg t ht).2.1))
    (fun t ht => by
      obtain ⟨q', -, he⟩ := hray t ht
      exact ⟨q', (hdir ht he).symm⟩) ht (show δ ∈ Ioc 0 δ from ⟨hδ, le_rfl⟩)
  obtain ⟨q', -, he⟩ := hray t ht
  simp only [hdir ht he, hdir ⟨hδ, le_rfl⟩ hqe] at hconst
  rwa [hconst] at he

/-- An arc near the puncture, in the chart. -/
private theorem exists_backSide (s : Fin 2) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
      H.arc s (Circle.exp (2 * π * (σ * t))) = chartPolar H r (H.angle (backEnd s)) := by
  obtain ⟨hemb, h1, -, -⟩ := H.arc_spec.1 s
  set p : ℝ → H.Surface := fun t => H.arc s (Circle.exp (2 * π * t)) with hp
  have hpc : Continuous p := hemb.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  have hp0 : p 0 = H.puncture := by simp [hp, h1]
  have hinj : ∀ {t t' : ℝ}, p t = p t' → |t - t'| < 1 → t = t' := fun {t t'} he hlt => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hemb.injective he)
    have hm' : t - t' = m := by
      have h2 : 2 * π * (t - t' - m) = 0 := by linarith
      have := (mul_eq_zero.1 h2).resolve_left (by positivity)
      linarith
    rw [hm'] at hlt
    have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rw [this, Int.cast_zero] at hm'
    linarith
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1
    ((H.endChart.open_source.preimage hpc).mem_nhds
      (show p 0 ∈ H.endChart.source by rw [hp0]; exact H.endChart_spec.1))
  set δ := min (η / 2) (1 / 4) with hδd
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hsrc : ∀ t, |t| ≤ δ → p t ∈ H.endChart.source := fun t ht => hsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (ht.trans (min_le_left _ _)).trans_lt (by linarith))
  set g : ℝ → ℝ → ℂ := fun σ t => H.endChart (p (σ * t)) with hgd
  have habs : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ t ∈ Icc 0 δ, |σ * t| ≤ δ := fun σ hσ t ht => by
    rcases hσ with rfl | rfl <;> simp only [one_mul, neg_mul, abs_neg, abs_of_nonneg ht.1, ht.2]
  have hgc : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ContinuousOn (g σ) (Icc 0 δ) := fun σ hσ =>
    H.endChart.continuousOn.comp (hpc.comp (continuous_const_mul σ)).continuousOn
      fun t ht => hsrc _ (habs σ hσ t ht)
  have hg : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ t ∈ Ioc 0 δ, g σ t ∈ Metric.ball (0 : ℂ) 1 ∧
      g σ t ≠ 0 ∧ H.endChart.symm (g σ t) ∈ range (H.arc s) := fun σ hσ t ht => by
    have hs := hsrc _ (habs σ hσ t (Ioc_subset_Icc_self ht))
    refine ⟨H.endChart_spec.2.2.1 ▸ H.endChart.map_source hs, fun h0 => ?_, ?_⟩
    · have he : p (σ * t) = p 0 := by
        rw [hp0]
        exact H.endChart.injOn hs H.endChart_spec.1 (h0.trans H.endChart_spec.2.1.symm)
      have := hinj he (by
        rw [sub_zero]
        exact (habs σ hσ t (Ioc_subset_Icc_self ht)).trans_lt
          ((min_le_right _ _).trans_lt (by norm_num)))
      rcases hσ with rfl | rfl <;> linarith [ht.1]
    · rw [H.endChart.left_inv hs]
      exact mem_range_self _
  obtain ⟨q, hq, hqe⟩ := exists_side H s hδ (hgc 1 (.inl rfl)) (hg 1 (.inl rfl))
  obtain ⟨q', hq', hqe'⟩ := exists_side H s hδ (hgc (-1) (.inr rfl)) (hg (-1) (.inr rfl))
  have hne : q ≠ q' := by
    rintro rfl
    -- one radius would be taken on both sides
    obtain ⟨a, ha⟩ : ∃ a, a = min ‖g 1 δ‖ ‖g (-1) δ‖ / 2 := ⟨_, rfl⟩
    have hpos := fun σ (hσ : σ = 1 ∨ σ = -1) => norm_pos_iff.2 (hg σ hσ δ ⟨hδ, le_rfl⟩).2.1
    have hz : ∀ σ, g σ 0 = 0 := fun σ => by simp [hgd, hp0, H.endChart_spec.2.1]
    have hIn : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ t ∈ Ioo 0 δ, ‖g σ t‖ = a := fun σ hσ => by
      refine intermediate_value_Ioo hδ.le (hgc σ hσ).norm ?_
      have := lt_min (hpos 1 (.inl rfl)) (hpos (-1) (.inr rfl))
      rw [hz, norm_zero, ha]
      rcases hσ with rfl | rfl <;>
        constructor <;> linarith [min_le_left ‖g 1 δ‖ ‖g (-1) δ‖, min_le_right ‖g 1 δ‖ ‖g (-1) δ‖]
    obtain ⟨t, ht, hta⟩ := hIn 1 (.inl rfl)
    obtain ⟨t', ht', hta'⟩ := hIn (-1) (.inr rfl)
    have he : g 1 t = g (-1) t' := by
      rw [hqe t (Ioo_subset_Ioc_self ht), hqe' t' (Ioo_subset_Ioc_self ht'), hta, hta']
    have hp' := H.endChart.injOn (hsrc _ (habs 1 (.inl rfl) t (Ioo_subset_Icc_self ht)))
      (hsrc _ (habs (-1) (.inr rfl) t' (Ioo_subset_Icc_self ht'))) he
    have := hinj hp' (by
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2, min_le_right (η / 2) (1 / 4 : ℝ)])
    linarith [ht.1, ht'.1]
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (∀ t ∈ Ioc 0 δ, g σ t = (‖g σ t‖ : ℂ) * endDir H (backEnd s)) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
        H.arc s (Circle.exp (2 * π * (σ * t))) = chartPolar H r (H.angle (backEnd s)) := by
    intro σ hσ he
    filter_upwards [Ioc_mem_nhdsGT hδ] with t ht
    obtain ⟨hb, hne, -⟩ := hg σ hσ t ht
    refine ⟨‖g σ t‖, ⟨norm_pos_iff.2 hne, mem_ball_zero_iff.1 hb⟩, ?_⟩
    rw [chartPolar, show (‖g σ t‖ : ℂ) * Complex.exp ((H.angle (backEnd s) : ℂ) * Complex.I) =
      g σ t from (he t ht).symm]
    exact (H.endChart.left_inv (hsrc _ (habs σ hσ t (Ioc_subset_Icc_self ht)))).symm
  have hb : q = backEnd s ∨ q' = backEnd s := by
    obtain ⟨a, ha, ha'⟩ := end_cases q
    obtain ⟨b, hb, hb'⟩ := end_cases q'
    obtain rfl : s = a := hq.symm.trans ha
    obtain rfl : s = b := hq'.symm.trans hb
    rcases ha' with ha' | ha'
    · exact .inl ha'
    · exact .inr (hb'.resolve_right fun hf => hne (ha'.trans hf.symm))
  rcases hb with rfl | rfl
  exacts [⟨1, .inl rfl, key 1 (.inl rfl) hqe⟩, ⟨-1, .inr rfl, key (-1) (.inr rfl) hqe'⟩]

/-- **Every diagram of the torus has a pair of loops.** -/
theorem exists_isLoopPair : ∃ γ, IsLoopPair H γ := by
  have hs : ∀ s : Fin 2, ∃ γ : Circle → H.Surface, Topology.IsEmbedding γ ∧
      range γ = range (H.arc s) ∧ γ 1 = H.puncture ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
        γ (Circle.exp (2 * π * -t)) = chartPolar H r (H.angle (backEnd s)) := fun s => by
    obtain ⟨hemb, h1, -, -⟩ := H.arc_spec.1 s
    obtain ⟨σ, hσ, hev⟩ := exists_backSide H s
    rcases hσ with rfl | rfl
    · refine ⟨H.arc s ∘ Homeomorph.inv Circle, hemb.comp (Homeomorph.inv Circle).isEmbedding,
        (Homeomorph.inv Circle).surjective.range_comp _, by simpa using h1, ?_⟩
      filter_upwards [hev] with t ht
      simpa [← Circle.exp_neg] using ht
    · refine ⟨H.arc s, hemb, rfl, h1, ?_⟩
      filter_upwards [hev] with t ht
      simpa using ht
  choose γ hγ using hs
  exact ⟨γ, hγ⟩

end FloerTheory.BorderedUniqueness

end
