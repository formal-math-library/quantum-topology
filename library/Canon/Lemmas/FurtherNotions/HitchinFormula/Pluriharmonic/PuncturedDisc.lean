/-
Integrable harmonic functions on a punctured disc.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.MeanValue
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.BranchedDisc
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.OneSidedPole
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Integrable harmonic functions on a punctured disc

Let `W` be an even map of a disc that is two-to-one onto a neighbourhood of `0`, and let `h` be a
harmonic function on a punctured disc.  If the negative part of `h ∘ W` is integrable, then `h` is a
multiple of the logarithm up to a bounded function.

## Main results

* `FurtherNotions.HitchinFormula.exists_neg_le`
* `FurtherNotions.HitchinFormula.exists_abs_sub_log_le_of_integrableOn`
-/

open Complex InnerProductSpace MeasureTheory Metric Set Topology

noncomputable section

namespace FurtherNotions.HitchinFormula

variable {h : ℂ → ℝ} {W : ℂ → ℂ} {R r : ℝ}

/-- The half of the plane that contains one of `η`, `-η` for `η ≠ 0`. -/
def halfPlane : Set ℂ := {η | 0 < η.re} ∪ {η | η.re = 0 ∧ 0 < η.im}

/-- The half of the plane is measurable. -/
theorem measurableSet_halfPlane : MeasurableSet halfPlane :=
  (measurableSet_lt measurable_const measurable_re).union
    ((measurableSet_eq_fun measurable_re measurable_const).inter
      (measurableSet_lt measurable_const measurable_im))

/-- The half of the plane contains one of `η` and `-η`. -/
theorem mem_or_neg_mem_halfPlane {η : ℂ} (hη : η ≠ 0) : η ∈ halfPlane ∨ -η ∈ halfPlane := by
  simp only [halfPlane, mem_union, mem_ofPred_eq, neg_re, neg_im]
  rcases lt_trichotomy η.re 0 with h | h | h
  · exact Or.inr (Or.inl (by linarith))
  · rcases lt_trichotomy η.im 0 with h' | h' | h'
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · exact absurd (Complex.ext h h') hη
    · exact Or.inl (Or.inr ⟨h, h'⟩)
  · exact Or.inl (Or.inl h)

/-- The half of the plane does not contain both `η` and `-η`. -/
theorem neg_notMem_halfPlane {η : ℂ} (hη : η ∈ halfPlane) : -η ∉ halfPlane := by
  simp only [halfPlane, mem_union, mem_ofPred_eq, neg_re, neg_im] at hη ⊢
  rintro (h | ⟨h, h'⟩) <;> rcases hη with h1 | ⟨h1, h2⟩ <;> linarith

/-- The negative part of `h` is integrable on the image of a map that is two-to-one, if its pullback
is integrable. -/
theorem lintegral_image_lt_top (hr : 0 < r) (hW : ContDiffOn ℝ 2 W (ball 0 r))
    (hW0 : W 0 = 0) (heven : ∀ η ∈ ball (0 : ℂ) r, W (-η) = W η)
    (hinj : ∀ η ∈ ball (0 : ℂ) r, ∀ η' ∈ ball (0 : ℂ) r, W η = W η' → η' = η ∨ η' = -η)
    (hint : IntegrableOn (fun η => min (h (W η)) 0) (ball 0 r)) :
    ∫⁻ z in W '' ball 0 (r / 2) \ {0}, ENNReal.ofReal (-h z) < ⊤ := by
  have hs : closedBall (0 : ℂ) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (half_lt_self hr)
  have hc : ContinuousOn (fun η => |(fderiv ℝ W η).det|) (closedBall 0 (r / 2)) :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hW.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hs)).abs
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).bddAbove_image hc
  set A := ball (0 : ℂ) (r / 2) ∩ halfPlane with hA
  have hAr : A ⊆ ball 0 r := inter_subset_left.trans (ball_subset_closedBall.trans hs)
  have hsub : W '' ball 0 (r / 2) \ {0} ⊆ W '' A := by
    rintro z ⟨⟨η, hη, rfl⟩, h0⟩
    have hη0 : η ≠ 0 := fun h => h0 (by rw [h, hW0, mem_singleton_iff])
    rcases mem_or_neg_mem_halfPlane hη0 with h | h
    · exact ⟨η, ⟨hη, h⟩, rfl⟩
    · exact ⟨-η, ⟨by simpa using hη, h⟩, heven η (hs (ball_subset_closedBall hη))⟩
  have hinjA : InjOn W A := fun η hη η' hη' h => by
    rcases hinj η (hAr hη) η' (hAr hη') h with h1 | h1
    · exact h1.symm
    · exact absurd (h1 ▸ hη'.2) (neg_notMem_halfPlane hη.2)
  have hAm : MeasurableSet A := measurableSet_ball.inter measurableSet_halfPlane
  calc ∫⁻ z in W '' ball 0 (r / 2) \ {0}, ENNReal.ofReal (-h z)
      ≤ ∫⁻ z in W '' A, ENNReal.ofReal (-h z) := lintegral_mono_set hsub
    _ = ∫⁻ η in A, ENNReal.ofReal |(fderiv ℝ W η).det| * ENNReal.ofReal (-h (W η)) :=
        lintegral_image_eq_lintegral_abs_det_fderiv_mul _ hAm (fun η hη =>
          ((hW.differentiableOn two_ne_zero).differentiableAt
            (isOpen_ball.mem_nhds (hAr hη))).hasFDerivAt.hasFDerivWithinAt) hinjA _
    _ ≤ ∫⁻ η in A, ENNReal.ofReal D * ‖min (h (W η)) 0‖ₑ := by
        refine setLIntegral_mono' hAm fun η hη => ?_
        gcongr
        · exact hD ⟨η, ball_subset_closedBall hη.1, rfl⟩
        · rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.norm_eq_abs]
          exact (neg_le_neg (min_le_left _ _)).trans (neg_le_abs _)
    _ = ENNReal.ofReal D * ∫⁻ η in A, ‖min (h (W η)) 0‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hint.mono_set hAr).2

/-- A harmonic function whose negative part is integrable satisfies `-h ≤ K / |z|²`. -/
theorem exists_neg_le (hh : HarmonicOnNhd h (ball 0 R \ {0}))
    (hint : ∫⁻ z in ball 0 R \ {0}, ENNReal.ofReal (-h z) < ⊤) :
    ∃ K > 0, ∀ z ∈ ball 0 (R / 2) \ {0}, -h z ≤ K / ‖z‖ ^ 2 := by
  set I := (∫⁻ z in ball 0 R \ {0}, ENNReal.ofReal (-h z)).toReal
  have hI : 0 ≤ I := ENNReal.toReal_nonneg
  refine ⟨4 * (I + 1) / Real.pi, by positivity, fun z hz => ?_⟩
  have hz1 : ‖z‖ < R / 2 := mem_ball_zero_iff.1 hz.1
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz.2
  have hsub : ball z ‖z‖ ⊆ ball 0 R \ {0} := fun w hw => by
    rw [mem_ball_iff_norm] at hw
    have h1 := norm_sub_norm_le w z
    refine ⟨by rw [mem_ball_zero_iff]; linarith, fun h => ?_⟩
    rw [mem_singleton_iff.1 h, zero_sub, norm_neg] at hw
    exact lt_irrefl _ hw
  obtain ⟨F, hF, hFh⟩ := (hh.mono hsub).exists_analyticOnNhd_ball_re_eq
  have hcl : closedBall z (‖z‖ / 2) ⊆ ball z ‖z‖ := closedBall_subset_ball (half_lt_self hn)
  have hb : ball z (‖z‖ / 2) ⊆ ball z ‖z‖ := ball_subset_closedBall.trans hcl
  have hFi : IntegrableOn F (ball z (‖z‖ / 2)) :=
    ((hF.continuousOn.mono hcl).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have h1 := FurtherTheory.Faithful.setIntegral_ball_eq volume isOpen_ball hcl
    hF.differentiableOn
  have h2 : ∫ w in ball z (‖z‖ / 2), h w = volume.real (ball z (‖z‖ / 2)) * h z := by
    have h3 := reCLM.integral_comp_comm hFi
    rw [h1, reCLM_apply, re_ofReal_mul] at h3
    rw [← hFh (mem_ball_self hn), ← h3]
    exact setIntegral_congr_fun measurableSet_ball fun w hw => (hFh (hb hw)).symm
  have hhi : IntegrableOn h (ball z (‖z‖ / 2)) :=
    IntegrableOn.congr_fun (reCLM.integrable_comp hFi) (fun w hw => hFh (hb hw)) measurableSet_ball
  have h4 : -I ≤ ∫ w in ball z (‖z‖ / 2), h w := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hhi]
    have h5 := ENNReal.toReal_mono hint.ne
      (lintegral_mono_set (μ := volume) (f := fun w => ENNReal.ofReal (-h w)) (hb.trans hsub))
    have h6 : 0 ≤ (∫⁻ w in ball z (‖z‖ / 2), ENNReal.ofReal (h w)).toReal := ENNReal.toReal_nonneg
    linarith
  have h7 : volume.real (ball z (‖z‖ / 2)) = Real.pi * ‖z‖ ^ 2 / 4 := by
    rw [measureReal_def, Complex.volume_ball]
    simp [ENNReal.toReal_ofReal (half_pos hn).le]
    ring
  rw [h2, h7] at h4
  rw [le_div_iff₀ (by positivity), le_div_iff₀ Real.pi_pos]
  linarith

/-- A harmonic function `h` on a punctured disc is a multiple of the logarithm up to a bounded
function, if the negative part of `h ∘ W` is integrable for an even map `W` that is two-to-one onto
a neighbourhood of the puncture. -/
theorem exists_abs_sub_log_le_of_integrableOn (hR : 0 < R) (hr : 0 < r)
    (hh : HarmonicOnNhd h (ball 0 R \ {0})) (hW : ContDiffOn ℝ 2 W (ball 0 r))
    (hWR : MapsTo W (ball 0 r) (ball 0 R)) (hW0 : W 0 = 0)
    (heven : ∀ η ∈ ball (0 : ℂ) r, W (-η) = W η)
    (hinj : ∀ η ∈ ball (0 : ℂ) r, ∀ η' ∈ ball (0 : ℂ) r, W η = W η' → η' = η ∨ η' = -η)
    (hopen : ∀ s ∈ Ioo 0 r, IsOpen (W '' ball 0 s))
    (hint : IntegrableOn (fun η => min (h (W η)) 0) (ball 0 r)) :
    ∃ a C : ℝ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), |h z - a * Real.log ‖z‖| ≤ C := by
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 (hopen (r / 2) ⟨half_pos hr, half_lt_self hr⟩) 0
    ⟨0, mem_ball_self (half_pos hr), hW0⟩
  set ρ' := min ρ R with hρ'
  have hρ0 : 0 < ρ' := lt_min hρ hR
  obtain ⟨K, hK, hb⟩ := exists_neg_le (hh.mono (sdiff_subset_sdiff_left
    (ball_subset_ball (min_le_right ρ R)))) ((lintegral_mono_set (sdiff_subset_sdiff_left
      ((ball_subset_ball (min_le_left ρ R)).trans hρW))).trans_lt
        (lintegral_image_lt_top hr hW hW0 heven hinj hint))
  have hsub : ball (0 : ℂ) (ρ' / 2) \ {0} ⊆ ball 0 R \ {0} := sdiff_subset_sdiff_left
    (ball_subset_ball ((half_lt_self hρ0).le.trans (min_le_right ρ R)))
  refine (exists_log_or_exists_sector (half_pos hρ0) hK (hh.mono hsub) hb).resolve_right ?_
  rintro ⟨e, he, σ, hσ, κ, hκ, hsec⟩
  have hWc : ContinuousAt W 0 := hW.continuousOn.continuousAt (ball_mem_nhds 0 hr)
  rw [← hW0] at hsec
  obtain ⟨s, hs, hsW⟩ := Metric.eventually_nhds_iff_ball.1 (hWc.eventually hsec)
  set t := min s r
  have ht : ball (0 : ℂ) t ⊆ ball 0 r := ball_subset_ball (min_le_right s r)
  have hWt : ContinuousOn W (ball 0 t) := hW.continuousOn.mono ht
  set S := ball 0 t ∩ {η | |(W η / e).im| < σ * (W η / e).re}
  have hm : MeasurableSet S :=
    (hWt.isOpen_inter_preimage isOpen_ball (isOpen_lt (f := fun z : ℂ => |(z / e).im|)
      (g := fun z => σ * (z / e).re) (by fun_prop) (by fun_prop))).measurableSet
  refine not_integrableOn_inv_norm (lt_min hs hr) hσ (hW.mono ht) (hWR.mono_left ht) hW0
    (fun η hη => heven η (ht hη)) (fun η hη h0 => ?_)
    (fun q hq => hopen q ⟨hq.1, hq.2.trans_le (min_le_right s r)⟩) he ?_
  · have h1 := hinj 0 (mem_ball_self hr) η (ht hη) (hW0.trans h0.symm)
    simpa using h1
  · have hWm : AEMeasurable (fun η => ‖W η‖) (volume.restrict S) :=
      (hWt.norm.aemeasurable measurableSet_ball).mono_set inter_subset_left
    refine Integrable.mono' ((hint.mono_set (inter_subset_left.trans ht)).norm.const_mul κ⁻¹)
      hWm.inv.aestronglyMeasurable ((ae_restrict_iff' hm).2 (ae_of_all _ fun η hη => ?_))
    have h1 := hsW η (ball_subset_ball (min_le_left s r) hη.1) hη.2
    have h2 : 0 ≤ κ / ‖W η‖ := by positivity
    rw [norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ hκ, min_eq_left (by linarith),
      Real.norm_eq_abs, ← div_eq_inv_mul]
    exact (le_neg.1 h1).trans (neg_le_abs _)

end FurtherNotions.HitchinFormula
