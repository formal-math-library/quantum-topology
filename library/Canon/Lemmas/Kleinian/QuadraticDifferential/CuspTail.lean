/-
Integrable quadratic differentials decay exponentially in a cusp.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.LocalDefect
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The tail in a cusp

A holomorphic function on the half-plane above height `a` which has period one and is integrable
on a vertical strip of width one is bounded higher up by its mass on the strip, hence tends to
zero, hence decays exponentially.  So, uniformly in the function, only a small part of its mass
lies high in the strip.

## Main results

* `Kleinian.QuadraticDifferential.norm_le_exp_of_periodic`: the exponential decay.
* `Kleinian.QuadraticDifferential.exists_height_mass_le`: the uniform tail.
-/

open MeasureTheory Metric Set Filter Topology Function
open scoped Real
open Kleinian.PoincareSeries

noncomputable section

namespace Kleinian.QuadraticDifferential

/-- The vertical strip of width one above height `a`. -/
def cuspStrip (a : ℝ) : Set ℂ :=
  Complex.re ⁻¹' Ico 0 1 ∩ Complex.im ⁻¹' Ioi a

theorem measurableSet_cuspStrip (a : ℝ) : MeasurableSet (cuspStrip a) :=
  (Complex.continuous_re.measurable measurableSet_Ico).inter
    (Complex.continuous_im.measurable measurableSet_Ioi)

variable {φ : ℂ → ℂ} {a : ℝ}

/-- A disc of radius one half meets two translates of the strip at most. -/
theorem mass_ball_le (hper : Periodic φ 1) (hd : DifferentiableOn ℂ φ (Complex.im ⁻¹' Ioi a))
    (hint : IntegrableOn (fun z => ‖φ z‖) (cuspStrip a))
    {z : ℂ} {b : ℝ} (hab : a ≤ b) (hz : b + 1 / 2 ≤ z.im) :
    IntegrableOn (fun w => ‖φ w‖) (ball z (1 / 2)) ∧
      mass φ (ball z (1 / 2)) ≤ 2 * mass φ (cuspStrip b) := by
  have hshift : ∀ j : ℤ, MeasurePreserving (fun w : ℂ => w - j) ∧
      MeasurableEmbedding fun w : ℂ => w - j := fun j => by
    simp only [sub_eq_add_neg]
    exact ⟨measurePreserving_add_right volume _, (MeasurableEquiv.addRight _).measurableEmbedding⟩
  have hsub : cuspStrip b ⊆ cuspStrip a := inter_subset_inter_right _
    (preimage_mono (Ioi_subset_Ioi hab))
  set G := (cuspStrip b).indicator fun w => ‖φ w‖
  have hG : Integrable G := (hint.mono_set hsub).integrable_indicator (measurableSet_cuspStrip b)
  have hG0 : ∀ w, 0 ≤ G w := fun w => indicator_nonneg (fun _ _ => norm_nonneg _) w
  have hGj : ∀ j : ℤ, Integrable (fun w : ℂ => G (w - j)) ∧
      ∫ w : ℂ, G (w - j) = mass φ (cuspStrip b) := fun j =>
    ⟨((hshift j).1.integrable_comp hG.aestronglyMeasurable).2 hG,
      ((hshift j).1.integral_comp (hshift j).2 G).trans
        (integral_indicator (measurableSet_cuspStrip b))⟩
  set m := ⌊z.re - 1 / 2⌋
  have hle : ∀ w ∈ ball z (1 / 2), ‖φ w‖ ≤ G (w - m) + G (w - ((m + 1 : ℤ) : ℂ)) := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have hre := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hw)
    have him := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hw)
    simp only [Complex.sub_re, Complex.sub_im] at hre him
    have hm1 := Int.floor_le (z.re - 1 / 2)
    have hm2 := Int.lt_floor_add_one (z.re - 1 / 2)
    have key : ∀ j : ℤ, (j : ℝ) ≤ w.re → w.re < j + 1 → ‖φ w‖ = G (w - j) := fun j h1 h2 => by
      have hmem : w - (j : ℂ) ∈ cuspStrip b := by
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> linarith
      simp only [G, indicator_of_mem hmem]
      rw [show φ (w - j) = φ w by simpa using hper.sub_int_mul_eq j (x := w)]
    rcases lt_or_ge w.re (m + 1) with h | h
    · rw [key m (by linarith) h]
      exact le_add_of_nonneg_right (hG0 _)
    · rw [key (m + 1) (by push_cast; linarith) (by push_cast; linarith)]
      exact le_add_of_nonneg_left (hG0 _)
  have hsum := (hGj m).1.add (hGj (m + 1)).1
  have hball : IntegrableOn (fun w => ‖φ w‖) (ball z (1 / 2)) := by
    refine hsum.integrableOn.mono' ?_ (ae_restrict_of_forall_mem measurableSet_ball fun w hw => by
      simpa using hle w hw)
    refine ((hd.continuousOn.mono fun w hw => ?_).norm.aestronglyMeasurable measurableSet_ball)
    rw [mem_ball, dist_eq_norm] at hw
    have him := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hw)
    simp only [Complex.sub_im] at him
    simp only [mem_preimage, mem_Ioi]
    linarith
  refine ⟨hball, ?_⟩
  calc mass φ (ball z (1 / 2)) ≤ ∫ w in ball z (1 / 2), (G (w - m) + G (w - ((m + 1 : ℤ) : ℂ))) :=
        setIntegral_mono_on hball hsum.integrableOn measurableSet_ball hle
    _ ≤ ∫ w, (G (w - m) + G (w - ((m + 1 : ℤ) : ℂ))) :=
        setIntegral_le_integral hsum (ae_of_all _ fun w => add_nonneg (hG0 _) (hG0 _))
    _ = 2 * mass φ (cuspStrip b) := by
        rw [integral_add (hGj m).1 (hGj (m + 1)).1, (hGj m).2, (hGj (m + 1)).2, two_mul]

/-- Higher up the values are bounded by the mass on the strip. -/
theorem norm_le_mass_cuspStrip (hper : Periodic φ 1)
    (hd : DifferentiableOn ℂ φ (Complex.im ⁻¹' Ioi a))
    (hint : IntegrableOn (fun z => ‖φ z‖) (cuspStrip a)) {b : ℝ} (hab : a ≤ b) {z : ℂ}
    (hz : b + 3 / 4 ≤ z.im) : ‖φ z‖ ≤ 8 / π * mass φ (cuspStrip b) := by
  have hsub : closedBall z (1 / 2) ⊆ Complex.im ⁻¹' Ioi a := fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    have := abs_le.1 ((Complex.abs_im_le_norm _).trans hw)
    simp only [Complex.sub_im] at this
    simp only [mem_preimage, mem_Ioi]
    linarith
  have h := (mul_norm_le_setIntegral_norm (hd.mono hsub) one_half_pos).trans
    (mass_ball_le hper hd hint hab (by linarith) (z := z)).2
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
  nlinarith

/-- The mass high in the strip tends to zero. -/
theorem tendsto_mass_cuspStrip (hint : IntegrableOn (fun z => ‖φ z‖) (cuspStrip a)) :
    Tendsto (fun n : ℕ => mass φ (cuspStrip (a + n))) atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone (f := fun z => ‖φ z‖)
    (s := fun n : ℕ => cuspStrip (a + n)) (μ := volume)
    (fun n => measurableSet_cuspStrip _)
    (fun i j hij => inter_subset_inter_right _ (preimage_mono (Ioi_subset_Ioi (by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith))))
    ⟨0, by simpa using hint⟩
  have he : ⋂ n : ℕ, cuspStrip (a + n) = ∅ := eq_empty_of_forall_notMem fun z hz => by
    obtain ⟨n, hn⟩ := exists_nat_gt (z.im - a)
    have := (mem_iInter.1 hz n).2
    simp only [mem_preimage, mem_Ioi] at this
    linarith
  rw [he, setIntegral_empty] at h
  exact h

/-- **Exponential decay in a cusp**, uniform in the function. -/
theorem norm_le_exp_of_periodic (hper : Periodic φ 1)
    (hd : DifferentiableOn ℂ φ (Complex.im ⁻¹' Ioi a))
    (hint : IntegrableOn (fun z => ‖φ z‖) (cuspStrip a)) {z : ℂ} (hz : a + 1 < z.im) :
    ‖φ z‖ ≤ 8 / π * mass φ (cuspStrip a) * Real.exp (-2 * π * (z.im - a - 1)) := by
  set M := 8 / π * mass φ (cuspStrip a)
  set s : ℂ := ((a + 1 : ℝ) : ℂ) * Complex.I
  set g : ℂ → ℂ := fun w => φ (w + s)
  have hs : ∀ w : ℂ, (w + s).im = w.im + (a + 1) := fun w => by simp [s]
  have hgper : Periodic g (1 : ℝ) := fun w => by
    simp only [g, Complex.ofReal_one]
    rw [add_right_comm]
    exact hper _
  have hgd : ∀ w : ℂ, -1 < w.im → DifferentiableAt ℂ g w := fun w hw => by
    refine (hd.differentiableAt ?_).comp w (differentiableAt_id.add_const s)
    refine (isOpen_Ioi.preimage Complex.continuous_im).mem_nhds ?_
    show a < (w + s).im
    rw [hs]; linarith
  have hgM : ∀ w : ℂ, 0 ≤ w.im → ‖g w‖ ≤ M := fun w hw =>
    norm_le_mass_cuspStrip hper hd hint le_rfl (by rw [hs]; linarith)
  have hzero : ZeroAtFilter (comap Complex.im atTop) g := by
    refine (tendsto_zero_iff_norm_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε => ?_))
    obtain ⟨n, hn⟩ := ((tendsto_mass_cuspStrip hint).const_mul (8 / π)).eventually
      (Iio_mem_nhds (show 8 / π * 0 < ε by simpa using hε)) |>.exists
    filter_upwards [preimage_mem_comap (Ici_mem_atTop (n : ℝ))] with w hw
    rw [dist_zero_right, norm_norm]
    exact (norm_le_mass_cuspStrip hper hd hint (le_add_of_nonneg_right n.cast_nonneg)
      (by rw [hs]; linarith [show (n : ℝ) ≤ w.im from hw])).trans_lt hn
  have hhol : ∀ᶠ w in comap Complex.im atTop, DifferentiableAt ℂ g w := by
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (-1 : ℝ))] with w hw using hgd w hw
  set F := Periodic.cuspFunction 1 g
  have hF0 : F 0 = 0 := Periodic.cuspFunction_zero_of_zero_at_inf one_pos hzero
  have hinv : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → 0 < (Periodic.invQParam 1 q).im := fun q hq hq0 => by
    rw [Periodic.im_invQParam]
    refine mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by norm_num) ?_)
      (Real.log_neg (norm_pos_iff.2 hq0) (mem_ball_zero_iff.1 hq))
    linarith [Real.pi_pos]
  have hFd : DifferentiableOn ℂ F (ball 0 1) := fun q hq => by
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases eq_or_ne q 0 with rfl | hq0
    · exact Periodic.differentiableAt_cuspFunction_zero one_pos hgper hhol hzero.boundedAtFilter
    · rw [← Periodic.qParam_right_inv one_ne_zero hq0]
      exact Periodic.differentiableAt_cuspFunction one_ne_zero hgper
        (hgd _ (by linarith [hinv q hq hq0]))
  have hFM : MapsTo F (ball 0 1) (closedBall (F 0) M) := fun q hq => by
    rw [hF0, mem_closedBall_zero_iff]
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [hF0, norm_zero]
      exact (norm_nonneg _).trans (hgM Complex.I (by simp))
    · simp only [F]
      rw [Periodic.cuspFunction_eq_of_nonzero _ _ hq0]
      exact hgM _ (hinv q hq hq0).le
  have hzs : 0 < (z - s).im := by
    have := hs (z - s)
    rw [sub_add_cancel] at this
    linarith
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hFd hFM
    (mem_ball_zero_iff.2 (Periodic.norm_qParam_lt_one one_pos hzs))
  have hFz : F (Periodic.qParam 1 (z - s)) = g (z - s) :=
    Periodic.eq_cuspFunction one_ne_zero hgper _
  rw [hF0, dist_zero_right, dist_zero_right, Periodic.norm_qParam, hFz, div_one, div_one] at h
  simpa [g, s, sub_add_cancel, sub_sub] using h

/-- The exponential weight is integrable on the strip. -/
theorem integrableOn_exp_cuspStrip (a : ℝ) :
    IntegrableOn (fun z : ℂ => Real.exp (-2 * π * (z.im - a - 1))) (cuspStrip a) := by
  have hneg : -(2 * π) < 0 := by linarith [Real.pi_pos]
  have h1 : Integrable ((Ico (0 : ℝ) 1).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico
  have h2 : Integrable ((Ioi a).indicator fun y => Real.exp (-2 * π * (y - a - 1))) := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioi
    refine IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi a
      (show (0 : ℝ) < 2 * π by positivity)).const_mul (Real.exp (2 * π * (a + 1))))
      (fun y _ => ?_) measurableSet_Ioi
    rw [← Real.exp_add]
    ring_nf
  rw [← integrable_indicator_iff (measurableSet_cuspStrip a),
    ← Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  rw [Measure.volume_eq_prod]
  refine (h1.mul_prod h2).congr (ae_of_all _ fun p => ?_)
  by_cases h3 : a < p.2 <;> by_cases h4 : 0 ≤ p.1 ∧ p.1 < 1 <;>
    simp [cuspStrip, h3, h4]

/-- **The uniform tail.**  High in the strip there is an arbitrarily small part of the mass. -/
theorem exists_height_mass_le (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > a, ∀ φ : ℂ → ℂ, Periodic φ 1 → DifferentiableOn ℂ φ (Complex.im ⁻¹' Ioi a) →
      IntegrableOn (fun z => ‖φ z‖) (cuspStrip a) →
      mass φ (cuspStrip T) ≤ ε * mass φ (cuspStrip a) := by
  set e : ℂ → ℂ := fun z => (Real.exp (-2 * π * (z.im - a - 1)) : ℂ)
  have hw : ∀ z, ‖e z‖ = Real.exp (-2 * π * (z.im - a - 1)) := fun z => by
    simp only [e, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hwi : IntegrableOn (fun z => ‖e z‖) (cuspStrip a) := by
    simpa only [hw] using integrableOn_exp_cuspStrip a
  obtain ⟨n, hn, hn'⟩ := (((tendsto_mass_cuspStrip hwi).const_mul (8 / π)).eventually
    (Iio_mem_nhds (show 8 / π * 0 < ε by simpa using hε))).and (eventually_ge_atTop 1) |>.exists
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  refine ⟨a + n, by linarith, fun φ hper hd hint => ?_⟩
  have hsub : cuspStrip (a + n) ⊆ cuspStrip a := inter_subset_inter_right _
    (preimage_mono (Ioi_subset_Ioi (by linarith)))
  calc mass φ (cuspStrip (a + n))
      ≤ ∫ z in cuspStrip (a + n), 8 / π * mass φ (cuspStrip a) * ‖e z‖ :=
        setIntegral_mono_on (hint.mono_set hsub) ((hwi.mono_set hsub).const_mul _)
          (measurableSet_cuspStrip _) fun z hz => by
            rw [hw]
            exact norm_le_exp_of_periodic hper hd hint
              (lt_of_le_of_lt (by linarith) (hz.2 : a + n < z.im))
    _ = 8 / π * mass e (cuspStrip (a + n)) * mass φ (cuspStrip a) := by
        rw [integral_const_mul]
        unfold mass
        ring
    _ ≤ ε * mass φ (cuspStrip a) :=
        mul_le_mul_of_nonneg_right hn.le (integral_nonneg fun _ => norm_nonneg _)

end Kleinian.QuadraticDifferential
