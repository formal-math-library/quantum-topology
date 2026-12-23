/-
Integration over the linking torus as integration over space.
-/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples

/-!
# The density of the linking torus on space

The mean over the disc of the integrals around the circles of the linking torus is the integral
over space against one weight: the density of the disc read at the circle through the point,
divided by the distance from the axis.

## Main results

* `GaugeAnalysis.GradientExamples.integral_linkingTorus`.
-/

noncomputable section

namespace GaugeAnalysis.GradientExamples

open scoped ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb InstantonWeb.FlatModel CylinderExamples

/-- A point of the disc by its coordinates. -/
def discPoint (a b : ℝ) : Disc := WithLp.toLp 2 ![a, b]

/-- The weight of the linking torus on space. -/
def tubeWeight (x : Coord 3) : ℝ :=
  densityBump.normed volume (discPoint (Real.sqrt (x 1 ^ 2 + x 2 ^ 2) - 2) (x 0)) /
    Real.sqrt (x 1 ^ 2 + x 2 ^ 2)

/-- The density vanishes where the first coordinate is far from zero. -/
theorem density_discPoint_eq_zero {a b : ℝ} (h : 1 / 2 ≤ |a| ∨ 1 / 2 ≤ |b|) :
    densityBump.normed volume (discPoint a b) = 0 := by
  refine density_eq_zero ?_
  rcases h with h | h
  · exact h.trans
      (by simpa [discPoint, Real.norm_eq_abs] using PiLp.norm_apply_le (discPoint a b) 0)
  · exact h.trans
      (by simpa [discPoint, Real.norm_eq_abs] using PiLp.norm_apply_le (discPoint a b) 1)

/-- Near the axis the weight is zero. -/
theorem tubeWeight_eq_zero {x : Coord 3} (h : x 1 ^ 2 + x 2 ^ 2 ≤ 1) : tubeWeight x = 0 := by
  rw [tubeWeight, density_discPoint_eq_zero (Or.inl ?_), zero_div]
  have := Real.sqrt_le_one.2 h
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- The weight is smooth. -/
theorem contDiff_tubeWeight : ContDiff ℝ ∞ tubeWeight := contDiff_iff_contDiffAt.2 fun x => by
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : Coord 3 => x k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)
  have hs : ContDiff ℝ ∞ fun x : Coord 3 => x 1 ^ 2 + x 2 ^ 2 := ((hk 1).pow 2).add ((hk 2).pow 2)
  by_cases hx : x 1 ^ 2 + x 2 ^ 2 < 1
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hs.continuous continuous_const).mem_nhds hx] with z hz
    exact tubeWeight_eq_zero (le_of_lt hz)
  · have h0 : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by linarith
    have hr : ContDiffAt ℝ ∞ (fun x : Coord 3 => Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) x :=
      hs.contDiffAt.sqrt h0
    have hp : ContDiffAt ℝ ∞
        (fun x : Coord 3 => discPoint (Real.sqrt (x 1 ^ 2 + x 2 ^ 2) - 2) (x 0)) x := by
      refine contDiffAt_euclidean.2 fun k => ?_
      fin_cases k
      exacts [hr.sub contDiffAt_const, (hk 0).contDiffAt]
    exact (densityBump.contDiff_normed.contDiffAt.comp x hp).div hr
      (Real.sqrt_ne_zero'.2 (by nlinarith))

/-- The weight has compact support. -/
theorem hasCompactSupport_tubeWeight : HasCompactSupport tubeWeight := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Coord 3) 3) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  by_contra hne
  have ha : |Real.sqrt (x 1 ^ 2 + x 2 ^ 2) - 2| < 1 / 2 ∧ |x 0| < 1 / 2 := by
    constructor <;> by_contra h <;> refine hne ?_
    · rw [tubeWeight, density_discPoint_eq_zero (Or.inl (not_lt.1 h)), zero_div]
    · rw [tubeWeight, density_discPoint_eq_zero (Or.inr (not_lt.1 h)), zero_div]
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    ring
  have := Real.sq_sqrt (show 0 ≤ x 1 ^ 2 + x 2 ^ 2 by positivity)
  rw [abs_lt, abs_lt] at ha
  nlinarith [Real.sqrt_nonneg (x 1 ^ 2 + x 2 ^ 2)]

/-- Integrals over the plane of the disc in coordinates. -/
theorem integral_discPoint (f : Disc → ℝ) :
    ∫ p : ℝ × ℝ, f (discPoint p.1 p.2) = ∫ y, f y := by
  have h := (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)
  have e := h.integral_comp
    (((MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).measurableEmbedding.comp
      MeasurableEquiv.finTwoArrow.symm.measurableEmbedding) f
  refine Eq.trans (congrArg _ (funext fun p => ?_)) e
  congr 1

/-- Integrals over space as integrals over the axis and the planes across it. -/
theorem integral_space {f : Coord 3 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∫ x, f x = ∫ z, ∫ p : ℝ × ℝ, f (pt z p.1 p.2) := by
  let e : ℝ × (ℝ × ℝ) ≃ᵐ Coord 3 :=
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow.symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have he : MeasurePreserving e :=
    ((PiLp.volume_preserving_toLp (Fin 3)).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _)).comp
      ((MeasurePreserving.id volume).prod
        ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow))
  have hp : ∀ q : ℝ × (ℝ × ℝ), e q = pt q.1 q.2.1 q.2.2 := fun q => by
    refine coord_ext fun k => ?_
    fin_cases k <;> rfl
  rw [← he.integral_comp e.measurableEmbedding f]
  have hi : Integrable (fun q : ℝ × (ℝ × ℝ) => f (e q)) :=
    (he.integrable_comp_emb e.measurableEmbedding).2 (hf.integrable_of_hasCompactSupport hc)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp only [hp]

/-- **The mean of the circle integrals is an integral over space.** -/
theorem integral_linkingTorus {F : Coord 3 → ℝ} (hF : Continuous F) :
    ∫ y, densityBump.normed volume y * ∫ t in (0 : ℝ)..2 * Real.pi, F (linkingTorus t y) =
      ∫ x, tubeWeight x * F x := by
  set m : ℝ → ℝ → ℝ := fun a b => densityBump.normed volume (discPoint a b)
  have hm : Continuous fun p : ℝ × ℝ => m p.1 p.2 := by
    refine densityBump.contDiff_normed (n := 0).continuous.comp ?_
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => by fin_cases k <;> [exact continuous_fst; exact continuous_snd])
  set G : ℝ → ℝ → ℝ := fun a b =>
    m a b * ∫ t in (-Real.pi)..Real.pi, F (pt b ((2 + a) * Real.cos t) ((2 + a) * Real.sin t))
  have hpt : Continuous fun q : (ℝ × ℝ) × ℝ =>
      pt q.1.2 ((2 + q.1.1) * Real.cos q.2) ((2 + q.1.1) * Real.sin q.2) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  have hG : Continuous fun p : ℝ × ℝ => G p.1 p.2 :=
    hm.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) t => F (pt p.2 ((2 + p.1) * Real.cos t) ((2 + p.1) * Real.sin t)))
      (hF.comp hpt) _ _)
  have hG0 : ∀ a b, 1 / 2 ≤ |a| ∨ 1 / 2 ≤ |b| → G a b = 0 := fun a b h => by
    simp only [G, m, density_discPoint_eq_zero h, zero_mul]
  have hGi : Integrable fun p : ℝ × ℝ => G p.1 p.2 := by
    refine hG.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) 1) fun p hp => hG0 _ _ ?_)
    by_contra h
    rw [not_or, not_le, not_le] at h
    refine hp ?_
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (by rw [Real.norm_eq_abs]; linarith) (by rw [Real.norm_eq_abs]; linarith)
  -- the left side
  have hl : ∫ y, densityBump.normed volume y * ∫ t in (0 : ℝ)..2 * Real.pi, F (linkingTorus t y) =
      ∫ p : ℝ × ℝ, G p.1 p.2 := by
    rw [← integral_discPoint]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [G, m]
    congr 1
    have hper : Function.Periodic (fun t => F (linkingTorus t (discPoint p.1 p.2)))
        (2 * Real.pi) := fun t => by simp [linkingTorus]
    have := hper.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
    rw [this]
    rfl
  -- the right side
  have hw : ∀ z, ∫ p : ℝ × ℝ, tubeWeight (pt z p.1 p.2) * F (pt z p.1 p.2) = ∫ a, G a z := by
    intro z
    rw [← integral_comp_polarCoord_symm, polarCoord_target]
    set f : ℝ × ℝ → ℝ := fun q =>
      m (q.1 - 2) z * F (pt z (q.1 * Real.cos q.2) (q.1 * Real.sin q.2))
    have e : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        q.1 • (tubeWeight (pt z (polarCoord.symm q).1 (polarCoord.symm q).2) *
          F (pt z (polarCoord.symm q).1 (polarCoord.symm q).2)) = f q := by
      rintro ⟨r, θ⟩ ⟨hr, -⟩
      replace hr : 0 < r := hr
      have hs : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
        rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
          linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ, Real.sqrt_sq hr.le]
      simp only [polarCoord_symm_apply, tubeWeight, pt_zero, pt_one, pt_two, hs, f, m, smul_eq_mul]
      field_simp
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) e]
    have hf : Continuous f := by
      refine (hm.comp ((continuous_fst.sub continuous_const).prodMk continuous_const)).mul
        (hF.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)))
      fin_cases k <;> simp <;> fun_prop
    have hfi : IntegrableOn f (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
      refine ((hf.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 3 ×ˢ Icc (-Real.pi) Real.pi))
        ).of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) ?_)
      rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hn⟩
      have : 3 < r := not_le.1 fun h => hn ⟨⟨le_of_lt hr, h⟩, Ioo_subset_Icc_self hθ⟩
      simp only [f, m]
      rw [density_discPoint_eq_zero (Or.inl ?_), zero_mul]
      rw [abs_of_pos (by linarith)]
      linarith
    rw [Measure.volume_eq_prod] at hfi ⊢
    rw [setIntegral_prod _ hfi]
    have inner : ∀ r, ∫ θ in Ioo (-Real.pi) Real.pi, f (r, θ) = G (r - 2) z := fun r => by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      simp only [f, G, intervalIntegral.integral_const_mul, add_sub_cancel]
    simp only [inner]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => hG0 _ _ (Or.inl ?_),
      integral_sub_right_eq_self fun a => G a z]
    rw [mem_Ioi, not_lt] at hr
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hc : HasCompactSupport fun x => tubeWeight x * F x :=
    hasCompactSupport_tubeWeight.mul_right
  rw [hl, integral_space (f := fun x => tubeWeight x * F x)
    (contDiff_tubeWeight.continuous.mul hF) hc]
  simp only [hw]
  rw [Measure.volume_eq_prod] at hGi ⊢
  exact (integral_integral_swap hGi).symm.trans (integral_prod _ hGi).symm |>.symm

end GaugeAnalysis.GradientExamples

end
