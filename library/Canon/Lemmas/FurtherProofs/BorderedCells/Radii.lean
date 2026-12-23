/-
Changes of a function along radii of the disc.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Planar.CircleAverage

/-!
# Changes along radii

Over an arc of directions the changes of a function between two circles about the centre of the unit
disc are bounded by the integral over the disc of any function that bounds its differential along
these radii.

## Main results

* `FurtherProofs.BorderedCells.mul_integral_abs_sub_le`: the bound.
-/

open Metric Filter Set MeasureTheory
open FloerTheory.BorderedNice (circleMap_mem_ball_one)
open scoped Topology Real Interval

noncomputable section

namespace FurtherProofs.BorderedCells

/-- The derivative of a point in polar coordinates along the radius. -/
theorem hasDerivAt_circleMap_radius (t ρ : ℝ) :
    HasDerivAt (fun ρ : ℝ => circleMap 0 ρ t) (circleMap 0 1 t) ρ := by
  simpa [circleMap] using (hasDerivAt_id ρ).ofReal_comp.mul_const (Complex.exp (t * Complex.I))

variable {g : ℂ → ℝ} {r R a b : ℝ}

/-- In polar coordinates the integral over a sector is at most that over the disc. -/
theorem mul_integral_sector_le (hg : ContinuousOn g (ball 0 1)) (h0 : ∀ z, 0 ≤ g z)
    (hi : IntegrableOn g (ball 0 1)) (hr : 0 < r) (hR : R < 1) (ha : -π ≤ a) (hb : b ≤ π) :
    r * ∫ t in Ioc a b, ∫ ρ in Ioc r R, g (circleMap 0 ρ t) ≤ ∫ z in ball (0 : ℂ) 1, g z := by
  set B := Icc r R ×ˢ Icc (-π) π with hB
  have hmem : ∀ {ρ}, ρ ∈ Icc r R → ∀ t, circleMap 0 ρ t ∈ ball (0 : ℂ) 1 := fun hρ t =>
    circleMap_mem_ball_one (by rw [abs_of_pos (hr.trans_le hρ.1)]; exact hρ.2.trans_lt hR) t
  have hNc : ContinuousOn (fun q : ℝ × ℝ => g (circleMap 0 q.1 q.2)) B :=
    hg.comp (by unfold circleMap; fun_prop) fun q hq => hmem hq.1 q.2
  have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hsub : Ioc r R ×ˢ Ioc (-π) π ⊆ B := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hprod : (volume.restrict (Ioc r R)).prod (volume.restrict (Ioc (-π) π)) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioc r R ×ˢ Ioc (-π) π) := by
    rw [Measure.prod_restrict]
    rfl
  have hNi : Integrable (Function.uncurry fun ρ t => g (circleMap 0 ρ t))
      ((volume.restrict (Ioc r R)).prod (volume.restrict (Ioc (-π) π))) := by
    rw [hprod]
    exact (hNc.integrableOn_compact hBc).mono_set hsub
  have hab' : Ioc a b ⊆ Ioc (-π) π := Ioc_subset_Ioc ha hb
  have hNi' : Integrable (Function.uncurry fun ρ t => g (circleMap 0 ρ t))
      ((volume.restrict (Ioc r R)).prod (volume.restrict (Ioc a b))) :=
    hNi.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hab' le_rfl))
  set A : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ ≤ R}
  have hA : A ⊆ ball 0 1 := fun z hz => mem_ball_zero_iff.2 (hz.2.trans_lt hR)
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have e : ∫ z in A, g z = ∫ p, p.1 * g (circleMap 0 p.1 p.2)
      ∂((volume.restrict (Ioc r R)).prod (volume.restrict (Ioc (-π) π))) := by
    rw [← restrict_Ioo_eq_restrict_Ioc (a := -π), Measure.prod_restrict,
      ← Measure.volume_eq_prod, ← integral_indicator hAm,
      ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    rw [setIntegral_congr_fun (g := (Ioc r R ×ˢ univ).indicator fun p => p.1 *
        g (circleMap 0 p.1 p.2)) (measurableSet_Ioi.prod measurableSet_Ioo) ?_,
      setIntegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ), prod_inter_prod,
      inter_univ, inter_eq_right.2 (show Ioc r R ⊆ Ioi 0 from fun ρ hρ => hr.trans hρ.1)]
    intro p hp
    have hp' : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
      simp [circleMap, Complex.exp_mul_I]
    have hiff : circleMap 0 p.1 p.2 ∈ A ↔ p ∈ Ioc r R ×ˢ univ := by
      simp [A, abs_of_pos (mem_Ioi.1 hp.1), and_comm]
    simp only [hp', indicator, hiff, smul_eq_mul, mul_ite, mul_zero]
  calc r * ∫ t in Ioc a b, ∫ ρ in Ioc r R, g (circleMap 0 ρ t)
      = r * ∫ p, g (circleMap 0 p.1 p.2)
          ∂((volume.restrict (Ioc r R)).prod (volume.restrict (Ioc a b))) := by
        rw [← integral_integral_swap hNi', integral_integral hNi']
    _ ≤ r * ∫ p, g (circleMap 0 p.1 p.2)
          ∂((volume.restrict (Ioc r R)).prod (volume.restrict (Ioc (-π) π))) := by
        refine mul_le_mul_of_nonneg_left ?_ hr.le
        exact integral_mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hab' le_rfl))
          (Eventually.of_forall fun p => h0 _) hNi
    _ = ∫ p, r * g (circleMap 0 p.1 p.2)
          ∂((volume.restrict (Ioc r R)).prod (volume.restrict (Ioc (-π) π))) :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ z in A, g z := by
        rw [e]
        have hi : Integrable (fun p : ℝ × ℝ => p.1 * g (circleMap 0 p.1 p.2))
            ((volume.restrict (Ioc r R)).prod (volume.restrict (Ioc (-π) π))) := by
          rw [hprod]
          exact ((continuousOn_fst.mul hNc).integrableOn_compact hBc).mono_set hsub
        refine integral_mono_ae (hNi.const_mul r) hi ?_
        rw [hprod]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        exact mul_le_mul_of_nonneg_right hp.1.1.le (h0 _)
    _ ≤ ∫ z in ball (0 : ℂ) 1, g z :=
        setIntegral_mono_set hi (Eventually.of_forall fun z => h0 z) (Eventually.of_forall hA)

/-- **The changes along the radii** of an arc are at most the integral over the disc of a function
that bounds the differential there. -/
theorem mul_integral_abs_sub_le {V : ℂ → ℝ} (hV : ContDiffOn ℝ 1 V (ball 0 1))
    (hg : ContinuousOn g (ball 0 1)) (h0 : ∀ z, 0 ≤ g z) (hi : IntegrableOn g (ball 0 1))
    (hr : 0 < r) (hrR : r ≤ R) (hR : R < 1) (ha : -π ≤ a) (hab : a ≤ b) (hb : b ≤ π)
    (hle : ∀ ρ ∈ Icc r R, ∀ t ∈ Icc a b,
      ‖fderiv ℝ V (circleMap 0 ρ t)‖ ≤ g (circleMap 0 ρ t)) :
    r * ∫ t in a..b, |V (circleMap 0 R t) - V (circleMap 0 r t)| ≤ ∫ z in ball (0 : ℂ) 1, g z := by
  have hmem : ∀ {ρ}, ρ ∈ Icc r R → ∀ t, circleMap 0 ρ t ∈ ball (0 : ℂ) 1 := fun hρ t =>
    circleMap_mem_ball_one (by rw [abs_of_pos (hr.trans_le hρ.1)]; exact hρ.2.trans_lt hR) t
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hr.le)
    (mul_integral_sector_le hg h0 hi hr hR ha hb)
  rw [intervalIntegral.integral_of_le hab]
  have hgc : ∀ t, ContinuousOn (fun ρ => g (circleMap 0 ρ t)) (Icc r R) := fun t =>
    hg.comp (by unfold circleMap; fun_prop) fun ρ hρ => hmem hρ t
  have hray : ∀ t ∈ Ioc a b, |V (circleMap 0 R t) - V (circleMap 0 r t)| ≤
      ∫ ρ in Ioc r R, g (circleMap 0 ρ t) := by
    intro t ht
    have hc : ContinuousOn (fun ρ => fderiv ℝ V (circleMap 0 ρ t) (circleMap 0 1 t)) (Icc r R) :=
      ((hV.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp (by unfold circleMap; fun_prop)
        fun ρ hρ => hmem hρ t).clm_apply continuousOn_const
    have h1 : V (circleMap 0 R t) - V (circleMap 0 r t) =
        ∫ ρ in r..R, fderiv ℝ V (circleMap 0 ρ t) (circleMap 0 1 t) := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ρ => V (circleMap 0 ρ t))
        (fun ρ hρ => ?_) ?_).symm
      · rw [uIcc_of_le hrR] at hρ
        exact ((hV.differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (hmem hρ t))).hasFDerivAt.comp_hasDerivAt ρ
            (hasDerivAt_circleMap_radius t ρ)
      · exact (hc.mono (uIcc_of_le hrR).subset).intervalIntegrable
    rw [h1, ← intervalIntegral.integral_of_le hrR]
    refine (intervalIntegral.abs_integral_le_integral_abs hrR).trans
      (intervalIntegral.integral_mono_on hrR ?_ ?_ fun ρ hρ => ?_)
    · exact (hc.abs.mono (uIcc_of_le hrR).subset).intervalIntegrable
    · exact ((hgc t).mono (uIcc_of_le hrR).subset).intervalIntegrable
    · refine (((fderiv ℝ V _).le_opNorm _).trans ?_).trans (hle ρ hρ t (Ioc_subset_Icc_self ht))
      simp
  have hB : Integrable (Function.uncurry fun t ρ => g (circleMap 0 ρ t))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc r R))) := by
    rw [Measure.prod_restrict]
    have hc : ContinuousOn (fun q : ℝ × ℝ => g (circleMap 0 q.2 q.1)) (Icc a b ×ˢ Icc r R) :=
      hg.comp (by unfold circleMap; fun_prop) fun q hq => hmem hq.2 q.1
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine setIntegral_mono_on ?_ hB.integral_prod_left measurableSet_Ioc hray
  have hVc : ∀ ρ ∈ Icc r R, Continuous fun t => V (circleMap 0 ρ t) := fun ρ hρ =>
    hV.continuousOn.comp_continuous (continuous_circleMap 0 ρ) (hmem hρ)
  exact (((hVc R (right_mem_Icc.2 hrR)).sub (hVc r (left_mem_Icc.2 hrR))).abs.integrableOn_Icc
    ).mono_set Ioc_subset_Icc_self

end FurtherProofs.BorderedCells
