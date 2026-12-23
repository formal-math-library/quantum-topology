/-
The perturbed functional near a pair and along trajectories.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Concentration
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.GradientBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Limits of the functional

The perturbed Chern-Simons-Dirac functional depends continuously on the pair.  Along a trajectory it
decreases, and the energy is the change of the functional.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_abs_functional_sub_le_of_near`,
  `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_functional`: the functional is continuous.
* `FurtherProofs.MonopoleKnot.SliceDatum.integral_fieldNorm_sq_le`: the energy of trajectories.
* `FurtherProofs.MonopoleKnot.SliceDatum.functional_le_of_isFlowLine`: the functional at the ends
  of a flow line.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {x : MonopoleFloer.Field D.Slice}

/-- **The functional is continuous** near a smooth pair. -/
theorem exists_abs_functional_sub_le_of_near (hx : IsSmoothField x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y, IsSmoothField y → fieldNorm D.frame 3 (y - x) ≤ δ →
      |D.functional y - D.functional x| ≤ ε := by
  have he := D.isLocalFrameOn
  obtain ⟨r, hr, C, hC, h⟩ := exists_fieldNorm_gradient_near D.contMDiff_field D.field_ne_zero
    D.isTame le_rfl hx
  set g := gradient he D.field D.perturbation
  have hg : IsSmoothMap g := isSmoothMap_gradient (contMDiff_direction he D.field D.contMDiff_field
    D.field_ne_zero) D.isTame.smooth
  set A := fieldNorm D.frame 2 (g x)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨min r (min 1 (ε / (C + A + 1))), by positivity, fun y hy hyx => ?_⟩
  have hh : IsSmoothField (y - x) := ⟨hy.1.sub hx.1, hy.2.sub hx.2⟩
  have hN : 0 ≤ fieldNorm D.frame 3 (y - x) := Real.sqrt_nonneg _
  have hN1 : fieldNorm D.frame 3 (y - x) ≤ 1 :=
    hyx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖fieldInner D.frame (g (x + s • (y - x))) (y - x)‖ ≤ ε := by
    have hs' := isSmoothField_add_smul hx hh s
    have h2 (k : ℕ) : fieldNorm D.frame k (x + s • (y - x) - x) ≤ fieldNorm D.frame k (y - x) := by
      rw [add_sub_cancel_left, fieldNorm_smul he k hh, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hs.2
    have hgx := isSmoothField_apply hg hx
    have hgs := isSmoothField_apply hg hs'
    have h3 := h _ hs' ((h2 2).trans ((fieldNorm_mono (by simp) _).trans
      (hyx.trans (min_le_left _ _))))
    have h4 : fieldNorm D.frame 2 (g (x + s • (y - x))) ≤ C + A := by
      have h5 := fieldNorm_add_le he 2 (x := g (x + s • (y - x)) - g x)
        ⟨hgs.1.sub hgx.1, hgs.2.sub hgx.2⟩ hgx
      rw [sub_add_cancel] at h5
      refine h5.trans (add_le_add_left (h3.trans ?_) _)
      exact mul_le_of_le_one_right hC ((h2 3).trans hN1)
    refine (abs_fieldInner_le he hgs hh).trans ((mul_le_mul ((fieldNorm_mono (Nat.zero_le 2)
      _).trans h4) ((fieldNorm_mono (Nat.zero_le 3) _).trans hyx) (Real.sqrt_nonneg _)
        (by positivity)).trans ?_)
    calc (C + A) * min r (min 1 (ε / (C + A + 1))) ≤ (C + A + 1) * (ε / (C + A + 1)) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one)
              ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
            (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have h2 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (D.isGradientOf_functional.hasDerivAt_line hx hh s).hasDerivWithinAt) h1
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa using h2

variable (D) in
/-- **The functional is continuous** for sequences of pairs. -/
theorem tendsto_functional {ι : Type*} {l : Filter ι} {z : ι → MonopoleFloer.Field D.Slice}
    (hz : ∀ i, IsSmoothField (z i)) (hx : IsSmoothField x)
    (h : ∀ k, Tendsto (fun i => fieldNorm D.frame k (z i - x)) l (𝓝 0)) :
    Tendsto (fun i => D.functional (z i)) l (𝓝 (D.functional x)) :=
  Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨δ, hδ, h1⟩ := exists_abs_functional_sub_le_of_near hx (half_pos hε)
    filter_upwards [(h 3).eventually_le_const hδ] with i hi
    exact (h1 _ (hz i) hi).trans_lt (half_lt_self hε)

/-- **The energy of a trajectory** is bounded by the change of the functional. -/
theorem integral_fieldNorm_sq_le {z : ℝ → MonopoleFloer.Field D.Slice} {a b : ℝ} (hab : a ≤ b)
    (hz : IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) (Icc a b) z) :
    ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤
      4 * (D.functional (z a) - D.functional (z b)) := by
  have he := D.isLocalFrameOn
  have hg : IsSmoothMap (gradient he D.field D.perturbation) := isSmoothMap_gradient
    (contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero) D.isTame.smooth
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz.1 1
  have h1 (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt (fun s => D.functional (z s))
      (-fieldInner D.frame (timeDeriv 1 z t) (timeDeriv 1 z t)) t := by
    rw [uIcc_of_le hab] at ht
    refine (D.isGradientOf_functional.hasDerivAt_comp he hg hz.1 t).congr_deriv ?_
    rw [← neg_neg (gradient he D.field D.perturbation (z t)), ← hz.2 t ht, fieldInner, fieldInner,
      ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Prod.snd_neg, Prod.fst_neg, Pi.neg_apply, inner_neg_left, neg_mul,
      Finset.sum_neg_distrib, mul_neg, neg_add]
  have hc := (contDiff_fieldInner he hv hv).continuous
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hc.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at h2
  have h3 : ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤
      ∫ t in a..b, 4 * fieldInner D.frame (timeDeriv 1 z t) (timeDeriv 1 z t) :=
    intervalIntegral.integral_mono_on hab ((continuous_fieldNorm_sq he hv 0).intervalIntegrable _ _)
      ((hc.const_mul 4).intervalIntegrable _ _) fun t _ =>
        fieldNorm_zero_sq_le_fieldInner he (isSmoothField_slice hv t)
  rw [intervalIntegral.integral_const_mul] at h3
  linarith

/-- Along a trajectory the functional does not increase. -/
theorem functional_le_of_isFlowOn {z : ℝ → MonopoleFloer.Field D.Slice} {a b : ℝ} (hab : a ≤ b)
    (hz : IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) (Icc a b) z) :
    D.functional (z b) ≤ D.functional (z a) := by
  have h1 := integral_fieldNorm_sq_le hab hz
  have h2 := intervalIntegral.integral_nonneg (f := fun t => fieldNorm D.frame 0
    (timeDeriv 1 z t) ^ 2) (μ := volume) hab fun t _ => sq_nonneg _
  linarith

variable (D) in
/-- **The functional at the ends of a flow line** does not increase. -/
theorem functional_le_of_isFlowLine {y : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) :
    D.functional y ≤ D.functional x := by
  have hs := isSmoothField_slice hz.smooth
  have h1 {l : Filter ℝ} {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
      (h : TendsToField D.frame l z x) :
      Tendsto (fun t => D.functional (z t)) l (𝓝 (D.functional x)) :=
    D.tendsto_functional hs hx ((tendsToField_iff D.isLocalFrameOn hs hx).1 h)
  refine le_of_tendsto_of_tendsto (h1 hy hz.tendsto_atTop)
    ((h1 hx hz.tendsto_atBot).comp tendsto_neg_atTop_atBot) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact functional_le_of_isFlowOn (neg_le_self ht) ⟨hz.smooth, fun s _ => hz.flow s⟩

end FurtherProofs.MonopoleKnot.SliceDatum
