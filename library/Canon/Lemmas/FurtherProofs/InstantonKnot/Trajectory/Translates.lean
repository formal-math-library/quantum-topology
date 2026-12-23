/-
Translates in time depend continuously on the translation.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Class
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SolutionSpace

/-!
# Translates in time

A section over a cylinder whose derivative in time decays exponentially is moved in time.  The
result depends continuously on the translation, in `L²` and in `L⁴`.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.tendsto_sectionDist_translate`.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The change of a function whose derivative decays. -/
private theorem norm_sub_le_of_exp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f f' : ℝ → V} {C δ r s : ℝ} (hδ : 0 < δ) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, ‖f' t‖ ≤ C * Real.exp (-δ * |t|)) (hr : |r - s| ≤ 1) (t : ℝ) :
    ‖f (t + r) - f (t + s)‖ ≤ |r - s| * (C * Real.exp (δ * (|s| + 1)) * Real.exp (-δ * |t|)) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb 0)) (Real.exp_pos _)
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc (t + s) (t + r))
    (fun x _ => (hf x).hasDerivWithinAt) (fun x hx => ?_) (convex_uIcc _ _) left_mem_uIcc
    right_mem_uIcc (C := C * Real.exp (δ * (|s| + 1)) * Real.exp (-δ * |t|))
  · refine h1.trans_eq ?_
    rw [add_sub_add_left_eq_sub, Real.norm_eq_abs, mul_comm]
  · refine (hb x).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    have h2 : |x - (t + s)| ≤ 1 := by
      refine (abs_sub_left_of_mem_uIcc hx).trans ?_
      rwa [add_sub_add_left_eq_sub]
    have h3 : |t| ≤ |x| + (|s| + 1) := by
      calc |t| = |x - (x - (t + s)) - s| := by congr 1; ring
        _ ≤ |x - (x - (t + s))| + |s| := abs_sub _ _
        _ ≤ |x| + |x - (t + s)| + |s| := by gcongr; exact abs_sub _ _
        _ ≤ |x| + (|s| + 1) := by linarith
    nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [BoundarylessManifold I N] [SecondCountableTopology N] {n : ℕ}
  {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Translates in time** depend continuously on the translation. -/
theorem MetricFrame.tendsto_sectionDist_translate {f f' : ℝ × N → V} {C δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ p, HasDerivAt (fun t => f (t, p.2)) (f' p) p.1)
    (hb : ∀ p, ‖f' p‖ ≤ C * Real.exp (-δ * |p.1|))
    (hm : ∀ c, AEStronglyMeasurable (fun p : ℝ × N => f (p.1 + c, p.2)) T.cylinder.volume) (s : ℝ) :
    Tendsto (fun r => T.cylinder.sectionDist (fun p => f (p.1 + r, p.2)) fun p => f (p.1 + s, p.2))
      (𝓝 s) (𝓝 0) := by
  set φ : ℝ × N → ℝ := fun p => C * Real.exp (δ * (|s| + 1)) * Real.exp (-δ * |p.1|)
  have h1 : T.cylinder.IsNear φ 0 := by
    refine ⟨?_, |C * Real.exp (δ * (|s| + 1))|, fun p => ?_⟩
    · simp only [Pi.zero_apply, sub_zero]
      rw [T.volume_cylinder]
      refine MemLp.comp_fst (f := fun t : ℝ => C * Real.exp (δ * (|s| + 1)) *
        Real.exp (-δ * |t|)) (MemLp.const_mul ?_ _) T.volume
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      refine (FarTopology.InstantonClosed.Cylinder.integrable_exp_neg_abs_time
        (mul_pos two_pos hδ)).congr (ae_of_all _ fun t => ?_)
      beta_reduce
      rw [← Real.exp_nat_mul]
      ring_nf
    · rw [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le) (abs_nonneg _)))
  have h2 := h1.memLp_two.eLpNorm_ne_top
  have h4 := h1.memLp_four.eLpNorm_ne_top
  simp only [Pi.zero_apply, sub_zero] at h2 h4
  have h5 : Tendsto (fun r => ENNReal.ofReal |r - s| *
      max (eLpNorm φ 2 T.cylinder.volume) (eLpNorm φ 4 T.cylinder.volume)) (𝓝 s) (𝓝 0) := by
    have h6 : Tendsto (fun r => ENNReal.ofReal |r - s|) (𝓝 s) (𝓝 0) := by
      have h7 : Continuous fun r => ENNReal.ofReal |r - s| :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using h7.tendsto s
    simpa using ENNReal.Tendsto.mul_const h6 (.inr (max_lt h2.lt_top h4.lt_top).ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h5
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [Metric.closedBall_mem_nhds s one_pos] with r hr
  rw [Metric.mem_closedBall, Real.dist_eq] at hr
  have h6 (q : ℝ≥0∞) : eLpNorm (fun p : ℝ × N => f (p.1 + r, p.2) - f (p.1 + s, p.2)) q
      T.cylinder.volume ≤ ENNReal.ofReal |r - s| * eLpNorm φ q T.cylinder.volume := by
    have h7 := eLpNorm_const_smul |r - s| φ q T.cylinder.volume
    rw [Real.enorm_eq_ofReal (abs_nonneg _)] at h7
    rw [← h7]
    exact eLpNorm_mono_real fun p => norm_sub_le_of_exp hδ (f := fun t => f (t, p.2))
      (f' := fun t => f' (t, p.2)) (fun t => hf (t, p.2)) (fun t => hb (t, p.2)) hr p.1
  rw [MetricFrame.sectionDist_eq ((hm r).sub (hm s))]
  exact max_le ((h6 2).trans (mul_le_mul_right (le_max_left _ _) _))
    ((h6 4).trans (mul_le_mul_right (le_max_right _ _) _))

end FurtherProofs.InstantonKnot
