/-
Means that grow when a disc is translated.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction
import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints
import Canon.Lemmas.FloerAnalysis.TR.TranslationAction
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Condition
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Clocks

The integral of a function along a segment of the strip in the direction of the time changes under
translations by the difference of the values at the ends of the segment.  If this is positive for a
disc, it is positive for all maps that are uniformly close on a larger segment; so the integral
tells the time of these maps.

## Main definitions and results

* `SeidelSmith.segmentMean`: the integral.
* `SeidelSmith.IsClock`: a function of a disc that tells its time.
* `SeidelSmith.MeanCondition.exists_isClock`: a condition on a mean that does.
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.GLUB (stripCurve stripPointIn apply_stripPointIn)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

section Segment

variable {X : Type*} [TopologicalSpace X]

/-- The integral of the function `f` of a map along a segment of the strip. -/
def segmentMean (f : X → ℝ) (s : Icc (0 : ℝ) 1) (a b : ℝ) (w : C(closedBall (0 : ℂ) 1, X)) : ℝ :=
  ∫ t in a..b, f (w (stripPointIn s t))

/-- A map of the disc is continuous along a line of the strip. -/
theorem continuous_apply_stripPointIn {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) (s : Icc (0 : ℝ) 1) (w : C(closedBall (0 : ℂ) 1, X)) :
    Continuous fun t => f (w (stripPointIn s t)) := by
  have h : Continuous fun t : ℝ => (s, t) := Continuous.prodMk continuous_const continuous_id
  have h' := GLUB.continuous_stripPointIn.comp h
  exact hf.comp (w.continuous.comp h')

variable {f : X → ℝ} (hf : Continuous f) (s : Icc (0 : ℝ) 1) (a b : ℝ)
include hf

/-- The integral along a segment depends continuously on the map. -/
theorem continuous_segmentMean : Continuous (segmentMean f s a b) := by
  let L : C(closedBall (0 : ℂ) 1, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ t in a..b, g (stripPointIn s t)
      map_add' := fun g g' => intervalIntegral.integral_add
        ((continuous_apply_stripPointIn continuous_id s g).intervalIntegrable _ _)
        ((continuous_apply_stripPointIn continuous_id s g').intervalIntegrable _ _)
      map_smul' := fun c g => intervalIntegral.integral_smul c fun t => g (stripPointIn s t) }
  have hL : Continuous L := (L.mkContinuous |b - a| fun g => by
    rw [mul_comm]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => g.norm_coe_le_norm _).cont
  exact hL.comp (ContinuousMap.continuous_postcomp ⟨f, hf⟩)

/-- Under translations the integral changes by the values at the ends. -/
theorem hasDerivAt_segmentMean_translate (w : C(closedBall (0 : ℂ) 1, X)) (r : ℝ) :
    HasDerivAt (fun r => segmentMean f s a b (translate r w))
      (f (w (stripPointIn s (b + r))) - f (w (stripPointIn s (a + r)))) r := by
  have hc := continuous_apply_stripPointIn hf s w
  have h (c : ℝ) : HasDerivAt (fun r => ∫ t in (0 : ℝ)..c + r, f (w (stripPointIn s t)))
      (f (w (stripPointIn s (c + r)))) r :=
    (hc.integral_hasStrictDerivAt 0 (c + r)).hasDerivAt.comp_const_add c r
  refine ((h b).sub (h a)).congr_of_eventuallyEq (.of_forall fun r => ?_)
  simp only [segmentMean, GLUB.translate_stripPointIn, Pi.sub_apply]
  rw [intervalIntegral.integral_comp_add_right fun t => f (w (stripPointIn s t)),
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]

end Segment

section Clock

variable {X E : Type*} [TopologicalSpace X] [MetricSpace E] {e : X → E}
  {v : C(closedBall (0 : ℂ) 1, X)}

/-- The function `τ` tells the time of the maps that are close to `v` on a part of the strip: it
grows when they are moved on by small times, and past its value at `v` when they are moved by any
small time and close enough to `v`. -/
structure IsClock (e : X → E) (v : C(closedBall (0 : ℂ) 1, X))
    (τ : C(closedBall (0 : ℂ) 1, X) → ℝ) : Prop where
  continuous : Continuous τ
  exists_strictMonoOn : ∃ δ > 0, ∃ R : ℝ,
    (∃ ε > 0, ∀ w, (∀ s t, |t| ≤ R → dist (stripCurve e w s t) (stripCurve e v s t) ≤ ε) →
      StrictMonoOn (fun r => τ (translate r w)) (Icc (-δ) δ)) ∧
    ∀ η ∈ Ioc 0 δ, ∃ ε > 0, ∀ w,
      (∀ s t, |t| ≤ R → dist (stripCurve e w s t) (stripCurve e v s t) ≤ ε) →
        τ (translate (-η) w) < τ v ∧ τ v < τ (translate η w)

/-- A continuous function of maps that are close on a line of the strip is close there. -/
theorem exists_forall_abs_sub_lt (he : Topology.IsEmbedding e) {f : X → ℝ} (hf : Continuous f)
    (s : Icc (0 : ℝ) 1) (R : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε > 0, ∀ w : C(closedBall (0 : ℂ) 1, X),
      (∀ s t, |t| ≤ R → dist (stripCurve e w s t) (stripCurve e v s t) ≤ ε) →
        ∀ t, |t| ≤ R → |f (w (stripPointIn s t)) - f (v (stripPointIn s t))| < κ := by
  let : MetricSpace X := he.comapMetricSpace e
  have hK : IsCompact ((fun t => v (stripPointIn s t)) '' Icc (-R) R) :=
    isCompact_Icc.image (continuous_apply_stripPointIn continuous_id s v)
  obtain ⟨ε, hε, h⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt f (fun x _ => hf.continuousAt)
      (Metric.dist_mem_uniformity hκ))
  refine ⟨ε / 2, half_pos hε, fun w hw t ht => ?_⟩
  have h1 := h (a := v (stripPointIn s t)) (b := w (stripPointIn s t)) (by
    rw [dist_comm]
    exact (hw s t ht).trans_lt (half_lt_self hε)) (mem_image_of_mem _ (abs_le.1 ht))
  rwa [← Real.dist_eq, dist_comm]

/-- **The integral along a segment is a clock** if the function is larger at the end. -/
theorem isClock_segmentMean (he : Topology.IsEmbedding e) {f : X → ℝ} (hf : Continuous f)
    {s : Icc (0 : ℝ) 1} {a b : ℝ} (hab : a < b)
    (h : f (v (stripPointIn s a)) < f (v (stripPointIn s b))) :
    IsClock e v (segmentMean f s a b) := by
  refine ⟨continuous_segmentMean hf s a b, ?_⟩
  set c := f (v (stripPointIn s b)) - f (v (stripPointIn s a)) with hc
  have hc0 : 0 < c := sub_pos.2 h
  have hF := continuous_apply_stripPointIn hf s v
  have h1 (a : ℝ) : ∀ᶠ r in 𝓝 (0 : ℝ),
      |f (v (stripPointIn s (a + r))) - f (v (stripPointIn s a))| < c / 8 := by
    have h2 : Tendsto (fun r => f (v (stripPointIn s (a + r)))) (𝓝 0)
        (𝓝 (f (v (stripPointIn s a)))) := by
      simpa [Function.comp_def] using (hF.comp (continuous_const_add a)).tendsto (0 : ℝ)
    filter_upwards [Metric.tendsto_nhds.1 h2 (c / 8) (by positivity)] with r hr
    rwa [← Real.dist_eq]
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 ((h1 a).and (h1 b))
  set R := max |a| |b| + δ with hR
  have hin : ∀ x ∈ Icc a b, ∀ r, |r| ≤ δ / 2 → |x + r| ≤ R := fun x hx r hr => by
    have h2 : |x| ≤ max |a| |b| := abs_le_max_abs_abs hx.1 hx.2
    linarith [abs_add_le x r]
  obtain ⟨ε, hε, hclose⟩ := exists_forall_abs_sub_lt (v := v) he hf s R (κ := c / 8) (by positivity)
  have hmono : ∀ w, (∀ s t, |t| ≤ R → dist (stripCurve e w s t) (stripCurve e v s t) ≤ ε) →
      StrictMonoOn (fun r => segmentMean f s a b (translate r w)) (Icc (-(δ / 2)) (δ / 2)) :=
    fun w hw => by
      have hd := hasDerivAt_segmentMean_translate hf s a b w
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun r _ => (hd r).continuousAt.continuousWithinAt) fun r hr => ?_
      rw [interior_Icc] at hr
      have hr' : |r| ≤ δ / 2 := abs_le.2 ⟨hr.1.le, hr.2.le⟩
      obtain ⟨h2, h3⟩ := hδ' (y := r) (by rw [dist_zero_right, Real.norm_eq_abs]; linarith)
      have h4 := hclose w hw (b + r) (hin b (right_mem_Icc.2 hab.le) r hr')
      have h5 := hclose w hw (a + r) (hin a (left_mem_Icc.2 hab.le) r hr')
      rw [abs_lt] at h2 h3 h4 h5
      rw [(hd r).deriv]
      linarith
  refine ⟨δ / 2, half_pos hδ, R, ⟨ε, hε, hmono⟩, fun η hη => ?_⟩
  have hv := hmono v fun _ _ _ => by rw [dist_self]; exact hε.le
  have h0 : (0 : ℝ) ∈ Icc (-(δ / 2)) (δ / 2) := ⟨by linarith, by linarith⟩
  have h2 := hv (a := -η) (b := 0) ⟨by linarith [hη.2], by linarith [hη.1]⟩ h0 (by linarith [hη.1])
  have h3 := hv (a := 0) (b := η) h0 ⟨by linarith [hη.1], hη.2⟩ hη.1
  have htr : translate 0 v = v := by
    rw [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id]
  simp only [htr] at h2 h3
  set m := min (segmentMean f s a b v - segmentMean f s a b (translate (-η) v))
    (segmentMean f s a b (translate η v) - segmentMean f s a b v)
  have hm : 0 < m := lt_min (sub_pos.2 h2) (sub_pos.2 h3)
  have hba : 0 < b - a := sub_pos.2 hab
  obtain ⟨ε', hε', hclose'⟩ := exists_forall_abs_sub_lt (v := v) he hf s R
    (κ := m / (2 * (b - a))) (by positivity)
  refine ⟨ε', hε', fun w hw => ?_⟩
  have hdist (r : ℝ) (hr : |r| ≤ δ / 2) :
      |segmentMean f s a b (translate r w) - segmentMean f s a b (translate r v)| ≤ m / 2 := by
    simp only [segmentMean, GLUB.translate_stripPointIn]
    have hi (w : C(closedBall (0 : ℂ) 1, X)) :
        IntervalIntegrable (fun t => f (w (stripPointIn s (t + r)))) volume a b :=
      ((continuous_apply_stripPointIn hf s w).comp (continuous_add_const r)).intervalIntegrable _ _
    have hC : m / (2 * (b - a)) * |b - a| = m / 2 := by
      rw [abs_of_pos hba]
      field_simp
    rw [← intervalIntegral.integral_sub (hi w) (hi v), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_).trans_eq hC
    rw [uIoc_of_le hab.le] at ht
    exact (hclose' w hw _ (hin t (Ioc_subset_Icc_self ht) r hr)).le
  have h4 := abs_le.1 (hdist η (by rw [abs_of_pos hη.1]; exact hη.2))
  have h5 := abs_le.1 (hdist (-η) (by rw [abs_neg, abs_of_pos hη.1]; exact hη.2))
  have h6 := min_le_left (segmentMean f s a b v - segmentMean f s a b (translate (-η) v))
    (segmentMean f s a b (translate η v) - segmentMean f s a b v)
  have h7 := min_le_right (segmentMean f s a b v - segmentMean f s a b (translate (-η) v))
    (segmentMean f s a b (translate η v) - segmentMean f s a b v)
  constructor <;> linarith

end Clock

namespace MeanCondition

variable {d N : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The integral of a form in a submersion along a segment of the strip is a mean. -/
theorem exists_value_eq_segmentMean {F : X → Fin N → ℝ} (hF : Continuous F) {U : Set X}
    (hU : IsOpen U) (hs : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin N → ℝ) ∞ F U)
    (hsur : ∀ x ∈ U, Function.Surjective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin N → ℝ) F x))
    (ℓ : (Fin N → ℝ) →L[ℝ] ℝ) {s : Icc (0 : ℝ) 1} (hs' : (s : ℝ) ∈ Ioo 0 1) {a b : ℝ}
    (hab : a ≤ b) : ∃ g : MeanCondition d X 1, g.card = N ∧ g.support = {(s : ℝ)} ×ˢ Icc a b ∧
      (∀ w : C(closedBall (0 : ℂ) 1, X),
        (∀ t ∈ Icc a b, w (stripPointIn s t) ∈ U) → g.IsDefinedAt (stripForm w)) ∧
      ∀ w : C(closedBall (0 : ℂ) 1, X),
        g.value (stripForm w) 0 = segmentMean (fun x => ℓ (F x)) s a b w := by
  have hm : MeasurableEmbedding (Prod.mk (s : ℝ) : ℝ → ℝ × ℝ) := measurableEmbedding_prodMk_left _
  let g : MeanCondition d X 1 :=
    { card := N
      support := {(s : ℝ)} ×ˢ Icc a b
      weight := (volume.restrict (Icc a b)).map (Prod.mk (s : ℝ))
      source := univ ×ˢ U
      toFun := fun p => F p.2
      coeff := fun _ => ContinuousLinearMap.pi fun _ => ℓ
      isCompact_support := isCompact_singleton.prod isCompact_Icc
      support_subset := prod_mono (singleton_subset_iff.2 hs') (subset_univ _)
      weight_univ_lt_top := by
        rw [hm.map_apply, preimage_univ, Measure.restrict_apply_univ]
        exact isCompact_Icc.measure_lt_top
      weight_compl_support := by
        have h1 : Prod.mk (s : ℝ) ⁻¹' ({(s : ℝ)} ×ˢ Icc a b)ᶜ ∩ Icc a b = ∅ := by
          ext t
          simp
        rw [hm.map_apply, Measure.restrict_apply' measurableSet_Icc, h1, measure_empty]
      isOpen_source := isOpen_univ.prod hU
      contMDiffOn_toFun := hs.comp contMDiffOn_snd fun _ hp => hp.2
      surjective_mfderiv := fun p hp => hsur p.2 hp.2
      continuous_coeff := continuous_const }
  refine ⟨g, rfl, rfl, fun w hw q hq => ⟨mem_univ _, ?_⟩, fun w => ?_⟩
  · have h1 := hw q.2 hq.2
    rw [apply_stripPointIn] at h1
    rwa [show q = ((s : ℝ), q.2) from Prod.ext hq.1 rfl]
  · have h1 : g.value (stripForm w) =
        ∫ t in Icc a b, fun _ : Fin 1 => ℓ (F (w (stripPointIn s t))) := by
      refine (hm.integral_map _).trans (integral_congr_ae (.of_forall fun t => ?_))
      simp only [apply_stripPointIn]
      rfl
    have hc := continuous_apply_stripPointIn (ℓ.continuous.comp hF) s w
    rw [h1, segmentMean, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).integral_comp_comm
      ((continuous_pi fun _ => hc).continuousOn.integrableOn_compact isCompact_Icc)).symm

/-- A linear map onto a space of smaller dimension may be chosen not to vanish at a vector. -/
theorem exists_surjective_apply_ne_zero (hN : 0 < N) (hNd : N ≤ 2 * d) {y : Fin d → ℂ}
    (hy : y ≠ 0) : ∃ A : (Fin d → ℂ) →L[ℝ] Fin N → ℝ, Function.Surjective A ∧ A y ≠ 0 := by
  have hfin : Module.finrank ℝ (Fin d → ℂ) = 2 * d := by
    simp [Module.finrank_pi_fintype, mul_comm]
  let b := Module.finBasisOfFinrankEq ℝ (Fin d → ℂ) hfin
  let A : (Fin d → ℂ) →ₗ[ℝ] Fin N → ℝ :=
    (LinearMap.funLeft ℝ ℝ (Fin.castLE hNd)).comp b.equivFun.toLinearMap
  have hA : Function.Surjective A := (LinearMap.funLeft_surjective_of_injective ℝ ℝ _
    (Fin.castLE_injective hNd)).comp b.equivFun.surjective
  obtain ⟨z, hz⟩ := hA fun _ => 1
  have hz' : A z ≠ 0 := fun h0 => one_ne_zero (congrFun (hz.symm.trans h0) ⟨0, hN⟩)
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) hy
    (y := z) fun h0 => hz' (by rw [h0, map_zero])
  exact ⟨A.toContinuousLinearMap.comp φ.toContinuousLinearMap, hA.comp φ.surjective, by
    change A (φ y) ≠ 0
    rwa [hφ]⟩

/-- **A clock.**  For a disc that is not constant some condition on a mean, off a given compact part
of the strip and with a given number of coordinates, tells the time. -/
theorem exists_isClock [T2Space X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {E : Type*} [MetricSpace E]
    {e : X → E} (he : Topology.IsEmbedding e) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X}
    {v : C(closedBall (0 : ℂ) 1, X)} (hv : IsOpenStripSolution J (stripForm v) x y)
    (hne : ∃ q ∈ openStrip, stripForm v q ≠ x) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hN : 0 < N) (hNd : 0 < d → N ≤ 2 * d) :
    ∃ g : MeanCondition d X 1, g.card = N ∧ Disjoint K g.support ∧ g.IsDefinedAt (stripForm v) ∧
      IsClock e v (fun w => g.value (stripForm w) 0) ∧
      ∃ c > 0, HasDerivAt (fun t => g.value (stripForm (translate t v)) 0) c 0 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨q, ⟨hq, hqK⟩, hder, -⟩ := hv.exists_regular_mem hne (isOpen_openStrip.sdiff hK.isClosed)
    sdiff_subset ⟨(1 / 2, |R| + 1), ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩, fun h => by
      have h1 := (norm_snd_le _).trans (mem_closedBall_zero_iff.1 (hR h))
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
      linarith [le_abs_self R]⟩
  set x₀ := stripForm v q with hx₀
  set c := chartAt (Fin d → ℂ) x₀
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction 𝓘(ℝ, Fin d → ℂ) x₀) := inferInstance
  have hy := (hv.fderiv_chart_eq_zero_iff hq (mem_extChartAt_source _)).not.2 hder
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 => hy (by subst h0; exact Subsingleton.elim _ _)
  obtain ⟨A, hA, hAy⟩ := exists_surjective_apply_ne_zero hN (hNd hd0) hy
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hAy
  let ℓ : (Fin N → ℝ) →L[ℝ] ℝ := A (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) x₀
    (stripForm v q)) q (0, 1)) i • ContinuousLinearMap.proj i
  let F : X → Fin N → ℝ := fun x => χ x • A (c x)
  have hF : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin N → ℝ) ∞ F :=
    χ.contMDiff_smul (A.contMDiff.comp_contMDiffOn contMDiffOn_chart)
  set U : Set X := interior {x | x ∈ c.source ∧ χ x = 1}
  have hxU : x₀ ∈ U := mem_interior_iff_mem_nhds.2
    ((c.open_source.eventually_mem (mem_chart_source _ _)).and χ.eventuallyEq_one)
  have hFU : ∀ x ∈ U, F =ᶠ[𝓝 x] fun x => A (c x) := fun x hx => by
    filter_upwards [isOpen_interior.mem_nhds hx] with z hz
    simp [F, (interior_subset hz).2]
  have hsur : ∀ x ∈ U,
      Function.Surjective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin N → ℝ) F x) := fun x hx => by
    have hx' := (interior_subset hx).1
    have h1 := mfderiv_comp x A.differentiableAt.mdifferentiableAt
      (mdifferentiableAt_atlas (I := 𝓘(ℝ, Fin d → ℂ)) (chart_mem_atlas _ x₀) hx')
    rw [A.mfderiv_eq] at h1
    rw [(hFU x hx).mfderiv_eq, show (fun x => A (c x)) = A ∘ c from rfl, h1]
    exact hA.comp ((mdifferentiable_chart _).mfderiv_surjective hx')
  let s : Icc (0 : ℝ) 1 := ⟨q.1, Ioo_subset_Icc_self hq.1⟩
  have hch := hv.eventually_chart (x₀ := x₀) hq (mem_extChartAt_source _)
  have hd : HasDerivAt (fun t => ℓ (F (v (stripPointIn s t)))) (ℓ (A (fderiv ℝ (fun q =>
      extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ (stripForm v q)) q (0, 1)))) q.2 := by
    have h1 := hch.self_of_nhds.2.2.1.differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    refine ((ℓ.comp A).hasFDerivAt.comp_hasDerivAt q.2 h1).congr_of_eventuallyEq ?_
    have h2 : Tendsto (fun t => v (stripPointIn s t)) (𝓝 q.2) (𝓝 x₀) := by
      have h3 := (continuous_apply_stripPointIn continuous_id s v).tendsto q.2
      rwa [show (id (v (stripPointIn s q.2))) = x₀ from apply_stripPointIn v s q.2] at h3
    filter_upwards [h2 (hFU x₀ hxU)] with t ht
    have h4 : F (v (stripPointIn s t)) = A (c (v (stripPointIn s t))) := ht
    rw [h4, apply_stripPointIn]
    rfl
  have hpos : 0 < ℓ (A (fderiv ℝ (fun q =>
      extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ (stripForm v q)) q (0, 1))) := mul_self_pos.2 hi
  have hgrow : ∀ᶠ t in 𝓝[>] q.2, ℓ (F (v (stripPointIn s q.2))) < ℓ (F (v (stripPointIn s t))) := by
    filter_upwards [((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      hd.hasDerivWithinAt).eventually_const_lt hpos, self_mem_nhdsWithin] with t ht ht'
    rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.2 ht')] at ht
    exact sub_pos.1 ht
  have hnear : ∀ᶠ t in 𝓝 q.2, v (stripPointIn s t) ∈ U ∧ (q.1, t) ∉ K := by
    refine Filter.Eventually.and ((continuous_apply_stripPointIn continuous_id s v).tendsto q.2
      (isOpen_interior.mem_nhds ?_)) ?_
    · rw [show (id (v (stripPointIn s q.2))) = x₀ from apply_stripPointIn v s q.2]
      exact hxU
    · exact (continuous_const.prodMk continuous_id).tendsto q.2
        (hK.isClosed.isOpen_compl.mem_nhds hqK)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨b, hb, hb'⟩ := (hgrow.and (Ioo_mem_nhdsGT (show q.2 < q.2 + ε by linarith))).exists
  obtain ⟨g, hgN, hgs, hgd, hgv⟩ := exists_value_eq_segmentMean hF.continuous isOpen_interior
    hF.contMDiffOn hsur ℓ (s := s) hq.1 hb'.1.le
  have hin : ∀ t ∈ Icc q.2 b, dist t q.2 < ε := fun t ht => by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2, hb'.2]
  have hf : Continuous fun x => ℓ (F x) := ℓ.continuous.comp hF.continuous
  refine ⟨g, hgN, ?_, hgd v fun t ht => (hball (hin t ht)).1, ?_, ?_⟩
  · rw [hgs, disjoint_right]
    rintro ⟨a, t⟩ ⟨rfl, ht⟩
    exact (hball (hin t ht)).2
  · simp only [hgv]
    exact isClock_segmentMean he hf hb'.1 hb
  · simp only [hgv]
    exact ⟨_, sub_pos.2 hb, by
      simpa using hasDerivAt_segmentMean_translate hf s q.2 b v 0⟩

end MeanCondition

end SeidelSmith
