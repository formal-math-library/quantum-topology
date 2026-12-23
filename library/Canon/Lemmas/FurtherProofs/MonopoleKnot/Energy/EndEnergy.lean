/-
The energy of monopoles on the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Integral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Charge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SliceBound

/-!
# The energy on an end

The perturbed Chern-Simons-Dirac functional of the slices of a monopole on an end decreases by the
square of its gradient.  Integrated against the derivative of a cut-off function, it differs from
the Chern-Simons functional of the connection by a small part of the energy.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.End.integral_gradient`: the energy on an end.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_abs_integral_sub_le`: the two functionals.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {v : M → PairSpace}

namespace End

variable (e : S.End)

/-- The gradient of a slice of an end. -/
def gradient (v : M → PairSpace) (t : ℝ) : MonopoleFloer.Field e.datum.Slice :=
  MonopoleFloer.gradient e.datum.isLocalFrameOn e.datum.field e.datum.perturbation (e.slice v t)

variable {e} [BoundarylessManifold I M] {δ b : ℝ} (hδ : 0 < δ) (hv : S.pairs.IsSmooth v)
  (he : ∀ t y, e.sign * t ∈ Icc δ b →
    S.equation v (e.map (t, y)) + e.term 1 v (e.map (t, y)) = 0)

section

include hδ hv he

/-- Functions of the slices of a monopole on an end. -/
theorem hasDerivAt_comp_slice {f : MonopoleFloer.Field e.datum.Slice → ℝ}
    {q : MonopoleFloer.Field e.datum.Slice → MonopoleFloer.Field e.datum.Slice}
    (hf : IsGradientOf e.datum.frame f q) (hq : IsSmoothMap q)
    (hq0 : ∀ x c, IsSmoothField x → ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c → fieldInner e.datum.frame (q x)
      (orbitDirection e.datum.isLocalFrameOn e.datum.field x c) = 0) {s : ℝ} (hs : s ∈ Icc δ b) :
    HasDerivAt (fun s => f (e.slice v (e.sign * s))) (-(e.sign * fieldInner e.datum.frame
      (q (e.slice v (e.sign * s))) (e.gradient v (e.sign * s)))) s := by
  have hs' : e.sign * (e.sign * s) = s := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  have h1 := e.toNeck.hasDerivAt_comp_slice hv ((e.mem_times _).2 (by rw [hs']; linarith [hs.1]))
    (fun y => he (e.sign * s) y (by rwa [hs'])) hf hq hq0
  refine (h1.comp s ((hasDerivAt_id s).const_mul e.sign)).congr_deriv ?_
  rw [mul_one, neg_mul, mul_comm]
  rfl

/-- The functional of a monopole on an end. -/
theorem hasDerivAt_functional {s : ℝ} (hs : s ∈ Icc δ b) :
    HasDerivAt (fun s => e.datum.functional (e.slice v (e.sign * s))) (-(e.sign *
      fieldInner e.datum.frame (e.gradient v (e.sign * s)) (e.gradient v (e.sign * s)))) s :=
  hasDerivAt_comp_slice hδ hv he e.datum.isGradientOf_functional
    (isSmoothMap_gradient (SeibergWitten.contMDiff_direction e.datum.isLocalFrameOn e.datum.field
      e.datum.contMDiff_field e.datum.field_ne_zero) e.datum.isTame.smooth) (fun _ _ hx hc =>
    fieldInner_gradient_orbitDirection hc e.datum.contMDiff_field e.datum.field_ne_zero
      e.datum.isTame hx) hs

end

variable {R : ℝ} {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (h1 : ∀ s ≤ δ, η s = 1)
  (h0 : ∀ s, R ≤ s → η s = 0)

omit [BoundarylessManifold I M] in
include hv in
/-- Scalar products on the slices of an end. -/
private theorem continuousAt_fieldInner
    {q q' : MonopoleFloer.Field e.datum.Slice → MonopoleFloer.Field e.datum.Slice}
    (hq : IsSmoothMap q) (hq' : IsSmoothMap q') {s : ℝ} (hs : 0 < s) : ContinuousAt (fun s =>
      fieldInner e.datum.frame (q (e.slice v (e.sign * s))) (q' (e.slice v (e.sign * s)))) s :=
  (ContinuousOn.comp (s := Ioi 0) (f := (e.sign * ·))
    (e.toNeck.continuousOn_fieldInner_slice hv hq hq') (continuous_const_mul _).continuousOn
      fun s hs => (e.mem_times _).2 (by rwa [← mul_assoc, e.sign_mul_self, one_mul])).continuousAt
        (Ioi_mem_nhds hs)

/-- The gradient of the functional is smooth. -/
private theorem isSmoothMap_gradient_datum (D : SliceDatum) :
    IsSmoothMap (MonopoleFloer.gradient D.isLocalFrameOn D.field D.perturbation) :=
  isSmoothMap_gradient (SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field
    D.contMDiff_field D.field_ne_zero) D.isTame.smooth

omit [BoundarylessManifold I M] in
include hδ hv hη h1 in
/-- The square of the gradient far out. -/
theorem continuous_gradient : Continuous fun s => (1 - η s) * fieldInner e.datum.frame
    (e.gradient v (e.sign * s)) (e.gradient v (e.sign * s)) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  rcases lt_or_ge s δ with hs | hs
  · refine continuousAt_const (y := (0 : ℝ)) |>.congr ?_
    filter_upwards [Iio_mem_nhds hs] with r hr
    rw [h1 r (le_of_lt hr), sub_self, zero_mul]
  · exact (continuous_const.sub hη.continuous).continuousAt.mul (continuousAt_fieldInner hv
      (isSmoothMap_gradient_datum _) (isSmoothMap_gradient_datum _) (hδ.trans_le hs))

include hδ hv he hη h1 h0 in
/-- **The energy of a monopole on an end** is a difference of functionals. -/
theorem integral_gradient (hb : R < b) :
    ∫ s in 0..b, (1 - η s) * fieldInner e.datum.frame (e.gradient v (e.sign * s))
        (e.gradient v (e.sign * s)) =
      -(e.sign * (e.datum.functional (e.slice v (e.sign * b)) +
        ∫ s, deriv η s * e.datum.functional (e.slice v (e.sign * s)))) := by
  set F : ℝ → ℝ := fun s => e.datum.functional (e.slice v (e.sign * s)) with hF'
  set G : ℝ → ℝ := fun s => fieldInner e.datum.frame (e.gradient v (e.sign * s))
    (e.gradient v (e.sign * s))
  have hF {s : ℝ} (hs : s ∈ Icc δ b) : HasDerivAt F (-(e.sign * G s)) s :=
    hasDerivAt_functional hδ hv he hs
  have hG : Continuous fun s => (1 - η s) * G s := continuous_gradient hδ hv hη h1
  have hδR : δ < R := by
    by_contra h
    have h2 := h1 R (not_lt.1 h)
    rw [h0 R le_rfl] at h2
    exact zero_ne_one h2
  have h2 (s : ℝ) (hs : s ∉ Icc δ R) : deriv η s * F s = 0 := by
    rw [deriv_cutoff_eq_zero h1 h0 hs, zero_mul]
  have hi : Integrable fun s => deriv η s * F s :=
    integrable_mul_of_notMem_Icc (hη.continuous_deriv (by simp))
      (fun _ hs => deriv_cutoff_eq_zero h1 h0 hs) fun _ hs =>
        (hF ⟨hs.1, hs.2.trans hb.le⟩).continuousAt
  have hK (s : ℝ) (hs : s ∈ uIcc 0 b) : HasDerivAt (fun s => (1 - η s) * F s)
      (-(deriv η s * F s) - e.sign * ((1 - η s) * G s)) s := by
    rw [uIcc_of_le (by linarith)] at hs
    rcases lt_or_ge s δ with hs' | hs'
    · rw [h1 s hs'.le, h2 s fun h => not_le.2 hs' h.1, sub_self, zero_mul, neg_zero, mul_zero,
        sub_zero]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs'] with r hr
      rw [h1 r (le_of_lt hr), sub_self, zero_mul]
    · refine (((hη.differentiable (by simp) s).hasDerivAt.const_sub 1).mul
        (hF ⟨hs', hs.2⟩)).congr_deriv ?_
      ring
  have hi' : IntervalIntegrable (fun s => -(deriv η s * F s)) volume 0 b :=
    hi.neg.intervalIntegrable
  have hG' := (hG.const_mul e.sign).intervalIntegrable (μ := volume) 0 b
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hK (hi'.sub hG')
  have h4 : ∫ s in 0..b, deriv η s * F s = ∫ s, deriv η s * F s :=
    intervalIntegral.integral_eq_integral_of_support_subset fun s hs => by
      by_contra h5
      exact hs (h2 s fun h6 => h5 ⟨hδ.trans_le h6.1, h6.2.trans hb.le⟩)
  rw [intervalIntegral.integral_sub hi' hG', intervalIntegral.integral_neg, h4,
    intervalIntegral.integral_const_mul, h0 b hb.le, h1 0 hδ.le, sub_self, zero_mul, sub_zero,
    sub_zero, one_mul] at h3
  linear_combination -e.sign * h3 - (∫ s in 0..b, (1 - η s) * G s) * e.sign_mul_self

include hδ hv he hη h1 h0 in
/-- The spinor of a monopole on an end. -/
private theorem integral_spinor (hb : R < b) :
    Integrable (fun s => deriv η s * fieldInner e.datum.frame
        (spinorPart (e.slice v (e.sign * s))) (e.gradient v (e.sign * s))) ∧
      Integrable (fun s => deriv (deriv η) s *
        ((1 / 2) * ∫ y, ‖(e.slice v (e.sign * s)).2 y‖ ^ 2 ∂frameVolume e.datum.frame)) ∧
      ∫ s, deriv η s *
        fieldInner e.datum.frame (spinorPart (e.slice v (e.sign * s))) (e.gradient v (e.sign * s)) =
          e.sign * ∫ s, deriv (deriv η) s *
            ((1 / 2) * ∫ y, ‖(e.slice v (e.sign * s)).2 y‖ ^ 2 ∂frameVolume e.datum.frame) := by
  set X : ℝ → ℝ := fun s =>
    fieldInner e.datum.frame (spinorPart (e.slice v (e.sign * s))) (e.gradient v (e.sign * s))
  set U : ℝ → ℝ := fun s =>
    (1 / 2) * ∫ y, ‖(e.slice v (e.sign * s)).2 y‖ ^ 2 ∂frameVolume e.datum.frame
  have hU {s : ℝ} (hs : s ∈ Icc δ R) : HasDerivAt U (-(e.sign * X s)) s :=
    hasDerivAt_comp_slice hδ hv he (isGradientOf_spinorPart e.datum.isLocalFrameOn)
      isSmoothMap_spinorPart (fun _ _ _ _ => fieldInner_spinorPart_orbitDirection _ _ _ _)
      ⟨hs.1, hs.2.trans hb.le⟩
  have hη' : ContDiff ℝ ∞ (deriv η) := hη.iterate_deriv 1
  have h2 {s : ℝ} (hs : s ∉ Icc δ R) : deriv η =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with r hr using
      deriv_cutoff_eq_zero h1 h0 hr
  have h3 {s : ℝ} (hs : s ∉ Icc δ R) : deriv (deriv η) s = 0 := by
    rw [(h2 hs).deriv_eq, deriv_const]
  have hX := integrable_mul_of_notMem_Icc (F := X) hη'.continuous (fun _ hs => (h2 hs).eq_of_nhds)
    fun s hs => continuousAt_fieldInner hv isSmoothMap_spinorPart (isSmoothMap_gradient_datum _)
      (hδ.trans_le hs.1)
  have hi := integrable_mul_of_notMem_Icc (F := U) (hη'.continuous_deriv (by simp))
    (fun _ hs => h3 hs) fun s hs => (hU hs).continuousAt
  refine ⟨hX, hi, ?_⟩
  have h4 (s : ℝ) : HasDerivAt (fun s => deriv η s * U s)
      (deriv (deriv η) s * U s - e.sign * (deriv η s * X s)) s := by
    by_cases hs : s ∈ Icc δ R
    · refine ((hη'.differentiable (by simp) s).hasDerivAt.mul (hU hs)).congr_deriv ?_
      ring
    · rw [h3 hs, (h2 hs).eq_of_nhds, zero_mul, zero_mul, mul_zero, sub_zero]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [h2 hs] with r hr
      rw [hr, zero_mul]
  have h5 := integral_eq_zero_of_hasDerivAt_of_integrable h4 (hi.sub (hX.const_mul _))
    (integrable_mul_of_notMem_Icc hη'.continuous (fun _ hs => (h2 hs).eq_of_nhds) fun s hs =>
      (hU hs).continuousAt)
  rw [integral_sub hi (hX.const_mul _), integral_const_mul] at h5
  linear_combination -e.sign * h5 - (∫ s, deriv η s * X s) * e.sign_mul_self

end End

section Bound

variable [BoundarylessManifold I M]

/-- The energy of the connection on a slice. -/
private theorem integral_curvature_le (e : S.End) (hv : S.pairs.IsSmooth v) {s : ℝ} (hs : 0 < s) :
    ∫ y, ∑ k, starCurvature e.datum.isLocalFrameOn e.datum.field (e.slice v (e.sign * s)).1 y k ^ 2
        ∂frameVolume e.datum.frame ≤
      4 * ∫ y, S.energyDensity (fun x => (v x).fst) (e.map (e.sign * s, y))
        ∂frameVolume e.datum.frame := by
  have ht : e.sign * s ∈ e.times := by rwa [e.mem_times, ← mul_assoc, e.sign_mul_self, one_mul]
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
    (integrable_frameVolume e.datum.isLocalFrameOn (continuous_const.mul
      ((continuous_energyDensity (MetricBundle.isSmooth_prod.1 hv).1).comp
        (e.map.continuousOn.comp_continuous (Continuous.prodMk_right _) fun y =>
          e.source_map ▸ ⟨ht, trivial⟩)))) (ae_of_all _ fun y => ?_)
  have h2 (i : Fin 3) := e.toNeck.curvature_map_succ hv ht y i
  simp only [energyDensity, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (S.curvature (fun x => (v x).fst) 0 i.succ (e.map (e.sign * s, y)))]

omit [BoundarylessManifold I M] in
/-- The norm of the spinor on a slice. -/
private theorem norm_slice (e : S.End) (v : M → PairSpace) (t : ℝ) (y : e.datum.Slice) :
    ‖(e.slice v t).2 y‖ = ‖(v (e.map (t, y))).snd‖ :=
  ((congrArg (fun p : PairSpace => ‖p.snd‖) (e.toNeck.toPath_time_slice v (t, y)).symm).trans
    (norm_toSpinor e.datum.isLocalFrameOn e.datum.contMDiff_field e.datum.field_ne_zero)).symm

/-- The square of a spinor against its fourth power. -/
private theorem integral_sq_le {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f : Y → ℍ[ℝ]}
    (hf : Continuous f) : ∫ y, ‖f y‖ ^ 2 ∂frameVolume e ≤
      (frameVolume e).real univ + ∫ y, ‖f y‖ ^ 4 ∂frameVolume e := by
  have h1 (n : ℕ) : Integrable (fun y => ‖f y‖ ^ n) (frameVolume e) :=
    integrable_frameVolume he (hf.norm.pow n)
  have h2 : Integrable (fun _ : Y => (1 : ℝ)) (frameVolume e) :=
    integrable_frameVolume he continuous_const
  refine (integral_mono (h1 2) (h2.add (h1 4)) fun y => ?_).trans_eq ?_
  · simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖f y‖ ^ 2 - 1)]
  · simp only [Pi.add_apply]
    rw [integral_add h2 (h1 4), integral_const, smul_eq_mul, mul_one]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {κ : Type*} {Φ : κ → S.End} {τ : M → ℝ} (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) {δ R : ℝ}
  (hδ : 0 < δ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (h1 : ∀ s ≤ δ, η s = 1) (h0 : ∀ s, R ≤ s → η s = 0)
  (hη0 : ∀ s, 0 ≤ η s) (hη1 : ∀ s, η s ≤ 1)
include h hδ hη h1 h0 hη0 hη1

/-- **The two functionals on an end** differ by a small part of the energy. -/
theorem exists_abs_integral_sub_le (k : κ) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ C, ∀ v b, S.pairs.IsSmooth v → R < b →
      (∀ t y, (Φ k).sign * t ∈ Icc δ b →
        S.equation v ((Φ k).map (t, y)) + (Φ k).term 1 v ((Φ k).map (t, y)) = 0) →
      ∫ x in {x | τ x ≤ R}, ‖(v x).snd‖ ^ 4 ∂T.volume ≤ B →
      |(∫ s, deriv η s * (Φ k).datum.functional ((Φ k).slice v ((Φ k).sign * s))) -
        ∫ s, deriv η s * chernSimonsDirac (Φ k).datum.isLocalFrameOn (Φ k).datum.field
          (((Φ k).slice v ((Φ k).sign * s)).1, 0)| ≤
        ε * ((∫ x in (Φ k).map.target,
            η (τ x) * S.energyDensity (fun x => (v x).fst) x ∂T.volume) +
          ∫ s in 0..b, (1 - η s) * fieldInner (Φ k).datum.frame
            ((Φ k).gradient v ((Φ k).sign * s)) ((Φ k).gradient v ((Φ k).sign * s))) + C := by
  set e := Φ k
  have he := e.datum.isLocalFrameOn
  set ν := frameVolume e.datum.frame
  have hδR : δ < R := by
    by_contra h
    have h2 := h1 R (not_lt.1 h)
    rw [h0 R le_rfl] at h2
    exact zero_ne_one h2
  -- the cut-off function
  have hη' : ContDiff ℝ ∞ (deriv η) := hη.iterate_deriv 1
  have hd1 {s : ℝ} (hs : s ∉ Icc δ R) : deriv η s = 0 := deriv_cutoff_eq_zero h1 h0 hs
  have hd2 {s : ℝ} (hs : s ∉ Icc δ R) : deriv (deriv η) s = 0 := by
    have h2 : deriv η =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with r hr using hd1 hr
    rw [h2.deriv_eq, deriv_const]
  obtain ⟨K₁, hK₁⟩ := hη'.continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc fun _ hs => hd1 hs)
  obtain ⟨K₂, hK₂⟩ := (hη'.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc fun _ hs => hd2 hs)
  have hK₁0 : 0 ≤ K₁ := (norm_nonneg _).trans (hK₁ 0)
  have hK₂0 : 0 ≤ K₂ := (norm_nonneg _).trans (hK₂ 0)
  obtain ⟨C₁, hC₁, hW⟩ := e.datum.exists_curvature_le
  set ε₁ := ε / ((K₁ + 1) * (4 + C₁))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨C₂, hC₂, hF⟩ := e.datum.exists_abs_functional_sub_chernSimons_le hε₁
  set V := ν.real univ
  refine ⟨ε * (R - δ) + (K₁ * C₂ + K₂) * ((1 + V) * (R - δ) + B), fun v b hv hb hv' hB => ?_⟩
  -- functions of the time
  set F : ℝ → ℝ := fun s => e.datum.functional (e.slice v (e.sign * s))
  set L : ℝ → ℝ := fun s => chernSimonsDirac he e.datum.field ((e.slice v (e.sign * s)).1, 0)
  set X : ℝ → ℝ := fun s =>
    fieldInner e.datum.frame (spinorPart (e.slice v (e.sign * s))) (e.gradient v (e.sign * s))
  set N : ℝ → ℝ := fun s => ∫ y, ‖(e.slice v (e.sign * s)).2 y‖ ^ 2 ∂ν
  set G : ℝ → ℝ := fun s => fieldInner e.datum.frame (e.gradient v (e.sign * s))
    (e.gradient v (e.sign * s))
  have hF' : Integrable fun s => deriv η s * F s :=
    integrable_mul_of_notMem_Icc hη'.continuous (fun _ hs => hd1 hs) fun s hs =>
      (End.hasDerivAt_functional hδ hv hv' ⟨hs.1, hs.2.trans hb.le⟩).continuousAt
  have hL' : Integrable fun s => deriv η s * L s :=
    integrable_mul_of_notMem_Icc hη'.continuous (fun _ hs => hd1 hs) fun s hs =>
      (e.hasDerivAt_chernSimonsDirac hv (hδ.trans_le hs.1)).continuousAt
  obtain ⟨hX, hU, hXU⟩ := End.integral_spinor hδ hv hv' hη h1 h0 hb
  have hi1 : Integrable fun s => deriv η s * F s - deriv η s * L s := hF'.sub hL'
  have hi2 : Integrable fun s => 1 / 2 * (deriv η s * X s) := hX.const_mul _
  have hi3 : Integrable fun s => 1 / 2 * e.sign * (deriv (deriv η) s * (1 / 2 * N s)) :=
    hU.const_mul _
  have hi4 : Integrable fun s => deriv η s * F s - deriv η s * L s - 1 / 2 * (deriv η s * X s) :=
    hi1.sub hi2
  have h2 : (∫ s, deriv η s * F s) - ∫ s, deriv η s * L s =
      ∫ s in Icc δ R, (deriv η s * F s - deriv η s * L s - 1 / 2 * (deriv η s * X s) +
        1 / 2 * e.sign * (deriv (deriv η) s * (1 / 2 * N s))) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by rw [hd1 hs, hd2 hs]; ring,
      integral_add hi4 hi3, integral_sub hi1 hi2, integral_sub hF' hL', integral_const_mul,
      integral_const_mul, hXU]
    ring
  -- the densities
  have hD := continuous_energyDensity (S := S) (MetricBundle.isSmooth_prod.1 hv).1
  have hφ : Continuous fun x => ‖(v x).snd‖ := (MetricBundle.isSmooth_prod.1 hv).2.continuous_norm
  have hP : Integrable (fun x => η (τ x) * S.energyDensity (fun x => (v x).fst) x) T.volume :=
    ((hη.continuous.comp h.contMDiff.continuous).mul hD).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (h.isCompact_le R) fun x hx => by
        rw [Pi.mul_apply, Function.comp_apply, h0 _ (not_le.1 hx).le, zero_mul])
  have hm : MeasurableSet {x | τ x ≤ R} := (h.isCompact_le R).measurableSet
  have hQ : Integrable ({x | τ x ≤ R}.indicator fun x => ‖(v x).snd‖ ^ 4) T.volume :=
    (integrable_indicator_iff hm).2
      ((hφ.pow 4).continuousOn.integrableOn_compact (h.isCompact_le R))
  obtain ⟨hP1, hP2⟩ := e.setIntegral_target hP
  obtain ⟨hQ1, hQ2⟩ := e.setIntegral_target hQ
  set p : ℝ → ℝ := fun s => ∫ y, η (τ (e.map (e.sign * s, y))) *
    S.energyDensity (fun x => (v x).fst) (e.map (e.sign * s, y)) ∂ν
  set q : ℝ → ℝ := fun s => ∫ y, {x | τ x ≤ R}.indicator (fun x => ‖(v x).snd‖ ^ 4)
    (e.map (e.sign * s, y)) ∂ν
  have hG := End.continuous_gradient (e := e) hδ hv hη h1
  have hsub : Icc δ R ⊆ Ioi 0 := fun s hs => hδ.trans_le hs.1
  have h3 (s : ℝ) (hs : s ∈ Icc δ R) :
      ‖deriv η s * F s - deriv η s * L s - 1 / 2 * (deriv η s * X s) +
        1 / 2 * e.sign * (deriv (deriv η) s * (1 / 2 * N s))‖ ≤
      ε * (p s + (1 - η s) * G s) + ε + (K₁ * C₂ + K₂) * (1 + V + q s) := by
    have hss : e.sign * (e.sign * s) = s := by rw [← mul_assoc, e.sign_mul_self, one_mul]
    have hs0 : 0 < s := hsub hs
    have ht : e.sign * s ∈ e.times := (e.mem_times _).2 (by rwa [hss])
    have hz : IsSmoothField (e.slice v (e.sign * s)) :=
      Neck.isSmoothField_slice (N := e.toNeck) hv ht
    have hτ (y : e.datum.Slice) : τ (e.map (e.sign * s, y)) = s :=
      (h.apply_map k (e.sign * s, y) (e.source_map ▸ ⟨ht, trivial⟩)).trans hss
    -- the connection
    set W := ∫ y, ∑ i, starCurvature he e.datum.field (e.slice v (e.sign * s)).1 y i ^ 2 ∂ν
    have hp : p s = η s * ∫ y, S.energyDensity (fun x => (v x).fst) (e.map (e.sign * s, y)) ∂ν := by
      simp only [p, hτ, integral_const_mul]
    have hW1 := mul_le_mul_of_nonneg_left (integral_curvature_le e hv hs0) (hη0 s)
    have hW2 := mul_le_mul_of_nonneg_left (hW _ hz) (sub_nonneg.2 (hη1 s))
    have hG0 : 0 ≤ (1 - η s) * G s := mul_nonneg (sub_nonneg.2 (hη1 s)) (fieldInner_self_nonneg _ _)
    have hp0 : 0 ≤ p s := integral_nonneg fun y => mul_nonneg (hη0 _)
      (Finset.sum_nonneg fun i _ => by positivity)
    have hW3 : W ≤ (4 + C₁) * (p s + (1 - η s) * G s + 1) := by
      have h4 : (1 - η s) * (C₁ * (1 + G s)) ≤ C₁ + C₁ * ((1 - η s) * G s) := by
        nlinarith [mul_nonneg (hη0 s) hC₁]
      have h5 : W ≤ 4 * p s + (C₁ + C₁ * ((1 - η s) * G s)) := by
        rw [hp]
        linarith [hW2.trans h4]
      nlinarith [mul_nonneg hC₁ hp0]
    -- the spinor
    have hN : N s ≤ V + q s := by
      refine (integral_sq_le he hz.2.continuous).trans_eq (congrArg (V + ·)
        (integral_congr_ae (ae_of_all _ fun y => ?_)))
      have h4 : e.map (e.sign * s, y) ∈ {x | τ x ≤ R} := (hτ y).trans_le hs.2
      simp only [norm_slice, indicator_of_mem h4]
    have hN0 : 0 ≤ N s := integral_nonneg fun y => sq_nonneg _
    have h4 : |F s - L s - 1 / 2 * X s| ≤ ε₁ * W + C₂ * (1 + N s) := hF _ hz
    have h5 : K₁ * (ε₁ * W) ≤ ε * (p s + (1 - η s) * G s + 1) := by
      calc K₁ * (ε₁ * W) ≤ (K₁ + 1) * (ε₁ * ((4 + C₁) * (p s + (1 - η s) * G s + 1))) := by
            gcongr
            linarith
        _ = (K₁ + 1) * (4 + C₁) * ε₁ * (p s + (1 - η s) * G s + 1) := by ring
        _ = _ := by rw [mul_div_cancel₀ _ (by positivity)]
    have h6 : ‖deriv η s * (F s - L s - 1 / 2 * X s)‖ ≤ K₁ * (ε₁ * W + C₂ * (1 + N s)) := by
      rw [norm_mul]
      exact mul_le_mul (hK₁ s) h4 (norm_nonneg _) hK₁0
    have h7 : ‖1 / 2 * e.sign * (deriv (deriv η) s * (1 / 2 * N s))‖ ≤ K₂ * N s := by
      have h8 : ‖e.sign‖ = 1 := e.toMetricEnd.abs_sign
      have h9 : ‖1 / 2 * e.sign * (deriv (deriv η) s * (1 / 2 * N s))‖ =
          1 / 4 * (‖deriv (deriv η) s‖ * N s) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, h8, Real.norm_of_nonneg hN0,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ring
      rw [h9]
      linarith [mul_le_mul_of_nonneg_right (hK₂ s) hN0, mul_nonneg hK₂0 hN0]
    have h8 : (K₁ * C₂ + K₂) * (1 + N s) ≤ (K₁ * C₂ + K₂) * (1 + V + q s) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine ((congrArg norm (by ring)).trans_le
      ((norm_add_le _ _).trans (add_le_add h6 h7))).trans ?_
    linarith
  have h4 : ∫ s in Icc δ R, p s ≤
      ∫ x in e.map.target, η (τ x) * S.energyDensity (fun x => (v x).fst) x ∂T.volume := by
    rw [← hP2]
    exact setIntegral_mono_set hP1 (ae_of_all _ fun s => integral_nonneg fun y =>
      mul_nonneg (hη0 _) (Finset.sum_nonneg fun i _ => by positivity)) hsub.eventuallyLE
  have h5 : ∫ s in Icc δ R, q s ≤ B := by
    refine (setIntegral_mono_set hQ1 (ae_of_all _ fun s => integral_nonneg fun y =>
      indicator_nonneg (fun x _ => by positivity) _) hsub.eventuallyLE).trans ?_
    rw [hQ2]
    refine (setIntegral_le_integral hQ (ae_of_all _ fun x =>
      indicator_nonneg (fun x _ => by positivity) _)).trans ?_
    rwa [integral_indicator hm]
  have h6 : ∫ s in Icc δ R, (1 - η s) * G s ≤ ∫ s in 0..b, (1 - η s) * G s := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set hG.integrableOn_Ioc (ae_of_all _ fun s => mul_nonneg
      (sub_nonneg.2 (hη1 s)) (fieldInner_self_nonneg _ _)) (LE.le.eventuallyLE fun s hs =>
        ⟨hδ.trans_le hs.1, hs.2.trans hb.le⟩)
  have hi5 : IntegrableOn p (Icc δ R) := hP1.mono_set hsub
  have hi6 : IntegrableOn (fun s => (1 - η s) * G s) (Icc δ R) := hG.integrableOn_Icc
  have hi7 : IntegrableOn q (Icc δ R) := hQ1.mono_set hsub
  have hc (c : ℝ) : IntegrableOn (fun _ => c) (Icc δ R) := continuous_const.integrableOn_Icc
  have hi8 : IntegrableOn (fun s => ε * (p s + (1 - η s) * G s)) (Icc δ R) :=
    (hi5.add hi6).const_mul _
  have hi9 : IntegrableOn (fun s => (K₁ * C₂ + K₂) * (1 + V + q s)) (Icc δ R) :=
    ((hc _).add hi7).const_mul _
  have hi10 : IntegrableOn (fun s => ε * (p s + (1 - η s) * G s) + ε) (Icc δ R) := hi8.add (hc _)
  rw [h2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi10.add hi9)
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ h3))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi10 hi9, integral_add hi8 (hc _), integral_const_mul, integral_const_mul,
    integral_add hi5 hi6, integral_add (hc _) hi7, setIntegral_const, setIntegral_const,
    Real.volume_real_Icc_of_le hδR.le, smul_eq_mul, smul_eq_mul]
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h4 h6) hε.le
  have h8 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ K₁ * C₂ + K₂ by positivity)
  linarith

end Bound

end FurtherProofs.MonopoleKnot.SpincBundle
