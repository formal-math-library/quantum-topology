/-
The flux of a one-form without divergence through the slices of cylindrical ends.
-/
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SlicePairing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.WeightedDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TrivialEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.TorusEnds

/-!
# The flux through slices

The flux of a one-form without divergence through the slices of a cylindrical end is constant, and
the sum of the fluxes through all ends is zero.  A square integrable form has no flux.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.End.flux_eq_zero`: the flux of a square integrable
  form.
* `FurtherProofs.InstantonKnot.IsEndSystem.extDeriv_slice`: the exterior derivative of the
  restriction to a slice.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_flux`: the flux is constant.
* `FurtherProofs.InstantonKnot.IsEndSystem.sum_flux_eq_integral_divergence`: the sum over the ends
  and the divergence.
* `FurtherProofs.InstantonKnot.IsEndSystem.sum_flux_eq_zero`: the sum over the ends.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

namespace MetricFrame.End

/-- The restriction of a form to a slice and its component in the direction of the line. -/
theorem norm_sliceForm_sq (e : T.End J) (a : M → PiLp 2 fun _ : Fin (n + 1) => ℝ) (t : ℝ)
    (y : e.Slice) : a (e.map (t, y)) 0 ^ 2 + ‖e.sliceForm a t y‖ ^ 2 = ‖a (e.map (t, y))‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, sliceForm]

/-- The gradient of the restriction of a function. -/
theorem gradient_slice (e : T.End J) {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ) f) {t : ℝ}
    (ht : 0 < e.sign * t) : (trivial e.frame ℝ).gradient (fun y => f (e.map (t, y))) =
      e.sliceForm ((trivial T ℝ).gradient f) t := by
  funext y
  ext j
  have hp := (e.mem_source_map (t, y)).2 ht
  have h := e.isIdentification.frameDeriv_comp hp j.succ (hf _)
  rw [gradient_apply, deriv_trivial, sliceForm, gradient_apply, deriv_trivial, ← h]
  exact (frameDeriv_cylinderFrame_succ ((hf _).comp _
    ((e.isIdentification.contMDiffAt hp).mdifferentiableAt (by simp))) j).symm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {e : T.End J}
  {a : M → PiLp 2 fun _ : Fin (n + 1) => ℝ} (ha : (trivial T ℝ).forms.IsSmooth a)
include ha

theorem isSmoothAt_comp {p : ℝ × e.Slice} (hp : 0 < e.sign * p.1) :
    (trivial e.frame ℝ).cylinder.forms.IsSmoothAt (a ∘ e.map) p :=
  ((e.isIdentification_trivial ℝ).forms.contMDiffAt_read_comp_iff ((e.mem_source_map _).2 hp)
    (T.mem_source_index _) (e.frame.cylinder.mem_source_index _)).2 (ha.isSmoothAt _)

variable [J.Boundaryless]

/-- The component of a smooth form in the direction of the line is smooth. -/
theorem contMDiffAt_zero {p : ℝ × e.Slice} (hp : 0 < e.sign * p.1) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ (fun q => a (e.map q) 0) p :=
  (WithLp.fstL 2 ℝ ℝ (PiLp 2 fun _ : Fin n => ℝ)).contMDiff.contMDiffAt.comp _
    ((trivial e.frame ℝ).isParallel_consForm.symm.isSmoothAt (isSmoothAt_comp ha hp))

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {c : ℝ}

/-- **A form which is square integrable on an end has no flux.** -/
theorem flux_eq_zero {b : M → PiLp 2 fun _ : Fin (n + 1) => ℝ} (hb : MemLp b 2 T.volume)
    (hab : ∀ p ∈ e.map.source, ‖a (e.map p)‖ ≤ ‖b (e.map p)‖)
    (hc : ∀ t, 0 < e.sign * t → ∫ y, a (e.map (t, y)) 0 ∂e.frame.volume = c) : c = 0 := by
  set U : Set ℝ := {t | 0 < e.sign * t}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  set v := e.frame.volume.real univ
  have hv : 0 ≤ v := measureReal_nonneg
  have h1 : Integrable (fun p => ‖e.pull b p‖ ^ 2)
      ((MeasureTheory.volume : Measure ℝ).prod e.frame.volume) := by
    rw [← MetricFrame.volume_cylinder]
    exact (e.isIdentification.memLp_indicator_comp hb).integrable_norm_pow two_ne_zero
  have h2 : ∀ᵐ t, t ∈ U → c ^ 2 ≤ (v + 1) * ∫ y, ‖e.pull b (t, y)‖ ^ 2 ∂e.frame.volume := by
    filter_upwards [h1.prod_right_ae] with t hi ht
    have hg : Continuous fun y => a (e.map (t, y)) 0 := continuous_iff_continuousAt.2 fun y =>
      (contMDiffAt_zero (p := (t, y)) ha ht).continuousAt.comp (by fun_prop)
    have hg1 := hg.integrable_of_hasCompactSupport (μ := e.frame.volume) (.of_compactSpace _)
    have hg2 : Integrable (fun y => a (e.map (t, y)) 0 ^ 2) e.frame.volume :=
      (hg.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h3 : ∫ y, a (e.map (t, y)) 0 ^ 2 ∂e.frame.volume ≤
        ∫ y, ‖e.pull b (t, y)‖ ^ 2 ∂e.frame.volume := by
      refine integral_mono hg2 hi fun y => ?_
      have hp := (e.mem_source_map (t, y)).2 ht
      rw [pull_apply _ hp, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((PiLp.norm_apply_le _ 0).trans (hab _ hp)) 2
    set s := c / (v + 1)
    have h4 := integral_mono (hg1.const_mul (2 * s)) ((integrable_const (s ^ 2)).add hg2) fun y =>
      two_mul_le_add_sq s (a (e.map (t, y)) 0)
    rw [integral_const_mul, hc t ht, integral_add' (integrable_const _) hg2, integral_const,
      smul_eq_mul] at h4
    have h6 : c = s * (v + 1) := by
      simp only [s]
      field_simp
    nlinarith [sq_nonneg s]
  have h3 : IntegrableOn (fun _ => c ^ 2) U MeasureTheory.volume :=
    (h1.integral_prod_left.const_mul (v + 1)).integrableOn.mono' aestronglyMeasurable_const
      ((ae_restrict_iff' hU.measurableSet).2 (h2.mono fun t h ht =>
        (Real.norm_of_nonneg (sq_nonneg c)).trans_le (h ht)))
  have h4 : MeasureTheory.volume U = ⊤ := by
    obtain h | h := mul_self_eq_one_iff.1 e.sign_mul_self
    · exact (congrArg _ (by ext; simp [U, h])).trans (Real.volume_Ioi (a := 0))
    · exact (congrArg _ (by ext; simp [U, h])).trans (Real.volume_Iio (a := 0))
  simpa [h4] using (integrableOn_const_iff (by simp)).1 h3

end MetricFrame.End

namespace IsEndSystem

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [J.Boundaryless] {κ : Type*} {τ : M → ℝ}
  {Φ : κ → T.End J} (h : IsEndSystem τ Φ) {a : M → PiLp 2 fun _ : Fin (n + 1) => ℝ}
  (ha : (trivial T ℝ).forms.IsSmooth a)
include h ha

section Slice

variable {k : κ} {t : ℝ} (ht : 0 < (Φ k).sign * t)
include ht

/-- The restriction of a smooth form is smooth. -/
theorem isSmooth_slice : (trivial (Φ k).frame ℝ).forms.IsSmooth ((Φ k).sliceForm a t) :=
  (h.isSmooth_sliceForm ((Φ k).isIdentification_trivial ℝ).forms ha ht).1

/-- **The exterior derivative of the restriction.** -/
theorem extDeriv_slice (i j : Fin n) (y : (Φ k).Slice) :
    (trivial (Φ k).frame ℝ).extDeriv ((Φ k).sliceForm a t) i j y =
      (trivial T ℝ).extDeriv a i.succ j.succ ((Φ k).map (t, y)) := by
  have h1 := (h.isSmooth_sliceForm ((Φ k).isIdentification_trivial ℝ).forms ha ht).2
  rw [MetricBundle.extDeriv, h1, h1, MetricBundle.extDeriv]

end Slice

variable [MeasurableSpace E'] [BorelSpace E']

/-- **The flux of a form without divergence is constant.** -/
theorem exists_flux (h0 : ∀ x, (trivial T ℝ).divergence a x = 0) (k : κ) :
    ∃ c, ∀ t, 0 < (Φ k).sign * t → ∫ y, a ((Φ k).map (t, y)) 0 ∂(Φ k).frame.volume = c := by
  set e := Φ k
  set U : Set ℝ := {t | 0 < e.sign * t}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hs : IsPreconnected U :=
    (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul e.sign) 0).isPreconnected
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ (fun q => a (e.map q) 0)
      (U ×ˢ (univ : Set e.Slice)) := fun q hq => (e.contMDiffAt_zero ha hq.1).contMDiffWithinAt
  have h1 {t : ℝ} (ht : t ∈ U) (y : e.Slice) : deriv (fun t => a (e.map (t, y)) 0) t =
      -(trivial e.frame ℝ).divergence (e.sliceForm a t) y := by
    have h2 := (e.isIdentification_trivial ℝ).divergence_comp ((e.mem_source_map (t, y)).2 ht)
      (ha.isDiffAt _)
    rw [h0, divergence_cylinder (e.isSmoothAt_comp (p := (t, y)) ha ht).isDiffAt] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have h2 {t : ℝ} (ht : t ∈ U) :
      HasDerivAt (fun t => ∫ y, a (e.map (t, y)) 0 ∂e.frame.volume) 0 t := by
    have h3 := ParametricManifoldIntegral.hasFDerivAt_integral (μ := e.frame.volume)
      (w := fun _ => 1) hU continuous_const hf ht
    have h4 := ParametricManifoldIntegral.fderiv_integral_apply (μ := e.frame.volume)
      (w := fun _ => 1) hU continuous_const hf ht 1
    have h5 : ∫ y, (trivial e.frame ℝ).divergence (e.sliceForm a t) y ∂e.frame.volume = 0 :=
      (integral_divergence_trivial (h.isSmooth_slice ha ht) (.of_compactSpace _)).2
    simp only [one_smul] at h3 h4
    simp only [fderiv_apply_one_eq_deriv, h1 ht, integral_neg, h5, neg_zero] at h4
    exact h4 ▸ h3.differentiableAt.hasDerivAt
  obtain ⟨t₀, ht₀⟩ : U.Nonempty := ⟨e.sign, by simp [U, e.sign_mul_self]⟩
  exact ⟨_, fun t ht => hU.is_const_of_deriv_eq_zero hs (fun s hs =>
    (h2 hs).differentiableAt.differentiableWithinAt) (fun s hs => (h2 hs).deriv) ht ht₀⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype κ]

open PropertyP in
/-- **The fluxes of a form through the ends.**  If the divergence vanishes far out, their sum is its
integral. -/
theorem sum_flux_eq_integral_divergence {R : ℝ}
    (h0 : ∀ x, R < τ x → (trivial T ℝ).divergence a x = 0) {c : κ → ℝ}
    (hc : ∀ k t, max 0 R < (Φ k).sign * t →
      ∫ y, a ((Φ k).map (t, y)) 0 ∂(Φ k).frame.volume = c k) :
    ∑ k, (Φ k).sign * c k = ∫ x, (trivial T ℝ).divergence a x ∂T.volume := by
  set r := max 0 R + 1
  have hr : 0 < r := by positivity
  set φ : M → ℝ := fun x => stepCutoff r (τ x)
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := (contDiff_stepCutoff r).contMDiff.comp h.contMDiff
  have hφ' : (trivial T ℝ).IsSmooth φ := isSmooth_trivial.2 hφ
  have hφc : HasCompactSupport φ := HasCompactSupport.intro (h.isCompact_le (r + 1)) fun x hx =>
    stepCutoff_eq_zero (le_of_lt (not_le.1 hx))
  have i1 : Integrable (fun x => ⟪(trivial T ℝ).gradient φ x, a x⟫) T.volume :=
    ((isSmooth_gradient hφ').contMDiff_inner ha).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hφc fun x hx => by
        rw [gradient_eq_zero_of_notMem_tsupport hx, inner_zero_left])
  have h1 := (trivial T ℝ).integral_inner_divergence hφ' ha (.inl hφc)
  have h1' (x : M) :
      ⟪φ x, (trivial T ℝ).divergence a x⟫ = (trivial T ℝ).divergence a x := by
    rcases le_or_gt (τ x) R with hx | hx
    · rw [show φ x = 1 from stepCutoff_eq_one (by linarith [le_max_right 0 R])]
      exact mul_one _
    · rw [h0 x hx, inner_zero_right]
  simp only [h1'] at h1
  have h2 (x : M) (hx : τ x ≤ 0) : ⟪(trivial T ℝ).gradient φ x, a x⟫ = 0 := by
    have h3 : (trivial T ℝ).gradient φ x = 0 := by
      ext i
      rw [gradient_apply, deriv_trivial, frameDeriv_comp_real
        ((contDiff_stepCutoff r).differentiable (by simp) _)
        (h.contMDiff.mdifferentiable (by simp) x),
        deriv_stepCutoff_eq_zero fun h => by linarith [h.1], zero_mul]
      rfl
    rw [h3, inner_zero_left]
  rw [h.integral_eq_sum i1 h2, ← Finset.sum_neg_distrib] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  have i2 : Integrable ((Φ k).pull fun x => ⟪(trivial T ℝ).gradient φ x, a x⟫)
      ((MeasureTheory.volume : Measure ℝ).prod (Φ k).frame.volume) := by
    rw [← MetricFrame.volume_cylinder, ← memLp_one_iff_integrable]
    exact (Φ k).isIdentification.memLp_indicator_comp (memLp_one_iff_integrable.2 i1)
  have h3 (t : ℝ) : ∫ y, (Φ k).pull (fun x => ⟪(trivial T ℝ).gradient φ x, a x⟫) (t, y)
      ∂(Φ k).frame.volume = (Ioi 0).indicator (_root_.deriv (stepCutoff r)) ((Φ k).sign * t) *
        ((Φ k).sign * c k) := by
    by_cases ht : 0 < (Φ k).sign * t
    · have hp (y : (Φ k).Slice) : (t, y) ∈ (Φ k).map.source := ((Φ k).mem_source_map _).2 ht
      have h4 (y : (Φ k).Slice) : (trivial T ℝ).gradient φ ((Φ k).map (t, y)) =
          EuclideanSpace.single 0 (_root_.deriv (stepCutoff r) ((Φ k).sign * t) * (Φ k).sign) := by
        refine (Φ k).gradient_map (f := fun t => stepCutoff r ((Φ k).sign * t))
          (fun p hp => congrArg (stepCutoff r) (h.apply_map k p hp)) (hp y)
          (hφ.mdifferentiableAt (by simp)) ?_
        exact (((contDiff_stepCutoff r).differentiable (by simp) _).hasDerivAt.comp t
          ((hasDerivAt_id t).const_mul (Φ k).sign)).congr_deriv (by simp)
      simp only [MetricFrame.End.pull_apply _ (hp _), h4, EuclideanSpace.inner_single_left,
        conj_trivial, integral_const_mul, indicator_of_mem (mem_Ioi.2 ht), mul_assoc]
      rcases le_or_gt ((Φ k).sign * t) (max 0 R) with hR | hR
      · rw [deriv_stepCutoff_eq_zero fun h => by linarith [h.1], zero_mul, zero_mul]
      · rw [hc k t hR]
    · have hp (y : (Φ k).Slice) : (t, y) ∉ (Φ k).map.source :=
        fun h => ht (((Φ k).mem_source_map _).1 h)
      simp [MetricFrame.End.pull, hp, ht]
  rw [integral_prod _ i2]
  simp only [h3]
  rw [integral_mul_const, Measure.integral_comp_mul_left, integral_indicator measurableSet_Ioi,
    setIntegral_deriv_stepCutoff hr.le, abs_inv, (Φ k).abs_sign]
  simp

/-- **The fluxes of a form without divergence** through all ends cancel. -/
theorem sum_flux_eq_zero (h0 : ∀ x, (trivial T ℝ).divergence a x = 0) {c : κ → ℝ}
    (hc : ∀ k t, 0 < (Φ k).sign * t → ∫ y, a ((Φ k).map (t, y)) 0 ∂(Φ k).frame.volume = c k) :
    ∑ k, (Φ k).sign * c k = 0 := by
  rw [h.sum_flux_eq_integral_divergence (R := 0) ha (fun x _ => h0 x) fun k t ht =>
    hc k t ((le_max_left _ _).trans_lt ht)]
  simp [h0]

end IsEndSystem

end FurtherProofs.InstantonKnot
