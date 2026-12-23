/-
Unique continuation for gradient lines of the perturbed Chern-Simons function over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SliceEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LimitTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LineSolution
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.StripGain
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Symmetries

/-!
# Unique continuation for gradient lines

Two gradient lines of the perturbed Chern-Simons function over an interval which agree at one time
are equal, and the same holds for solutions of the adjoint of the linearised equation.  So gradient
lines through critical points are constant, and so are those of finite energy which meet an orbit of
the gauge group twice.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.eq_zero_of_hasDerivAt_curl`
* `FurtherProofs.Orbifold.QuaternionBundle.IsConnectionPath.eqOn_of_hasDerivAt`
* `FurtherProofs.Orbifold.SliceTerm.IsFlowLine.eqOn_of_eq`
* `FurtherProofs.Orbifold.SliceTerm.IsFlowLine.eq_of_eq`
* `FurtherProofs.Orbifold.SliceTerm.eqOn_zero_of_adjoint`
* `FurtherProofs.Orbifold.SliceTerm.IsFlowLine.eq_const`
* `FurtherProofs.Orbifold.SliceTerm.IsFlowLine.eq_of_periodic`
* `FurtherProofs.Orbifold.SliceTerm.IsFlowLine.eq_of_gaugeTransform_eq`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Filter Manifold MeasureTheory WithLp
open FurtherProofs.InstantonKnot (pathForm eq_zero_of_norm_add_le hasDerivAt_inner_symmetric)

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

open QuaternionBundle (formBracket norm_formBracket_le)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F} {A B w : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {φ : ℝ → ℝ} {s : Set ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [T2Space N] in
/-- The curvatures of two connections differ by the curl of the difference and terms of order
zero. -/
private theorem curvature_sub_curvature {a b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnection a) (hb : F.IsConnection b) (y : N) (i : Fin 3) :
    F.curvature a (i + 1) (i + 2) y - F.curvature b (i + 1) (i + 2) y =
      F.extDeriv (a - b) (i + 1) (i + 2) y +
        formBracket ((2⁻¹ : ℝ) • (a y + b y)) (a y - b y) i := by
  have h1 (i : Fin 3) : F.forms.deriv i (a - b) y = F.forms.deriv i a y - F.forms.deriv i b y :=
    MetricBundle.deriv_sub (ha.1.isDiffAt y) (hb.1.isDiffAt y)
  rw [QuaternionBundle.curvature_eq (ha.1.isDiffAt y), QuaternionBundle.curvature_eq
    (hb.1.isDiffAt y), MetricBundle.extDeriv, MetricBundle.extDeriv, MetricBundle.extDeriv, h1, h1]
  simp only [formBracket, Ring.lie_def, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
    smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  module

/-- **Unique continuation for paths of one-forms**: a path over an interval which moves by a
multiple of its curl, up to terms that the path bounds, is zero if it is zero at one time. -/
theorem _root_.FurtherProofs.Orbifold.QuaternionBundle.eq_zero_of_hasDerivAt_curl
    (hs : s.OrdConnected) (hw : F.forms.cylinder.IsSmooth fun p => w p.1 p.2) (c : ℝ)
    (h : ∀ t ∈ s, ∃ K : ℝ≥0, ∀ᶠ r in 𝓝 t, r ∈ s → ∃ v : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ],
      (∀ y, HasDerivAt (fun s => w s y) (v y - c • F.curl (w r) y) r) ∧
        eLpNorm v 2 T.volume ≤ K * eLpNorm (w r) 2 T.volume)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (h0 : w t₀ = 0) (ht : t ∈ s) : w t = 0 := by
  classical
  have h1 (t : ℝ) := hw.hasDerivAt_path t
  have h2 (t : ℝ) : ContinuousAt (fun s => F.curlOperator (hw.path s)) t := by
    convert ((MetricBundle.isSmooth_curl_slice hw).hasDerivAt_path t).continuousAt using 2 with s
    exact DFunLike.ext _ _ fun x => F.curlOperator_apply _ x
  have h3 := eq_zero_of_norm_add_le hs (u := hw.path)
    (u' := s.piecewise (fun t => hw.cylinder_deriv_zero.path t)
      fun t => -(c • F.curlOperator (hw.path t)))
    (w := fun t => c • F.curlOperator (hw.path t)) (fun t ht => by
      rw [piecewise_eq_of_mem _ _ _ ht]
      exact (h1 t).norm_sq)
    (fun t ht => by
      rw [piecewise_eq_of_mem _ _ _ ht]
      simpa only [inner_smul_right, mul_left_comm] using
        (hasDerivAt_inner_symmetric F.isSymmetric_curlOperator (h1 t) (h2 t)).const_mul c)
    (fun t ht => ?_) ht₀ (DFunLike.ext _ _ fun x => congrFun h0 x) ht
  · exact funext fun x => congrArg (fun v : SmoothSection F.forms => v x) h3
  obtain ⟨K, hK⟩ := h t ht
  refine ⟨K, hK.mono fun r hr => ?_⟩
  by_cases hrs : r ∈ s
  · rw [piecewise_eq_of_mem _ _ _ hrs]
    obtain ⟨v, hv, hvK⟩ := hr hrs
    have h4 : (hw.cylinder_deriv_zero.path r + c • F.curlOperator (hw.path r) :
        SmoothSection F.forms) = v := funext fun y => by
      have h5 := (MetricBundle.hasDerivAt_cylinder (hw.isDiffAt (r, y))).unique (hv y)
      have h6 := F.curlOperator_apply (hw.path r) y
      exact (congrArg₂ (fun a b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a + c • b) h5 h6).trans
        (sub_add_cancel _ _)
    have h5 : eLpNorm (w r) 2 T.volume = eLpNorm (hw.path r) 2 T.volume := rfl
    rw [← h4, h5, SmoothSection.eLpNorm_eq, SmoothSection.eLpNorm_eq] at hvK
    have h6 := ENNReal.toReal_mono (by finiteness) hvK
    rwa [toReal_enorm, ENNReal.toReal_mul, toReal_enorm] at h6
  · rw [piecewise_eq_of_notMem _ _ _ hrs, neg_add_cancel, norm_zero]
    positivity

/-- **Unique continuation for paths of connections** over an interval, which move by their curvature
and by terms whose difference they bound. -/
theorem _root_.FurtherProofs.Orbifold.QuaternionBundle.IsConnectionPath.eqOn_of_hasDerivAt
    (hs : s.OrdConnected) (hA : F.IsConnectionPath A) (hB : F.IsConnectionPath B)
    {p q : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA' : ∀ t ∈ s, ∀ y, HasDerivAt (fun r => A r y)
      (-toLp 2 fun i => F.curvature (A t) (i + 1) (i + 2) y + p t y i) t)
    (hB' : ∀ t ∈ s, ∀ y, HasDerivAt (fun r => B r y)
      (-toLp 2 fun i => F.curvature (B t) (i + 1) (i + 2) y + q t y i) t)
    (hpq : ∀ t ∈ s, ∃ C : ℝ≥0, ∀ᶠ r in 𝓝 t, r ∈ s →
      eLpNorm (p r - q r) 2 T.volume ≤ C * eLpNorm (A r - B r) 2 T.volume)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (h : A t₀ = B t₀) : EqOn A B s := by
  have key {A p : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnectionPath A) {r : ℝ}
      (h : ∀ y, HasDerivAt (fun r => A r y)
        (-toLp 2 fun i => F.curvature (A r) (i + 1) (i + 2) y + p r y i) r) :
      StronglyMeasurable (p r) := by
    have h1 : p r = fun y => -(F.forms.cylinder.deriv 0 (fun p => A p.1 p.2) (r, y) +
        (0 : SliceTerm F).gradient (A r) y) := funext fun y => PiLp.ext fun i => by
      have h2 : (0 : SliceTerm F).gradient (A r) y i = F.curvature (A r) (i + 1) (i + 2) y :=
        add_zero _
      rw [(MetricBundle.hasDerivAt_cylinder (hA.isSmooth.isDiffAt (r, y))).unique (h y)]
      simp [h2]
    rw [h1]
    exact ((hA.isSmooth.cylinder_deriv_zero.slice r).add
      ((0 : SliceTerm F).isConnection_gradient (hA.isConnection r)).1).neg.stronglyMeasurable
  intro t ht
  refine sub_eq_zero.1 (F.eq_zero_of_hasDerivAt_curl (w := fun t => A t - B t) hs
    (hA.isSmooth.sub hB.isSmooth) 1 (fun t ht => ?_) ht₀ (sub_eq_zero.2 h) ht)
  obtain ⟨K, hK⟩ := hA.exists_eventually_norm_le t
  obtain ⟨K', hK'⟩ := hB.exists_eventually_norm_le t
  obtain ⟨C, hC⟩ := hpq t ht
  refine ⟨7 * (K + K') + C, ?_⟩
  filter_upwards [hK, hK', hC] with r hK hK' hC hr
  have hAr := hA.isConnection r
  have hBr := hB.isConnection r
  refine ⟨-(fun y => formBracket ((2⁻¹ : ℝ) • (A r y + B r y)) (A r y - B r y)) - (p r - q r),
    fun y => ?_, ?_⟩
  · refine ((hA' r hr y).sub (hB' r hr y)).congr_deriv (PiLp.ext fun i => ?_)
    have h7 := curvature_sub_curvature hAr hBr y i
    rw [sub_eq_iff_eq_add] at h7
    simp only [PiLp.sub_apply, PiLp.neg_apply, Pi.sub_apply, Pi.neg_apply, h7, one_smul,
      MetricBundle.curl_apply]
    abel
  · have h6 : Continuous fun p : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) × PiLp 2 fun _ : Fin 3 => ℍ[ℝ] =>
        formBracket ((2⁻¹ : ℝ) • (p.1 + p.2)) (p.1 - p.2) := by
      simp only [formBracket, Ring.lie_def]
      fun_prop
    have h7 := h6.comp_stronglyMeasurable
      (hAr.1.stronglyMeasurable.prodMk hBr.1.stronglyMeasurable)
    rw [ENNReal.coe_add, add_mul]
    refine (eLpNorm_sub_le h7.neg.aestronglyMeasurable
      ((key hA (hA' r hr)).sub (key hB (hB' r hr))).aestronglyMeasurable one_le_two).trans
      (add_le_add ?_ (hC hr))
    rw [eLpNorm_neg]
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun y => ?_) 2
    have h9 : ‖(2⁻¹ : ℝ) • (A r y + B r y)‖ ≤ K + K' := by
      rw [norm_smul, norm_inv, Real.norm_two]
      linarith [norm_add_le (A r y) (B r y), hK y, hK' y, norm_nonneg (A r y + B r y)]
    refine NNReal.coe_le_coe.1 ((norm_formBracket_le _ _).trans ?_)
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h9 (norm_nonneg _)) (by norm_num)

/-- **Unique continuation for gradient lines** over an interval. -/
theorem IsFlowLine.eqOn_of_eq (hs : s.OrdConnected) (hA : S.IsFlowLine s A)
    (hB : S.IsFlowLine s B) {t₀ : ℝ} (ht₀ : t₀ ∈ s) (h : A t₀ = B t₀) : EqOn A B s :=
  hA.isConnectionPath.eqOn_of_hasDerivAt hs hB.isConnectionPath hA.hasDerivAt hB.hasDerivAt
    (fun _ _ => ⟨S.majorant.bound, .of_forall fun r _ => S.eLpNorm_toFun_sub_le
      (hA.isConnectionPath.isConnection r) (hB.isConnectionPath.isConnection r)⟩) ht₀ h

/-- **Unique continuation for gradient lines.** -/
theorem IsFlowLine.eq_of_eq (hA : S.IsFlowLine univ A) (hB : S.IsFlowLine univ B) {t₀ : ℝ}
    (h : A t₀ = B t₀) : A = B :=
  funext fun t => hA.eqOn_of_eq ordConnected_univ hB (mem_univ t₀) h (mem_univ t)

/-- **Unique continuation for the adjoint equation**: solutions over an interval which vanish at one
time are zero. -/
theorem eqOn_zero_of_adjoint (hs : s.OrdConnected) (hA : F.IsConnectionPath A)
    (hw : F.IsConnectionPath w) {K : ℝ} (hφ : ∀ t ∈ s, |φ t| ≤ K) (hd : ∀ t ∈ s, ∀ x,
      HasDerivAt (fun s => w s x) (WithLp.toLp 2 fun i =>
        F.covExtDeriv (A t) (w t) (i + 1) (i + 2) x + φ t • S.deriv (A t) (w t) x i) t) {t₀ : ℝ}
    (ht₀ : t₀ ∈ s) (h : w t₀ = 0) : ∀ t ∈ s, w t = 0 := by
  intro t ht
  refine F.eq_zero_of_hasDerivAt_curl hs hw.isSmooth (-1) (fun t _ => ?_) ht₀ h ht
  obtain ⟨L, hL⟩ := hA.exists_eventually_norm_le t
  refine ⟨7 * L + K.toNNReal * S.majorant.bound, ?_⟩
  filter_upwards [hL] with r hL hr
  have hAr := hA.isConnection r
  have hwr := hw.isConnection r
  refine ⟨(fun y => formBracket (A r y) (w r y)) + φ r • S.deriv (A r) (w r), fun y => ?_, ?_⟩
  · refine (hd r hr y).congr_deriv (PiLp.ext fun i => ?_)
    simp only [QuaternionBundle.covExtDeriv, formBracket, PiLp.sub_apply, PiLp.smul_apply,
      Pi.add_apply, Pi.smul_apply, PiLp.add_apply, MetricBundle.curl_apply]
    module
  · have h1 : Continuous fun p : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) × PiLp 2 fun _ : Fin 3 => ℍ[ℝ] =>
        formBracket p.1 p.2 := by
      simp only [formBracket, Ring.lie_def]
      fun_prop
    have h2 := h1.comp_stronglyMeasurable
      (hAr.1.stronglyMeasurable.prodMk hwr.1.stronglyMeasurable)
    have h3 := (S.isConnection_deriv hAr hwr).1.stronglyMeasurable
    rw [ENNReal.coe_add, add_mul]
    refine (eLpNorm_add_le h2.aestronglyMeasurable (h3.const_smul (φ r)).aestronglyMeasurable
      one_le_two).trans (add_le_add ?_ ?_)
    · refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun y => ?_) 2
      refine NNReal.coe_le_coe.1 ((norm_formBracket_le _ _).trans ?_)
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hL y) (norm_nonneg _))
        (by norm_num)
    · have h4 : ‖φ r‖ₑ ≤ K.toNNReal :=
        enorm_le_coe.2 (NNReal.coe_le_coe.1 ((hφ r hr).trans (Real.le_coe_toNNReal K)))
      rw [eLpNorm_const_smul, ENNReal.coe_mul, mul_assoc]
      refine mul_le_mul' h4 ((eLpNorm_mono_enorm fun x => S.enorm_deriv_le x hAr hwr).trans
        ((S.majorant.eLpNorm_le hwr.1.stronglyMeasurable.enorm one_le_two).trans_eq ?_))
      rw [eLpNorm_enorm]

/-- Gradient lines through a critical connection are constant. -/
theorem IsFlowLine.eq_const (hA : S.IsFlowLine univ A) {t₀ : ℝ} (h : S.IsCritical (A t₀)) (t : ℝ) :
    A t = A t₀ := by
  have h1 : S.IsFlowLine univ fun _ => A t₀ := ⟨h.1.path, fun t _ x => by
    rw [(S.isCritical_iff.1 h).2, neg_zero]
    exact hasDerivAt_const t _⟩
  exact congrFun (hA.eq_of_eq h1 (t₀ := t₀) rfl) t

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [T2Space N] in
/-- The velocity of the transform of a path of connections. -/
theorem _root_.FurtherProofs.Orbifold.QuaternionBundle.IsConnectionPath.hasDerivAt_gaugeTransform
    (hA : F.IsConnectionPath A) {u : N → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) {t : ℝ} {y : N}
    {v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hv : HasDerivAt (fun s => A s y)
      (-toLp 2 fun i => F.curvature (A t) (i + 1) (i + 2) y + v i) t) :
    HasDerivAt (fun s => F.gaugeTransform u (A s) y) (-toLp 2 fun i =>
      F.curvature (F.gaugeTransform u (A t)) (i + 1) (i + 2) y + (u y)⁻¹ * v i * u y) t := by
  have h (i : Fin 3) := (((((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) i).hasFDerivAt
    |>.comp_hasDerivAt t hv).const_mul (u y)⁻¹).mul_const (u y)).add_const
      ((u y)⁻¹ * F.deriv i u y))
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℍ[ℝ]).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 h)).congr_deriv (PiLp.ext fun i => ?_)
  have h1 := QuaternionBundle.curvature_gaugeTransform ((hA.isConnection t).1.isDiffAt y)
    (hu.1.isSmoothAt y) (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu y) (i + 1) (i + 2)
  simp [h1, mul_add, add_mul]

omit [CompactSpace N] [T2Space N] in
/-- Gauge transformations of the slice carry gradient lines to gradient lines. -/
theorem IsFlowLine.gaugeTransform {s : Set ℝ} (hA : S.IsFlowLine s A) {u : N → ℍ[ℝ]}
    (hu : u ∈ F.gaugeGroup) : S.IsFlowLine s fun t => F.gaugeTransform u (A t) := by
  refine ⟨hA.isConnectionPath.gaugeTransform (u := fun p => u p.2)
    ⟨hu.1.comp_snd, fun p => hu.2 p.2⟩, fun t ht x =>
      (hA.isConnectionPath.hasDerivAt_gaugeTransform hu (hA.hasDerivAt t ht x)).congr_deriv ?_⟩
  simp only [← S.toFun_gaugeTransform (hA.isConnectionPath.isConnection t) hu]
  rfl

omit [CompactSpace N] [T2Space N] in
/-- The energy of a gradient line in a slice. -/
theorem IsFlowLine.sliceEnergy_eq (hA : S.IsFlowLine univ A) (t : ℝ) :
    F.sliceEnergy (pathForm A) t = ∫ y, ‖S.gradient (A t) y‖ ^ 2 ∂T.volume := by
  have h : S.IsSolutionOn univ (pathForm A) := by
    refine ⟨hA.isConnectionPath.isConnection_pathForm, fun t _ y i => ?_⟩
    rw [hA.isConnectionPath.selfDualCurvature_pathForm, hA.velocity_eq (mem_univ t)]
    exact (add_assoc _ _ _).trans (neg_add_cancel (S.gradient (A t) y i))
  exact h.sliceEnergy_eq (mem_univ t)

/-- A continuous non-negative integrable function with a period is zero. -/
private theorem eq_zero_of_periodic {e : ℝ → ℝ} (he : Continuous e) (h0 : ∀ t, 0 ≤ e t)
    (hi : Integrable e) {c : ℝ} (hc : 0 < c) (hp : Function.Periodic e c) (t : ℝ) : e t = 0 := by
  by_contra hne
  have hpos : 0 < ∫ x in t..t + c, e x := intervalIntegral.integral_pos (by linarith)
    he.continuousOn (fun x _ => h0 x) ⟨t, ⟨le_rfl, by linarith⟩, (h0 t).lt_of_ne' hne⟩
  rw [hp.intervalIntegral_add_eq t 0, zero_add] at hpos
  obtain ⟨s, hs, hs0⟩ := (((hp.tendsto_atTop_intervalIntegral_of_pos hpos hc).eventually_gt_atTop
    (∫ x, e x)).and (eventually_ge_atTop 0)).exists
  exact hs.not_ge ((intervalIntegral.integral_of_le hs0).trans_le
    (setIntegral_le_integral hi (ae_of_all _ h0)))

omit [T2Space N] in
/-- A gradient line is critical where it has no energy. -/
theorem IsFlowLine.isCritical_of_sliceEnergy_eq_zero (hA : S.IsFlowLine univ A) {t : ℝ}
    (h : F.sliceEnergy (pathForm A) t = 0) : S.IsCritical (A t) := by
  refine S.isCritical_iff.2 ⟨hA.isConnectionPath.isConnection t, ?_⟩
  rw [hA.sliceEnergy_eq] at h
  have h1 := (S.isConnection_gradient (hA.isConnectionPath.isConnection t)).1.continuous_norm.pow 2
  have h2 := (h1.ae_eq_iff_eq T.volume continuous_zero).1 ((integral_eq_zero_iff_of_nonneg
    (fun _ => sq_nonneg _) (h1.integrable_of_hasCompactSupport (.of_compactSpace _))).1 h)
  exact fun x => norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun h2 x))

/-- Gradient lines of finite energy whose energy has a period are constant. -/
theorem IsFlowLine.eq_of_periodic (hA : S.IsFlowLine univ A)
    (hi : Integrable (F.sliceEnergy (pathForm A))) {c : ℝ} (hc : c ≠ 0)
    (hp : Function.Periodic (F.sliceEnergy (pathForm A)) c) (t t₀ : ℝ) : A t = A t₀ := by
  refine hA.eq_const (hA.isCritical_of_sliceEnergy_eq_zero ?_) t
  have he := hA.isConnectionPath.isConnection_pathForm.continuous_sliceEnergy
  rcases hc.lt_or_gt with hc | hc
  · exact eq_zero_of_periodic he (F.sliceEnergy_nonneg _) hi (neg_pos.2 hc) hp.neg t₀
  · exact eq_zero_of_periodic he (F.sliceEnergy_nonneg _) hi hc hp t₀

/-- Gradient lines of finite energy which meet a gauge orbit twice are constant. -/
theorem IsFlowLine.eq_of_gaugeTransform_eq (hA : S.IsFlowLine univ A)
    (hi : Integrable (F.sliceEnergy (pathForm A))) {u : N → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup)
    {t₀ t₁ : ℝ} (ht : t₀ ≠ t₁) (h : F.gaugeTransform u (A t₀) = A t₁) (t : ℝ) : A t = A t₀ := by
  have h1 := (((hA.comp_add t₀).gaugeTransform hu).eq_of_eq (hA.comp_add t₁) (t₀ := 0)
    (by simpa using h))
  refine hA.eq_of_periodic hi (sub_ne_zero.2 ht.symm) (fun s => ?_) t t₀
  have h2 : F.gaugeTransform u (A s) = A (s + (t₁ - t₀)) := by
    have := congrFun h1 (s - t₀)
    simp only [sub_add_cancel] at this
    rw [this, sub_add_eq_add_sub, ← add_sub_assoc]
  simp only [hA.sliceEnergy_eq, ← h2,
    S.norm_gradient_gaugeTransform (hA.isConnectionPath.isConnection s) hu]

end FurtherProofs.Orbifold.SliceTerm
