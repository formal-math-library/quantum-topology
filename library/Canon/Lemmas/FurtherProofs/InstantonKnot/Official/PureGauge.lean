/-
Solutions of the linearised equation along a path of connections which are pure gauge.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrientationDecay
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Linear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.WeightedSections
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceFunction

/-!
# Solutions which are pure gauge

Let a section over the cylinder solve the linearised equation along a path of connections of a
marked bundle over a closed three-manifold, decay at both ends, and be the covariant derivative of a
function `η` on the cylinder.  Then the square norm of `η` on the slices is a convex function of the
time whose derivative decays, so the section is zero.

## Main results

* `FurtherProofs.InstantonKnot.eq_zero_of_energy`: convex functions with a decaying derivative.
* `isSmooth_cylinder_toSection`, `hasDerivAt_toSection`: paths of sections.
* `integral_inner_covAdjoint`: the covariant adjoint.
* `eq_zero_of_pureGauge`: decaying solutions which are pure gauge.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace Matrix
open Set Filter MeasureTheory Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open GaugeAnalysis.ConvexCharts FarTopology.Excision FarTopology.Excision.ParallelFrame
open InstantonWeb.FlatModel FarTopology.InstantonClosed.Cylinder
open InstantonFloer.Admissible (FramePairPath UnitField deformedHessian pathOperator restrictPair)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Energy

variable {n f q : ℝ → ℝ} {C δ : ℝ}

/-- The derivative of a convex square, which decays relative to the root, is not positive. -/
private theorem nonpos_of_energy (hδ : 0 < δ) (hn : ∀ t, 0 ≤ n t)
    (h1 : ∀ t, HasDerivAt (fun t => n t ^ 2) (2 * f t) t) (h2 : Monotone f)
    (hf : ∀ t, |f t| ≤ C * Real.exp (-δ * |t|) * n t) (t₀ : ℝ) : f t₀ ≤ 0 := by
  by_contra! h0
  set s := max t₀ 0
  have hs : 0 ≤ s := le_max_right _ _
  have h3 (t) (ht : s ≤ t) : f t₀ ≤ f t := h2 ((le_max_left _ _).trans ht)
  have h4 (t) (ht : s ≤ t) : 0 < n t := by
    refine (hn t).lt_of_ne fun h => ?_
    have := hf t
    rw [← h, mul_zero] at this
    exact (h0.trans_le (h3 t ht)).ne' (abs_nonpos_iff.1 this)
  have h5 (t) (ht : s ≤ t) : f t ≤ C * Real.exp (-δ * t) * n t := by
    have := hf t
    rw [abs_of_nonneg (hs.trans ht)] at this
    exact (le_abs_self _).trans this
  have h6 (t) (ht : s ≤ t) : HasDerivAt n (f t / n t) t := by
    have := (h1 t).sqrt (by positivity [h4 t ht])
    simp only [Real.sqrt_sq (hn _)] at this
    exact this.congr_deriv (mul_div_mul_left _ _ two_ne_zero)
  have h7 : AntitoneOn (fun t => n t + C / δ * Real.exp (-δ * t)) (Ici s) := by
    have h8 (t) (ht : s ≤ t) : HasDerivAt (fun t => n t + C / δ * Real.exp (-δ * t))
        (f t / n t - C * Real.exp (-δ * t)) t := by
      refine ((h6 t ht).add ((((hasDerivAt_id t).const_mul (-δ)).exp).const_mul
        (C / δ))).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici s)
      (fun t ht => (h8 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h8 t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    have ht : s ≤ t := interior_subset ht
    rw [sub_nonpos, div_le_iff₀ (h4 t ht)]
    exact h5 t ht
  have hC : 0 ≤ C := by
    have h9 := (h0.trans_le (h3 s le_rfl)).le.trans (h5 s le_rfl)
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h9 (h4 s le_rfl)) (Real.exp_pos _)
  set K := n s + C / δ * Real.exp (-δ * s)
  have h8 : Tendsto (fun t => C * Real.exp (-δ * t) * K) atTop (𝓝 0) := by
    have h9 : Tendsto (fun t => Real.exp (-δ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))
    simpa using (h9.const_mul C).mul_const K
  refine h0.not_ge (ge_of_tendsto h8 ?_)
  filter_upwards [eventually_ge_atTop s] with t ht
  refine ((h3 t ht).trans (h5 t ht)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (le_add_of_nonneg_right (by positivity)).trans (h7 self_mem_Ici ht ht)

/-- **A convex square whose derivative decays** relative to the root is constant. -/
theorem eq_zero_of_energy (hδ : 0 < δ) (hn : ∀ t, 0 ≤ n t)
    (h1 : ∀ t, HasDerivAt (fun t => n t ^ 2) (2 * f t) t) (h2 : ∀ t, HasDerivAt f (q t) t)
    (hq : ∀ t, 0 ≤ q t) (hf : ∀ t, |f t| ≤ C * Real.exp (-δ * |t|) * n t) (t : ℝ) : q t = 0 := by
  have h3 : Monotone f := monotone_of_hasDerivAt_nonneg h2 hq
  have h4 := nonpos_of_energy hδ hn h1 h3 hf
  have h5 := nonpos_of_energy (n := fun t => n (-t)) (f := fun t => -f (-t)) hδ (fun t => hn _)
    (fun t => ((h1 (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring))
    (fun s t hst => neg_le_neg (h3 (neg_le_neg hst)))
    fun t => by rw [abs_neg]; simpa using hf (-t)
  have h6 : f = fun _ => 0 := funext fun t =>
    le_antisymm (h4 t) (by simpa using h5 (-t))
  exact (h6 ▸ h2 t).unique (hasDerivAt_const t 0)

end Energy

namespace Official

section Paths

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A}

/-- **A smooth path of sections is a smooth path of functions.** -/
theorem isSmooth_cylinder_toSection (hB : P.IsConnection B) {b : ℝ → FrameZeroForm A}
    (hb : ∀ t, P.IsZeroForm (b t)) (hs : ∀ i, ContDiffOn ℝ ∞
      (fun q : ℝ × Coord n => b q.1 i q.2) (univ ×ˢ A.domain i)) :
    (quaternionBundle (I := I) g ho hA hB).cylinder.IsSmooth
      fun q : ℝ × M => toSection (I := I) g ho hA (b q.1) q.2 := by
  rintro k ⟨t, x⟩ hx
  have hx : x ∈ A.chart k.1 '' A.domain k.1 := hx
  have hs' := (wholeSection (I := I) (hA k.1)).contMDiffOn_toFun.contMDiffAt
    ((wholeSection (hA k.1)).isOpen_baseSet.mem_nhds hx)
  have h : ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => spinCLM (b q.1 k.1 q.2)) (t, inv A k.1 x) :=
    spinCLM.contDiff.contDiffAt.comp _ ((hs k.1).contDiffAt (prod_mem_nhds univ_mem
      ((A.isOpen_domain k.1).mem_nhds (inv_spec hx).1)))
  refine ((h.contMDiffAt.comp (t, x) (contMDiffAt_fst.prodMk_space (hs'.comp (t, x)
    contMDiffAt_snd))).congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hn : Prod.snd ⁻¹' (A.chart k.1 '' A.domain k.1) ∈ 𝓝 (t, x) :=
    continuousAt_snd.preimage_mem_nhds ((wholeSection (I := I) (hA k.1)).isOpen_baseSet.mem_nhds hx)
  filter_upwards [hn] with y hy
  exact (read_toSection g ho hA hB (hb y.1) hy).self_of_nhds

/-- **The derivative of a path of sections.** -/
theorem hasDerivAt_toSection {b : ℝ → FrameZeroForm A} {b' : FrameZeroForm A} {t : ℝ}
    (h : ∀ i, ∀ x ∈ A.domain i, HasDerivAt (fun s => b s i x) (b' i x) t) (p : M) :
    HasDerivAt (fun s => toSection (I := I) g ho hA (b s) p) (toSection (I := I) g ho hA b' p) t :=
  spinCLM.hasFDerivAt.comp_hasDerivAt t (h _ _ (inv_spec (mem_baseChart (I := I) g ho hA p)).1)

end Paths

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}

section Integrals

variable [MeasurableSpace M] [BorelSpace M]

/-- **The covariant adjoint** is adjoint to the covariant derivative. -/
theorem integral_inner_covAdjoint {B : FrameOneForm A} (hB : P.IsConnection B) {b : FrameOneForm A}
    (hb : P.IsOneForm b) {c : FrameZeroForm A} (hc : P.IsZeroForm c) :
    ∫ p, ⟪toSection (I := I) g ho hA (covAdjoint g B b) p, toSection (I := I) g ho hA c p⟫
      ∂(frameCover (I := I) g ho hA).toMetricFrame.volume =
    ∫ p, ⟪toForm (I := I) g ho hA b p, toForm (I := I) g ho hA (covDeriv B c) p⟫
      ∂(frameCover (I := I) g ho hA).toMetricFrame.volume := by
  have h := (quaternionBundle (I := I) g ho hA hB).integral_inner_divergence
    (isSmooth_toSection g ho hA hB hc) (isSmooth_toForm g ho hA hB hb)
      (.inl (HasCompactSupport.of_compactSpace _))
  have h1 (p : M) : (quaternionBundle (I := I) g ho hA hB).gradient
      (toSection (I := I) g ho hA c) p = toForm (I := I) g ho hA (covDeriv B c) p :=
    PiLp.ext fun i => deriv_toSection g ho hA hB hc p i
  simp only [divergence_toForm g ho hA hB hb, inner_neg_right, integral_neg, neg_inj, h1] at h
  simpa only [real_inner_comm] using h

omit [T2Space M] in
/-- **The derivative of the product** of two paths of sections. -/
theorem hasDerivAt_integral_inner_toSection {a b : ℝ → FrameZeroForm A} {a' b' : FrameZeroForm A}
    {t : ℝ} (ha : ∀ t, P.IsZeroForm (a t)) (hb : ∀ t, P.IsZeroForm (b t))
    (has : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => a q.1 i q.2) (univ ×ˢ A.domain i))
    (hbs : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => b q.1 i q.2) (univ ×ˢ A.domain i))
    (hda : ∀ i, ∀ x ∈ A.domain i, HasDerivAt (fun s => a s i x) (a' i x) t)
    (hdb : ∀ i, ∀ x ∈ A.domain i, HasDerivAt (fun s => b s i x) (b' i x) t)
    {B : FrameOneForm A} (hB : P.IsConnection B) :
    HasDerivAt (fun s => ∫ p, ⟪toSection (I := I) g ho hA (a s) p,
        toSection (I := I) g ho hA (b s) p⟫ ∂(frameCover (I := I) g ho hA).toMetricFrame.volume)
      (∫ p, (⟪toSection (I := I) g ho hA (a t) p, toSection (I := I) g ho hA b' p⟫ +
        ⟪toSection (I := I) g ho hA a' p, toSection (I := I) g ho hA (b t) p⟫)
          ∂(frameCover (I := I) g ho hA).toMetricFrame.volume) t := by
  have h1 := (isSmooth_cylinder_toSection (I := I) g ho hA hB ha has).contMDiff_inner
    (isSmooth_cylinder_toSection (I := I) g ho hA hB hb hbs)
  refine (PropertyP.hasDerivAt_integral_of_contMDiff h1 t).congr_deriv ?_
  refine integral_congr_ae (.of_forall fun p => ?_)
  exact ((hasDerivAt_toSection (I := I) g ho hA hda p).inner ℝ
    (hasDerivAt_toSection (I := I) g ho hA hdb p)).deriv

/-- The product of a pair with a pair which has no one-form. -/
theorem inner_pairEquiv {B : FrameOneForm A} (hB : P.IsConnection B) (a : pairForms P)
    {c : FrameZeroForm A} (hc : (c, 0) ∈ pairForms P) :
    ⟪pairEquiv (I := I) g ho hA hB a, pairEquiv (I := I) g ho hA hB ⟨(c, 0), hc⟩⟫ =
      ∫ p, ⟪toSection (I := I) g ho hA a.1.1 p, toSection (I := I) g ho hA c p⟫
        ∂(frameCover (I := I) g ho hA).toMetricFrame.volume := by
  refine (SmoothSection.inner_def _ _).trans (integral_congr_ae (.of_forall fun p => ?_))
  have h0 : toForm (I := I) g ho hA (0 : FrameOneForm A) p = 0 := by
    have h := toForm_sub (I := I) g ho hA 0 0
    rw [sub_self, sub_self] at h
    exact congrFun h p
  show ⟪toSection (I := I) g ho hA a.1.1 p, toSection (I := I) g ho hA c p⟫ +
    ⟪toForm (I := I) g ho hA a.1.2 p, toForm (I := I) g ho hA 0 p⟫ = _
  rw [h0, inner_zero_right, add_zero]

/-- The energy of a pair whose one-form is a covariant derivative. -/
theorem integral_energy {B₀ B : FrameOneForm A} (hB₀ : P.IsConnection B₀) (hB : P.IsConnection B)
    (u : pairForms P) {c : FrameZeroForm A} (hc : P.IsZeroForm c)
    (h : ∀ i, ∀ x ∈ A.domain i, ∀ μ, u.1.2 i x μ = covDeriv B c i x μ) :
    ∫ p, (⟪toSection (I := I) g ho hA u.1.1 p, toSection (I := I) g ho hA u.1.1 p⟫ +
      ⟪toSection (I := I) g ho hA (fun i => (A.domain i).indicator (covAdjoint g B u.1.2 i)) p,
        toSection (I := I) g ho hA c p⟫) ∂(frameCover (I := I) g ho hA).toMetricFrame.volume =
      ‖pairEquiv (I := I) g ho hA hB₀ u‖ ^ 2 := by
  have s1 := isSmooth_toSection (I := I) g ho hA hB₀ u.2.1
  have s2 := isSmooth_toForm (I := I) g ho hA hB₀ u.2.2
  have s3 := isSmooth_toSection (I := I) g ho hA hB₀ (isZeroForm_covAdjoint g ho hB u.2.2)
  have s4 := isSmooth_toSection (I := I) g ho hA hB₀ hc
  have e1 : toSection (I := I) g ho hA (fun i => (A.domain i).indicator (covAdjoint g B u.1.2 i)) =
      toSection g ho hA (covAdjoint g B u.1.2) :=
    funext fun p => congrArg spinValue
      (indicator_of_mem (inv_spec (mem_baseChart (I := I) g ho hA p)).1 _)
  have e2 : toForm (I := I) g ho hA (covDeriv B c) = toForm g ho hA u.1.2 := by
    rw [← toForm_indicator, ← toForm_indicator (b := u.1.2)]
    refine congrArg _ (funext fun i => funext fun x => ?_)
    by_cases hx : x ∈ A.domain i
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      exact funext fun μ => (h i x hx μ).symm
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  rw [integral_add (s1.integrable_inner (.of_compactSpace _) s1)
    (s3.integrable_inner (.of_compactSpace _) s4), e1,
    integral_inner_covAdjoint g ho hA hB u.2.2 hc, e2,
    ← integral_add (s1.integrable_inner (.of_compactSpace _) s1)
      (s2.integrable_inner (.of_compactSpace _) s2), ← real_inner_self_eq_norm_sq,
    SmoothSection.inner_def]
  rfl

end Integrals

include ho hA in
/-- **A decaying solution which is pure gauge vanishes.** -/
theorem eq_zero_of_pureGauge {w : Set M} {ξ : UnitField g} {π : Perturbation A univ w}
    {L : SpinLift P (univ \ (∅ ∪ w))} {B : ℝ → FrameOneForm A} (hB : ∀ t, P.IsConnection (B t))
    {u : FramePairPath A} (hu : u ∈ cylinderSections P)
    (h0 : pathOperator ξ π L B (fun _ => 0) u = 0) {η : ℝ → FrameZeroForm A}
    (hη : ∀ t, P.IsZeroForm (η t))
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => η q.1 i q.2) (univ ×ˢ A.domain i))
    (h1 : ∀ t i, ∀ x ∈ A.domain i, (u t).1 i x = deriv (fun s => η s i x) t ∧
      ∀ μ, (u t).2 i x μ = covDeriv (B t) (η t) i x μ) : u = 0 := by
  borelize M
  have h2 (t i) (x) (hx : x ∈ A.domain i) :
      deriv (fun s => (u s).1 i x) t = covAdjoint g (B t) (u t).2 i x := by
    have h := congrFun (congrFun (congrArg Prod.fst (congrFun h0 t)) i) x
    simp only [pathOperator, restrictPair, if_pos hx, deformedHessian, Prod.fst_add, Prod.fst_sub,
      Prod.smul_fst, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at h
    refine eq_of_sub_eq_zero (Eq.trans ?_ h)
    show _ - _ = deriv (fun s => (u s).1 i x) t +
      ((1 - 0 / 2 : ℝ) • -covAdjoint g (B t) (u t).2 i x - (0 / 2 : ℝ) • _ + (0 : ℝ) • _)
    module
  have hp : ∀ t, u t ∈ pairForms P := hu.1
  obtain ⟨δ, hδ, hw⟩ := (mem_cylinderSections_iff hp).1 hu
  obtain ⟨a, b, hD⟩ := QuaternionBundle.exists_isDirac_hessian
    (F := quaternionBundle (I := I) g ho hA (hB 0)) (MetricBundle.isSmooth_zero)
  set v : ℝ → SmoothSection (quaternionBundle (I := I) g ho hA (hB 0)).imaginaryPairs :=
    fun t => pairEquiv g ho hA (hB 0) ⟨u t, hp t⟩
  have h3 := coe_mem_weightedBounded ((mem_weightedPaths_iff hD).2
    ((isReadingPath_pairEquiv_iff (I := I) g ho hA (hB 0) (u := fun t => ⟨u t, hp t⟩)
      fun t => (Real.exp_pos _).le).2 hw))
  obtain ⟨-, ⟨C₁, hC₁⟩, C₂, hC₂⟩ := mem_weightedBounded_weightExponent_iff.1 h3
  have h4 (t : ℝ) : ‖v t‖ ≤ max C₁ C₂ * Real.exp (-δ * |t|) := by
    rw [← UniformSpace.Completion.norm_coe]
    rcases le_total t 0 with ht | ht
    · refine (hC₁ t ht).trans ?_
      rw [abs_of_nonpos ht, neg_neg, neg_mul_neg]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · refine (hC₂ t ht).trans ?_
      rw [abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hη0 (t : ℝ) : (η t, 0) ∈ pairForms P := ⟨hη t, (pairForms P).zero_mem.2⟩
  set y : ℝ → SmoothSection (quaternionBundle (I := I) g ho hA (hB 0)).imaginaryPairs :=
    fun t => pairEquiv g ho hA (hB 0) ⟨(η t, 0), hη0 t⟩
  have hus : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => (u q.1).1 i q.2) (univ ×ˢ A.domain i) :=
    fun i => (hu.2.1 i).1
  have hd {a : ℝ → FrameZeroForm A} (ha : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => a q.1 i q.2)
      (univ ×ˢ A.domain i)) (t : ℝ) (i) (x) (hx : x ∈ A.domain i) :
      HasDerivAt (fun s => a s i x) (deriv (fun s => a s i x) t) t := by
    have h := ((ha i).contDiffAt (prod_mem_nhds univ_mem ((A.isOpen_domain i).mem_nhds hx)) :
      ContDiffAt ℝ ∞ _ (t, x)).differentiableAt (by simp)
    exact (h.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).differentiableAt.hasDerivAt
  have h5 (t : ℝ) : HasDerivAt (fun s => ‖y s‖ ^ 2) (2 * ⟪v t, y t⟫) t := by
    have h6 := hasDerivAt_integral_inner_toSection (I := I) g ho hA hη hη hs hs
      (fun i x hx => (hd hs t i x hx).congr_deriv (h1 t i x hx).1.symm)
      (fun i x hx => (hd hs t i x hx).congr_deriv (h1 t i x hx).1.symm) (hB 0)
    have h7 (s : ℝ) : ‖y s‖ ^ 2 = ∫ p, ⟪toSection (I := I) g ho hA (η s) p,
        toSection (I := I) g ho hA (η s) p⟫ ∂(frameCover (I := I) g ho hA).toMetricFrame.volume :=
      (real_inner_self_eq_norm_sq _).symm.trans (inner_pairEquiv g ho hA (hB 0) ⟨(η s, 0), hη0 s⟩ _)
    simp only [h7]
    refine h6.congr_deriv ?_
    rw [inner_pairEquiv, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    show ⟪toSection (I := I) g ho hA (η t) p, toSection (I := I) g ho hA (u t).1 p⟫ + _ = 2 * _
    rw [real_inner_comm, two_mul]
  have h6 (t : ℝ) : HasDerivAt (fun s => ⟪v s, y s⟫) (‖v t‖ ^ 2) t := by
    have h5 (i) (x) (hx : x ∈ A.domain i) : HasDerivAt (fun s => (u s).1 i x)
        ((A.domain i).indicator (covAdjoint g (B t) (u t).2 i) x) t := by
      rw [indicator_of_mem hx, ← h2 t i x hx]
      exact hd hus t i x hx
    have h6 := hasDerivAt_integral_inner_toSection (I := I) g ho hA (fun t => (hp t).1)
      hη hus hs h5 (fun i x hx => (hd hs t i x hx).congr_deriv (h1 t i x hx).1.symm) (hB 0)
    have h7 (s : ℝ) := inner_pairEquiv (I := I) g ho hA (hB 0) ⟨u s, hp s⟩ (hη0 s)
    simp only [v, y, h7]
    refine h6.congr_deriv ?_
    exact integral_energy g ho hA (hB 0) (hB t) ⟨u t, hp t⟩ (hη t) fun i x hx => (h1 t i x hx).2
  have h7 (t : ℝ) : ‖v t‖ ^ 2 = 0 := eq_zero_of_energy hδ (fun t => norm_nonneg (y t)) h5 h6
    (fun t => sq_nonneg _) (fun t => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h4 t) (norm_nonneg _))) t
  funext t
  have h8 : v t = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h7 t))
  exact congrArg Subtype.val ((pairEquiv (I := I) g ho hA (hB 0)).map_eq_zero_iff.1 h8)

end Official

end FurtherProofs.InstantonKnot
