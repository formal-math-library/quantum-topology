/-
Gauge transformations of convergent pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Gauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Linearisation

/-!
# Gauge transformations and limits

The transform of a pair of a form and a spinor under a map to the unit circle is given at each point
by the map and its derivative.  So it is smooth where the pair and the map are, and the transforms
of convergent pairs under convergent maps converge.

## Main results

* `FurtherProofs.MonopoleKnot.gauge_mul`: products.
* `FurtherProofs.MonopoleKnot.SpincBundle.isSmoothAt_gauge`: smoothness.
* `FurtherProofs.MonopoleKnot.SpincBundle.tendstoSmoothlyAt_gauge`: limits.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter SmoothConvergence

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The transform of a pair at a point, in terms of the value and the derivative of the map to the
unit circle. -/
private def pointGauge (p : (ℂ × PiLp 2 fun _ : Fin 4 => ℂ) × PairSpace) : PairSpace :=
  WithLp.toLp 2 (p.2.fst - WithLp.toLp 2 fun i => (p.1.1⁻¹ * p.1.2 i).im, phase p.1.1 p.2.snd)

private theorem contDiffOn_pointGauge : ContDiffOn ℝ ∞ pointGauge {p | p.1.1 ≠ 0} := by
  have h1 : ContDiff ℝ ∞ fun p : (ℂ × PiLp 2 fun _ : Fin 4 => ℂ) × PairSpace => p.1.1 :=
    contDiff_fst.comp contDiff_fst
  have h2 (i : Fin 4) : ContDiff ℝ ∞
      fun p : (ℂ × PiLp 2 fun _ : Fin 4 => ℂ) × PairSpace => p.1.2 i :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℂ) i : _ →L[ℝ] ℂ).contDiff.comp (contDiff_snd.comp contDiff_fst)
  refine (WithLp.prodContinuousLinearEquiv 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).symm.contDiff
    |>.comp_contDiffOn (ContDiffOn.prodMk (ContDiffOn.sub ?_ ?_) ?_)
  · exact ((WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).contDiff.comp
      contDiff_snd).contDiffOn
  · exact PiLp.contDiff_toLp.comp_contDiffOn (contDiffOn_pi.2 fun i =>
      Complex.imCLM.contDiff.comp_contDiffOn
        ((h1.contDiffOn.inv fun p hp => hp).mul (h2 i).contDiffOn))
  · exact (phase.toContinuousBilinearMap.isBoundedBilinearMap.contDiff.comp (h1.prodMk
      ((WithLp.sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).contDiff.comp contDiff_snd))).contDiffOn

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {x : M} {g g' : M → ℂ}
  {u v : M → PairSpace}

omit [FiniteDimensional ℝ E] in
/-- **Products** of gauge transformations. -/
theorem gauge_mul (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) (hg' : MDifferentiableAt I 𝓘(ℝ, ℂ) g' x)
    (h0 : g x ≠ 0) (h0' : g' x ≠ 0) (u : M → PairSpace) :
    gauge T (fun y => g y * g' y) u x = gauge T g (gauge T g' u) x := by
  rw [gauge, gauge, gaugeForm_mul hg hg' h0 h0', phase_mul, add_comm, ← sub_sub]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The form at a point depends on the map near the point. -/
theorem gaugeForm_congr (h : g =ᶠ[𝓝 x] g') : gaugeForm T g x = gaugeForm T g' x := by
  ext i
  simp only [gaugeForm, frameDeriv, h.mfderiv_eq, h.eq_of_nhds]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The transform at a point depends on the map near the point. -/
theorem gauge_congr (h : g =ᶠ[𝓝 x] g') (u : M → PairSpace) : gauge T g u x = gauge T g' u x := by
  rw [gauge, gauge, gaugeForm_congr h, h.eq_of_nhds]

namespace SpincBundle

variable {S : SpincBundle T} {k : T.Index}

private theorem read_gauge (hk : x ∈ T.source k) (g : M → ℂ) (u : M → PairSpace) :
    S.pairs.read k (gauge T g u) x = pointGauge ((g x, (MetricBundle.trivial T ℂ).forms.read k
      ((MetricBundle.trivial T ℂ).gradient g) x), S.pairs.read k u x) := by
  have h1 : (MetricBundle.trivial T ℝ).forms.turn k x (gaugeForm T g x) = WithLp.toLp 2 fun i =>
      ((g x)⁻¹ * (MetricBundle.trivial T ℂ).forms.read k
        ((MetricBundle.trivial T ℂ).gradient g) x i).im := by
    refine PiLp.ext fun i => ?_
    show ∑ j, T.turn k x i j • ((g x)⁻¹ * frameDeriv T.frame j g x).im =
      ((g x)⁻¹ * ∑ j, T.turn k x i j • (MetricBundle.trivial T ℂ).deriv j g x).im
    simp only [MetricBundle.deriv_trivial, Finset.mul_sum, Complex.im_sum, mul_smul_comm,
      Complex.smul_im]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · exact ((MetricBundle.trivial T ℝ).forms.turn k x).map_sub _ _ |>.trans (congrArg _ h1)
  · exact S.isParallelPairing_phase.turn hk (g x) (u x).snd

private theorem isOpen_ne_zero :
    IsOpen {p : (ℂ × PiLp 2 fun _ : Fin 4 => ℂ) × PairSpace | p.1.1 ≠ 0} :=
  isOpen_ne.preimage (continuous_fst.comp continuous_fst)

/-- **The transform of a smooth pair** under a smooth map is smooth. -/
theorem isSmoothAt_gauge (hg : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x) (h0 : g x ≠ 0)
    (hu : S.pairs.IsSmoothAt u x) : S.pairs.IsSmoothAt (gauge T g u) x := by
  have h1 : ContMDiffAt I 𝓘(ℝ, ℂ × PiLp 2 fun _ : Fin 4 => ℂ) ∞ (fun y => (g y,
      (MetricBundle.trivial T ℂ).forms.read (T.index x) ((MetricBundle.trivial T ℂ).gradient g) y))
      x := hg.prodMk_space ((MetricBundle.isSmoothAt_trivial (T := T)).2 hg).gradient
  refine ((contDiffOn_pointGauge.contDiffAt (isOpen_ne_zero.mem_nhds h0)).comp_contMDiffAt
    (h1.prodMk_space hu)).congr_of_eventuallyEq ?_
  filter_upwards [(T.isOpen_source _).mem_nhds (T.mem_source_index x)] with y hy
  exact read_gauge hy g u

/-- **The transforms of convergent pairs** under convergent maps converge. -/
theorem tendstoSmoothlyAt_gauge [I.Boundaryless] {ι : Type*} {l : Filter ι} {g : ι → M → ℂ}
    {h : M → ℂ} {u : ι → M → PairSpace} (hg : TendstoNearM I l g h x) (h0 : h x ≠ 0)
    (hu : S.pairs.TendstoSmoothlyAt l u v x) :
    S.pairs.TendstoSmoothlyAt l (fun i => gauge T (g i) (u i)) (gauge T h v) x := by
  have h1 : (MetricBundle.trivial T ℂ).TendstoSmoothlyAt l g h x := hg
  refine ((hg.prodMk h1.gradient).prodMk hu |>.comp isOpen_ne_zero contDiffOn_pointGauge h0).congr
    ((T.isOpen_source _).mem_nhds (T.mem_source_index x))
    (Eventually.of_forall fun i y hy => read_gauge hy (g i) (u i)) fun y hy => read_gauge hy h v

end SpincBundle

end FurtherProofs.MonopoleKnot
