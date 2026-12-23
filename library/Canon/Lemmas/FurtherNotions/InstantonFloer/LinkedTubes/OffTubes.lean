/-
The gradient of a holonomy perturbation vanishes off its solid tori.
-/
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples.DiscMean
import Canon.Lemmas.GaugeAnalysis.WebGradientExists

/-!
# The gradient off the solid tori

A cylinder function only sees the connection on its solid tori.  So its gradient vanishes elsewhere.

## Main results

* `FurtherNotions.InstantonFloer.eval_add_eq`: the function does not change with a one-form that
  vanishes on the solid tori.
* `FurtherNotions.InstantonFloer.gradient_eq_zero_of_forall_notMem`: the gradient off the solid tori.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb GaugeAnalysis

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.InstantonFloer

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M}

/-- A perturbation does not change with a one-form that vanishes on its solid tori. -/
theorem eval_add_eq {A : BifoldAtlas n I M S} {P : BifoldBundle A}
    (π : List (ℝ × CylinderDatum A U w)) (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A)
    {b : FrameOneForm A}
    (hb : ∀ t ∈ π, ∀ k s y, ‖y‖ ≤ 1 → ∀ j x, A.chart j x = t.2.q k s y → b j x = 0) :
    Perturbation.eval π L (B + b) = Perturbation.eval π L B := by
  refine congrArg List.sum (List.map_congr_left fun t ht => congrArg (t.1 * ·) ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  rcases le_total ‖y‖ 1 with hy | hy
  · refine congrArg (· * t.2.μ y) (CylinderExamples.value_eq_of_eqOn_loops _ L y
      fun k s j x hx => ?_)
    rw [Pi.add_apply, Pi.add_apply, hb t ht k s y hy j x hx, add_zero]
  · obtain ⟨r, hr, h⟩ := t.2.support_μ
    simp only [h y (hr.le.trans hy), mul_zero]

variable [IsManifold I ∞ M] [T2Space M] {A : BifoldAtlas 3 I M S} {P : BifoldBundle A}

/-- **The gradient of a perturbation vanishes off its solid tori.** -/
theorem gradient_eq_zero_of_forall_notMem (π : List (ℝ × CylinderDatum A U w))
    (g : BifoldMetric A) (L : SpinLift P (U \ (S ∪ w))) {B : FrameOneForm A}
    (hB : P.IsConnection B) {i : A.Index} {W : Set (Coord 3)} (hW : IsOpen W)
    (hWi : ∀ x ∈ W, A.IsRegularPoint i x)
    (h : ∀ t ∈ π, ∀ k s y, ‖y‖ ≤ 1 → t.2.q k s y ∉ A.chart i '' W) {x : Coord 3} (hx : x ∈ W) :
    Perturbation.gradient π g L B i x = 0 := by
  by_contra hne
  have ha := isGradient_gradient π g L hB
  set a := Perturbation.gradient π g L B
  obtain ⟨V, τ, hVo, hxV, hVreg, himo, hτ, hτs⟩ := exists_chartInverse A (hWi x hx)
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((hVo.inter hW).mem_nhds ⟨hxV, hx⟩)
  have hrV' : Metric.closedBall x r ⊆ V := hrV.trans inter_subset_left
  let φ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨b, hb, hbV, hb0⟩ := exists_oneForm_of_chart P hVo hVreg himo hτ hτs
    (f := fun y μ => φ y • a i y μ)
    (fun μ => φ.contDiff.contDiffOn.smul ((ha.1.1 i μ).mono fun y hy => (hVreg hy).1))
    (fun y _ μ => by rw [star_smul, star_trivial, ha.1.2.2.1 i y μ, smul_neg])
    (isCompact_closedBall x r) hrV'
    (fun y _ hy => funext fun μ => by
      rw [φ.zero_of_le_dist (le_of_lt (by simpa using hy)), zero_smul, Pi.zero_apply])
  have hinj : InjOn (A.chart i) (Metric.closedBall x r) := fun y hy z hz e => by
    rw [← hτ y (hrV' hy), ← hτ z (hrV' hz), e]
  have hd := ha.2 i _ (isCompact_closedBall x r) (fun y hy => hVreg (hrV' hy)) hinj b hb hb0
  -- the function does not change along the form
  have hc (s : ℝ) : Perturbation.eval π L (B + s • b) = Perturbation.eval π L B :=
    eval_add_eq π L B fun t ht k u y hy j z hz => by
      have hz0 : b j z = 0 := by
        by_cases hzj : z ∈ A.domain j
        · exact hb0 j z hzj fun hm => h t ht k u y hy
            (hz ▸ image_mono (hrV.trans inter_subset_right) hm)
        · exact hb.2.1 j z hzj
      rw [Pi.smul_apply, Pi.smul_apply, hz0, smul_zero]
  simp only [hc] at hd
  have h0 := hd.unique (hasDerivAt_const (0 : ℝ) (Perturbation.eval π L B))
  have he : ∀ y ∈ Metric.closedBall x r, Perturbation.innerDensity g i a b y =
      φ y * Perturbation.innerDensity g i a a y := fun y hy =>
    innerDensity_smul_right_of_eq g (funext fun μ => by rw [hbV y (hrV' hy)]; rfl)
  have hdom : Metric.closedBall x r ⊆ A.domain i := fun y hy => (hVreg (hrV' hy)).1
  rw [setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun y hy => by
      rw [he y hy]
      exact mul_nonneg φ.nonneg (innerDensity_self_nonneg g a (hdom hy))))
    (integrableOn_innerDensity g ha.1 hb (isCompact_closedBall x r) hdom)] at h0
  have hball := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall h0) Metric.isOpen_ball
    ((continuousOn_innerDensity g ha.1 hb i).mono (Metric.ball_subset_closedBall.trans hdom))
    continuousOn_const (Metric.mem_ball_self hr)
  rw [he x (Metric.mem_closedBall_self hr.le), φ.one_of_mem_closedBall
    (Metric.mem_closedBall_self (half_pos hr).le), one_mul] at hball
  exact (innerDensity_self_pos g (hWi x hx).1 hne).ne' hball

end FurtherNotions.InstantonFloer
