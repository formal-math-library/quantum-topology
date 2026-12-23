/-
The curvature of complex line bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineBundle

/-!
# The curvature of a line bundle

The curvature of a line bundle is an imaginary number.  It is also the curvature of the bundle of
quaternion algebras of the line bundle.

## Main definitions

* `FurtherProofs.InstantonKnot.LineBundle.gaugeRate`: the potential along the frame of a gauge.
* `FurtherProofs.InstantonKnot.LineBundle.gaugeCurvature`: the curvature in a gauge.

## Main results

* `FurtherProofs.InstantonKnot.LineBundle.gaugeCurvature_toMetricBundle`,
  `FurtherProofs.InstantonKnot.LineBundle.gaugeCurvature_toQuaternionBundle`: the curvatures of
  the two bundles.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.LineBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} (L : LineBundle T) {k : T.Index} {x : M}

/-- The potential along the frame of a gauge. -/
def gaugeRate (k : T.Index) (i : Fin n) (x : M) : ℝ := ∑ j, T.turn k x i j • L.rate k j x

/-- The curvature in a gauge, divided by the imaginary unit. -/
def gaugeCurvature (k : T.Index) (i j : Fin n) (x : M) : ℝ :=
  frameDeriv (T.gauge k) i (L.gaugeRate k j) x - frameDeriv (T.gauge k) j (L.gaugeRate k i) x -
    ∑ m, T.bracket k i j m x * L.gaugeRate k m x

variable {L}

/-- The curvature of a connection whose potentials are multiples of one map. -/
private theorem gaugeCurvature_eq_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {J : V →L[ℝ] V}
    (hF : ∀ i x, F.gaugeForm k i x = L.gaugeRate k i x • J) (hk : x ∈ T.source k) (i j : Fin n) :
    F.gaugeCurvature k i j x = L.gaugeCurvature k i j x • J := by
  have h1 (i j : Fin n) : frameDeriv (T.gauge k) i (F.gaugeForm k j) x =
      frameDeriv (T.gauge k) i (L.gaugeRate k j) x • J := by
    have h2 : MDifferentiableAt I 𝓘(ℝ) (L.gaugeRate k j) x :=
      ((L.contMDiffOn_rate k j).contMDiffAt ((T.isOpen_source k).mem_nhds hk)).mdifferentiableAt
        (by simp)
    rw [show F.gaugeForm k j = fun y => (ContinuousLinearMap.id ℝ ℝ).smulRight J (L.gaugeRate k j y)
      from funext fun y => hF j y]
    exact frameDeriv_clm_apply (T.gauge k) i ((ContinuousLinearMap.id ℝ ℝ).smulRight J) h2
  simp only [MetricBundle.gaugeCurvature, h1, hF, gaugeCurvature, sub_smul, Finset.sum_smul,
    mul_smul, Ring.lie_def, smul_mul_smul_comm, mul_comm (L.gaugeRate k j x), sub_self, add_zero]

/-- **The curvature** of the sections of a line bundle. -/
theorem gaugeCurvature_toMetricBundle (hk : x ∈ T.source k) (i j : Fin n) (p : ℂ) :
    L.toMetricBundle.gaugeCurvature k i j x p = L.gaugeCurvature k i j x • (Complex.I * p) := by
  rw [gaugeCurvature_eq_smul (J := (LinearMap.mulLeft ℝ Complex.I).toContinuousLinearMap)
    (fun i y => ?_) hk]
  · rfl
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [MetricBundle.gaugeForm_apply, gaugeRate, _root_.smul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_assoc]
    rfl

/-- **The curvature** of the bundle of quaternion algebras of a line bundle. -/
theorem gaugeCurvature_toQuaternionBundle (hk : x ∈ T.source k) (i j : Fin n) (p : ℍ[ℝ]) :
    L.toQuaternionBundle.gaugeCurvature k i j x p =
      L.gaugeCurvature k i j x • timesJ (Complex.I * partJ p) := by
  rw [gaugeCurvature_eq_smul
    (J := (timesJ ∘ₗ LinearMap.mulLeft ℝ Complex.I ∘ₗ partJ).toContinuousLinearMap)
    (fun i y => ?_) hk]
  · rfl
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [MetricBundle.gaugeForm_apply, gaugeRate, _root_.smul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_assoc]
    rfl

end FurtherProofs.InstantonKnot.LineBundle
