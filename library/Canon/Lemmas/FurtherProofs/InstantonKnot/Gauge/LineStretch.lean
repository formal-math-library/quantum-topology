/-
Line bundles over a manifold with another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stretch

/-!
# Line bundles and changes of the metric

A line bundle over a manifold with frames is a line bundle over the manifold with another metric,
and so is the bundle of quaternion algebras which it gives.

## Main definition

* `FurtherProofs.InstantonKnot.LineBundle.stretch`: the line bundle over the other manifold.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.LineBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- A line bundle over a manifold with another metric. -/
def stretch (L : LineBundle T) (G : T.Stretch) : LineBundle (T.stretch G) where
  phase := L.phase
  measurable_phase := L.measurable_phase
  contMDiffOn_phase := L.contMDiffOn_phase
  rate k i x := ∑ j, G.toFun x i j * L.rate k j x
  contMDiffOn_rate k i := by
    have h (j : Fin n) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x =>
        (T.turn k x * G.toFun x * (T.turn k x)ᵀ) i j * ∑ l, T.turn k x j l * L.rate k l x)
          (T.source k) := (G.contMDiffOn k i j).mul (L.contMDiffOn_rate k j)
    refine (contMDiffOn_finsetSum (t := Finset.univ) fun j _ => h j).congr fun x _ => ?_
    have h1 := sum_mul_smul (T.turn k x * G.toFun x * (T.turn k x)ᵀ) (T.turn k x)
      (fun l => L.rate k l x) i
    rw [Matrix.mul_assoc, transpose_mul_of_mem (T.turn_mem k x), mul_one, sum_mul_smul] at h1
    exact h1
  frameDeriv_phase k l i x hk hl := by
    rw [frameDeriv_stretch]
    simp only [L.frameDeriv_phase k l _ x hk hl, ← Finset.sum_sub_distrib, ← mul_sub,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Complex.real_smul, mul_assoc]

variable (L : LineBundle T) (G : T.Stretch)

theorem toMetricBundle_stretch : (L.stretch G).toMetricBundle = L.toMetricBundle.stretch G := by
  simp only [toMetricBundle, MetricBundle.stretch, stretch, Finset.sum_smul, mul_smul]
  rfl

theorem toQuaternionBundle_stretch :
    (L.stretch G).toQuaternionBundle = L.toQuaternionBundle.stretch G := by
  simp only [toQuaternionBundle, QuaternionBundle.stretch, MetricBundle.stretch, stretch,
    Finset.sum_smul, mul_smul]
  rfl

end FurtherProofs.InstantonKnot.LineBundle
