/-
The given frames of a bundle as the frames of a metric with respect to another one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Regauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Relative

/-!
# The given frames with respect to another metric

A bundle with the frames of a second metric, taken back to those of the first one, is the given
bundle.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.stretch_relative_one`
-/

open scoped Manifold ContDiff Matrix
open Set Manifold

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T)

private theorem sigma_eq {f : Fin n → ∀ x : M, TangentSpace I x} (hf : f = T.frame)
    (h : ∀ k, IsLocalFrameOn I E ∞ (fun i x => ∑ j, T.turn k x i j • f j x) (T.source k))
    (F' : QuaternionBundle { T with frame := f, isLocalFrameOn := h }) (ht : F'.turn = F.turn)
    (hg : F'.form = F.form) :
    (⟨_, F'⟩ : Σ T : MetricFrame I M n, QuaternionBundle T) = ⟨T, F⟩ := by
  subst hf
  refine congrArg (Sigma.mk T) ?_
  obtain ⟨⟨t, _, _, g, _, _, _⟩, _, _⟩ := F
  obtain ⟨⟨t', _, _, g', _, _, _⟩, _, _⟩ := F'
  obtain rfl : t' = t := ht
  obtain rfl : g' = g := hg
  rfl

private theorem sum_relative_one (G : T.Stretch) {V : Type*} [AddCommGroup V] [Module ℝ V] (x : M)
    (v : Fin n → V) (i : Fin n) :
    ∑ l, (G.relative 1).toFun x i l • ∑ j, G.toFun x l j • v j = v i := by
  rw [← sum_mul_smul, G.relative_toFun_mul]
  show ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j • v j = v i
  simp [Matrix.one_apply]

/-- The bundle in the frames of the metric `G`, and back in the given ones. -/
theorem QuaternionBundle.stretch_relative_one (G : T.Stretch) :
    (⟨_, (F.stretch G).stretch (G.relative 1)⟩ : Σ T : MetricFrame I M n, QuaternionBundle T) =
      ⟨T, F⟩ :=
  sigma_eq F (funext₂ fun i x => sum_relative_one G x _ i) _ _ rfl
    (funext₃ fun _ i x => sum_relative_one G x _ i)

end FurtherProofs.InstantonKnot
