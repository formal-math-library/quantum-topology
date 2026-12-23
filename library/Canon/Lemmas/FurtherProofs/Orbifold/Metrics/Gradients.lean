/-
Metrics of an orbifold which are given by the gradients of functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stretch
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.LevelWeight

/-!
# Metrics and gradients

Let the frames of an orbifold be changed by multiples of the gradient of one function in the
direction of another one.  They are the frames of a metric if their orientation stays the same.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_stretch_gradients`: the metric.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}

/-- **Metrics given by gradients**: the frames are changed by multiples of the gradient of `f` in
the direction of the gradient of `g`. -/
theorem exists_stretch_gradients (T : MetricFrame I X n) {φ f g : X → ℝ} (hφ : IsSmoothFunction I φ)
    (hf : IsSmoothFunction I f) (hg : IsSmoothFunction I g)
    (h : ∀ x, 0 < 1 + φ x * ∑ i, T.frameDeriv i f x * T.frameDeriv i g x) :
    ∃ G : T.Stretch, ∀ x, G.toFun x = 1 + φ x • Matrix.vecMulVec (fun i => T.frameDeriv i f x)
      fun i => T.frameDeriv i g x := by
  refine ⟨⟨_, fun x => ?_, fun k i j => ?_⟩, fun x => rfl⟩
  · rw [← Matrix.smul_vecMulVec, Matrix.vecMulVec_eq Unit,
      Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, dotProduct_comm]
    exact h x
  · have h1 {u : X → ℝ} (hu : IsSmoothFunction I u) (y : Cover I X) (i : Fin n) :
        Manifold.frameDeriv (T.cover.gauge k) i (u ∘ proj) y =
          (T.cover.turn k y *ᵥ fun i => T.frameDeriv i u (proj y)) i := by
      simp only [← (hu.isDiffFunctionAt _).frameDeriv_proj]
      exact (map_sum (mfderiv I 𝓘(ℝ) (u ∘ proj) y) _ _).trans
        (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)
    have h2 (y : Cover I X) : (T.cover.turn k y * (1 + φ (proj y) • Matrix.vecMulVec
        (fun i => T.frameDeriv i f (proj y)) fun i => T.frameDeriv i g (proj y)) *
          (T.cover.turn k y)ᵀ) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j + φ (proj y) *
            (Manifold.frameDeriv (T.cover.gauge k) i (f ∘ proj) y *
              Manifold.frameDeriv (T.cover.gauge k) j (g ∘ proj) y) := by
      rw [h1 hf, h1 hg, Matrix.mul_add, Matrix.add_mul, mul_one, T.cover.turn_mul_transpose,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
        Matrix.vecMul_transpose]
      rfl
    have h3 {u : X → ℝ} (hu : IsSmoothFunction I u) (i : Fin n) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (Manifold.frameDeriv (T.cover.gauge k) i (u ∘ proj)) (T.cover.source k) := fun y hy =>
      (InstantonKnot.contMDiffAt_frameDeriv ((T.cover.isLocalFrameOn_gauge k).contMDiffAt
        (T.cover.isOpen_source k) hy i) hu.contMDiffAt).contMDiffWithinAt
    exact (contMDiffOn_const.add (hφ.contMDiffOn.mul ((h3 hf i).mul (h3 hg j)))).congr
      fun y _ => h2 y

end FurtherProofs.Orbifold.MetricFrame
