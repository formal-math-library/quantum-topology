/-
Riemannian metrics on orbifolds for which the time on a neck runs slower.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SlowMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stretch
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Family
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.LevelWeight

/-!
# Slower times on orbifolds

Let a function on an orbifold have a gradient of length at most one.  The metric is changed in the
direction of the gradient so that the function runs slower by a factor which depends on its value.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.gradientSq`: the square of a gradient, as a matrix.
* `FurtherProofs.Orbifold.MetricFrame.IsNeckTime.slowed`: the new metric.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsNeckTime.isSmoothFamily_slowed`: smooth families of
  these metrics.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {σ : M → ℝ}

/-- The square of the gradient of a function, as a matrix in the frames. -/
def gradientSq (T : MetricFrame I M n) (σ : M → ℝ) (x : M) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (fun i => T.frameDeriv i σ x) fun i => T.frameDeriv i σ x

/-- The squares of the gradients on two orbifolds which are identified. -/
theorem IsIdentification.gradientSq_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L] {T' : MetricFrame I' L n}
    {j : OpenPartialHomeomorph L M} {s : L → ℝ} (h : T'.IsIdentification T j)
    (hσ : IsSmoothFunction I σ) (hs : IsSmoothFunction I' s) {δ c : ℝ} (hδ : δ * δ = 1) {x : L}
    (hx : x ∈ j.source) (hσs : σ ∘ j =ᶠ[𝓝 x] fun y => δ * s y + c) :
    T.gradientSq σ (j x) = T'.gradientSq s x := by
  have h1 : HasDerivAt (fun t => δ * t + c) δ (s x) := by
    simpa using ((hasDerivAt_id (s x)).const_mul δ).add_const c
  have h2 (i : Fin n) : T.frameDeriv i σ (j x) = δ * T'.frameDeriv i s x := by
    rw [← h.frameDeriv_comp hx i (hσ.isDiffFunctionAt _), T'.frameDeriv_congr i hσs,
      T'.frameDeriv_comp_real i (p := fun t => δ * t + c) h1.differentiableAt
        (hs.isDiffFunctionAt x), h1.deriv]
  ext i k
  simp only [gradientSq, Matrix.vecMulVec_apply, h2]
  linear_combination T'.frameDeriv i s x * T'.frameDeriv k s x * hδ

namespace IsNeckTime

variable [I.Boundaryless] (h : T.IsNeckTime σ) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (h0 : ∀ t, 0 < p t)
include h

/-- The squares of the gradients on the manifold over the orbifold. -/
theorem gradientSq_proj (y : Cover I M) :
    T.cover.gradientSq (σ ∘ proj) y = T.gradientSq σ (proj y) := by
  ext i k
  simp only [gradientSq, InstantonKnot.MetricFrame.gradientSq, Matrix.vecMulVec_apply,
    (h.contMDiff.isDiffFunctionAt _).frameDeriv_proj]

/-- The time on the manifold over the orbifold. -/
theorem comp_proj : T.cover.IsNeckTime (σ ∘ proj) where
  contMDiff := h.contMDiff
  sum_sq_frameDeriv_le y := by
    simpa only [(h.contMDiff.isDiffFunctionAt _).frameDeriv_proj]
      using h.sum_sq_frameDeriv_le (proj y)

theorem posDef_one_add {c : ℝ} (hc : 0 < c) (x : M) : (1 + (c - 1) • T.gradientSq σ x).PosDef :=
  h.comp_proj.posDef_one_add hc (lift x)

/-- **The metric for which the time runs slower**, by the factor `p`: lengths in its direction are
divided by `p`. -/
def slowed : T.Stretch where
  toFun x := 1 + (p (σ x) - 1) • T.gradientSq σ x
  det_pos x := (h.posDef_one_add (h0 _) x).det_pos
  contMDiffOn k i j := by
    have h1 := (h.comp_proj.slowed hp h0).contMDiffOn k i j
    simp only [InstantonKnot.MetricFrame.IsNeckTime.slowed_toFun, h.gradientSq_proj] at h1
    exact h1

theorem slowed_toFun (x : M) :
    (h.slowed hp h0).toFun x = 1 + (p (σ x) - 1) • T.gradientSq σ x := rfl

theorem posDef_slowed (x : M) : ((h.slowed hp h0).toFun x).PosDef := h.posDef_one_add (h0 _) x

/-- Where the time has the speed one the metric does not change. -/
theorem slowed_eq_one {x : M} (hx : p (σ x) = 1) : (h.slowed hp h0).toFun x = 1 := by
  rw [slowed_toFun, hx, sub_self, zero_smul, add_zero]

/-- **Smooth families** of metrics for which the time runs slower. -/
theorem isSmoothFamily_slowed {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P → ℝ → ℝ}
    (hp : ContDiff ℝ ∞ fun q : P × ℝ => p q.1 q.2) (hp' : ∀ a, ContDiff ℝ ∞ (p a))
    (h0 : ∀ a t, 0 < p a t) : IsSmoothFamily fun a => h.slowed (hp' a) (h0 a) :=
  fun k i j => (h.comp_proj.isSmoothFamily_slowed hp hp' h0 k i j).congr fun z _ =>
    congrArg (fun c => (T.cover.turn k z.2 * (1 + (p z.1 (σ (proj z.2)) - 1) • c) *
      (T.cover.turn k z.2)ᵀ) i j) (h.gradientSq_proj z.2).symm

end IsNeckTime

end FurtherProofs.Orbifold.MetricFrame
