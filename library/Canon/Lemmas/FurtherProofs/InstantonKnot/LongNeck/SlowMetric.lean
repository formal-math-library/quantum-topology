/-
Riemannian metrics for which the time on a neck runs slower.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family
import Mathlib.Analysis.Matrix.PosDef

/-!
# Slower times

Let a function on a manifold have a gradient of length at most one.  The metric is changed in the
direction of the gradient so that the function runs slower by a factor which depends on its value.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.gradientSq`: the square of a gradient, as a matrix.
* `FurtherProofs.InstantonKnot.MetricFrame.IsNeckTime.slowed`: the new metric.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsNeckTime.isSmoothFamily_slowed`: smooth families of
  these metrics.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold
open FurtherProofs.PropertyP (frameDeriv_comp_real)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
  {j : OpenPartialHomeomorph L M} {σ : M → ℝ} {s : L → ℝ}

/-- The square of the gradient of a function, as a matrix in the frames. -/
def gradientSq (T : MetricFrame I M n) (σ : M → ℝ) (x : M) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (fun i => frameDeriv T.frame i σ x) fun i => frameDeriv T.frame i σ x

/-- The square of the gradient in a gauge. -/
private theorem turn_mul_gradientSq (k : T.Index) (x : M) (i j : Fin n) :
    (T.turn k x * T.gradientSq σ x * (T.turn k x)ᵀ) i j =
      frameDeriv (T.gauge k) i σ x * frameDeriv (T.gauge k) j σ x := by
  have h (i : Fin n) : frameDeriv (T.gauge k) i σ x =
      (T.turn k x *ᵥ fun i => frameDeriv T.frame i σ x) i :=
    (map_sum (mfderiv I 𝓘(ℝ) σ x) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)
  rw [gradientSq, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, h, h]
  rfl

/-- The squares of the gradients on two manifolds which are identified. -/
theorem IsIdentification.gradientSq_eq (h : T'.IsIdentification T j) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hs : ContMDiff I' 𝓘(ℝ) ∞ s) {δ c : ℝ} (hδ : δ * δ = 1) {x : L} (hx : x ∈ j.source)
    (hσs : σ ∘ j =ᶠ[𝓝 x] fun y => δ * s y + c) : T.gradientSq σ (j x) = T'.gradientSq s x := by
  have h1 : HasDerivAt (fun t => δ * t + c) δ (s x) := by
    simpa using ((hasDerivAt_id (s x)).const_mul δ).add_const c
  have h2 (i : Fin n) : frameDeriv T.frame i σ (j x) = δ * frameDeriv T'.frame i s x := by
    have h3 := frameDeriv_comp_real (e := T'.frame) h1.differentiableAt
      (hs.mdifferentiableAt (by simp)) i
    rw [h1.deriv] at h3
    rw [← h.frameDeriv_comp hx i (hσ.mdifferentiableAt (by simp)), frameDeriv, hσs.mfderiv_eq]
    exact h3
  ext i k
  simp only [gradientSq, Matrix.vecMulVec_apply, h2]
  linear_combination frameDeriv T'.frame i s x * frameDeriv T'.frame k s x * hδ

/-- Matrices between the identity and the square of a vector of length at most one. -/
private theorem posDef_one_add {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 ≤ 1) {c : ℝ} (hc : 0 < c) :
    (1 + (c - 1) • Matrix.vecMulVec v v).PosDef := by
  have h1 : (Matrix.vecMulVec v v).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star v
  rcases le_or_gt 1 c with h2 | h2
  · exact Matrix.PosDef.one.add_posSemidef (h1.smul (sub_nonneg.2 h2))
  · have h3 : (1 - Matrix.vecMulVec v v).PosSemidef := by
      refine .of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub h1.isHermitian) fun x => ?_
      have h3 : star x ⬝ᵥ (1 - Matrix.vecMulVec v v) *ᵥ x = ∑ i, x i ^ 2 - (∑ i, v i * x i) ^ 2 := by
        rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
          Matrix.vecMulVec_mulVec]
        simp only [dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
          ← mul_assoc, ← Finset.sum_mul, pow_two]
        simp only [mul_comm (x _)]
      rw [h3]
      have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v x
      have h5 : 0 ≤ ∑ i, x i ^ 2 := by positivity
      nlinarith
    have h4 : 1 + (c - 1) • Matrix.vecMulVec v v =
        c • 1 + (1 - c) • (1 - Matrix.vecMulVec v v) := by
      module
    rw [h4]
    exact (Matrix.PosDef.one.smul hc).add_posSemidef (h3.smul (sub_nonneg.2 h2.le))

namespace IsNeckTime

variable (h : T.IsNeckTime σ) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (h0 : ∀ t, 0 < p t)
include h

theorem posDef_one_add {c : ℝ} (hc : 0 < c) (x : M) : (1 + (c - 1) • T.gradientSq σ x).PosDef :=
  MetricFrame.posDef_one_add (h.sum_sq_frameDeriv_le x) hc

/-- The matrices of metrics for which the times run slower. -/
private theorem contMDiffOn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P → ℝ → ℝ}
    (hp : ContDiff ℝ ∞ fun q : P × ℝ => p q.1 q.2) (k : T.Index) (i j : Fin n) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ (fun z : P × M => (T.turn k z.2 *
      (1 + (p z.1 (σ z.2) - 1) • T.gradientSq σ z.2) * (T.turn k z.2)ᵀ) i j)
        (univ ×ˢ T.source k) := by
  have h1 (x : M) (c : ℝ) : (T.turn k x * (1 + (c - 1) • T.gradientSq σ x) * (T.turn k x)ᵀ) i j =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j +
        (c - 1) * (frameDeriv (T.gauge k) i σ x * frameDeriv (T.gauge k) j σ x) := by
    rw [Matrix.mul_add, Matrix.add_mul, mul_one, T.turn_mul_transpose, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, turn_mul_gradientSq, smul_eq_mul]
  simp only [h1]
  have h2 (i : Fin n) : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞
      (fun z : P × M => frameDeriv (T.gauge k) i σ z.2) (univ ×ˢ T.source k) := fun z hz =>
    ((contMDiffAt_frameDeriv ((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hz.2 i)
      h.contMDiff.contMDiffAt).comp z contMDiffAt_snd).contMDiffWithinAt
  have h3 : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ fun z : P × M => p z.1 (σ z.2) :=
    hp.contMDiff.comp (contMDiff_fst.prodMk_space (h.contMDiff.comp contMDiff_snd))
  exact contMDiffOn_const.add ((h3.sub contMDiff_const).contMDiffOn.mul ((h2 i).mul (h2 j)))

/-- **The metric for which the time runs slower**, by the factor `p`: lengths in its direction are
divided by `p`. -/
def slowed : T.Stretch where
  toFun x := 1 + (p (σ x) - 1) • T.gradientSq σ x
  det_pos x := (h.posDef_one_add (h0 _) x).det_pos
  contMDiffOn k i j := (h.contMDiffOn (P := ℝ) (p := fun _ => p) (hp.comp contDiff_snd) k i j).comp
    (f := fun x : M => ((0 : ℝ), x)) (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun _ hx => ⟨mem_univ _, hx⟩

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
  fun k i j => h.contMDiffOn hp k i j

end IsNeckTime

end FurtherProofs.InstantonKnot.MetricFrame
