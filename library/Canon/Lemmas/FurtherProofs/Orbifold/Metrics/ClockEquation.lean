/-
The derivative of the anti-self-duality equation in the clock of the metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Contraction
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Clocks

/-!
# The equation for metrics with another clock

Let a four-dimensional orbifold have a time whose gradient has length one at a point, and let the
metrics of a family have other clocks, which are this time for one parameter.  At this parameter the
derivative of the self-dual part of a curvature at the point is minus the self-dual part of the
product of two one-forms: the differential of the derivative of the clock, and the curvature
contracted with the gradient of the time.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.hasDerivAt_frameDeriv`: derivatives along the frame and in
  a parameter commute.
* `FurtherProofs.Orbifold.MetricFrame.hasDerivAt_equation_of_isClock`: the derivative of the
  equation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.InstantonKnot (scalarPart scalarPart_apply symbolMatrix valueSymbol
  valueSymbol_apply)
open FurtherProofs.PropertyP (FormSpace rotated selfDual)

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {θ : Λ → X → ℝ} {l₀ : Λ}

/-- **Mixed derivatives.**  The derivatives of a function along the frame are differentiable in a
parameter, and their derivatives are those of the derivative in the parameter. -/
theorem hasDerivAt_frameDeriv {n : ℕ} (T : MetricFrame I X n)
    (hθ : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) ∞ fun z : Λ × Cover I X => θ z.1 (proj z.2)) (v : Λ)
    (i : Fin n) (x : X) : HasDerivAt (fun s : ℝ => T.frameDeriv i (θ (l₀ + s • v)) x)
      (T.frameDeriv i (fun y => fderiv ℝ (fun l => θ l y) l₀ v) x) 0 := by
  have h1 : ContMDiffAt (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) 2 (fun z : Λ × Cover I X => θ z.1 (proj z.2))
      (l₀, lift x) := hθ.contMDiffAt.of_le ENat.LEInfty.out
  have h2 := (InstantonKnot.differentiableAt_mvfderiv h1 (T.cover.frame i (lift x))).hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ => l₀ + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add l₀
  exact (h2.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by simp)).congr_deriv
    (InstantonKnot.fderiv_mvfderiv h1 v _)

variable {T : MetricFrame I X 4} {F : QuaternionBundle T} {t : X → ℝ} {G : Λ → T.Stretch}
  {a : X → FormSpace} {x : X}

/-- The derivative of the metrics. -/
private theorem hasDerivAt_toFun
    (hθ : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) ∞ fun z : Λ × Cover I X => θ z.1 (proj z.2))
    (h0 : θ l₀ = t) (hG : ∀ᶠ l in 𝓝 l₀, T.IsClock t (θ l) (G l) univ) (v : Λ)
    (hx : ∑ i, T.frameDeriv i t x ^ 2 = 1) (i j : Fin 4) :
    HasDerivAt (fun s : ℝ => (G (l₀ + s • v)).toFun x i j)
      (-(T.frameDeriv i (fun y => fderiv ℝ (fun l => θ l y) l₀ v) x * T.frameDeriv j t x)) 0 := by
  have h1 (k : Fin 4) := T.hasDerivAt_frameDeriv hθ v k x (l₀ := l₀)
  have h2 : ∑ k, T.frameDeriv k t x * T.frameDeriv k (θ (l₀ + (0 : ℝ) • v)) x = 1 := by
    simpa [h0, ← sq] using hx
  have h3 := (((HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
    (h1 k).const_mul (T.frameDeriv k t x)).inv (by rw [h2]; exact one_ne_zero)).mul
      (((h1 i).const_sub (T.frameDeriv i t x)).mul_const (T.frameDeriv j t x))).const_add
        ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j)
  refine (h3.congr_of_eventuallyEq ?_).congr_deriv ?_
  · have h4 : Tendsto (fun s : ℝ => l₀ + s • v) (𝓝 0) (𝓝 l₀) :=
      (Continuous.tendsto (by fun_prop) 0).trans_eq (by simp)
    filter_upwards [h4.eventually hG] with s hs
    rw [hs.toFun_eq (mem_univ x)]
    rfl
  · rw [Pi.inv_apply, h2]
    simp [h0]

/-- **The equation for metrics with another clock.** -/
theorem hasDerivAt_equation_of_isClock
    (hθ : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) ∞ fun z : Λ × Cover I X => θ z.1 (proj z.2))
    (h0 : θ l₀ = t) (hG : ∀ᶠ l in 𝓝 l₀, T.IsClock t (θ l) (G l) univ) (ha : F.IsConnection a)
    (v : Λ) (hx : ∑ i, T.frameDeriv i t x ^ 2 = 1) {w : FormSpace}
    (hw : w = ∑ k, T.frameDeriv k (fun y => fderiv ℝ (fun l => θ l y) l₀ v) x •
      valueSymbol ℍ[ℝ] k (F.contraction t a x)) :
    HasDerivAt (fun s : ℝ => F.theory.equation (G (l₀ + s • v)) a x) (scalarPart w - w) 0 := by
  have h1 (i : Fin 4) : ∑ k, T.frameDeriv k t x • F.curvature a k i x = F.contraction t a x i := by
    rw [QuaternionBundle.contraction, WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have h2 (i : Fin 4) : ∑ k, T.frameDeriv k t x • F.curvature a i k x =
      -F.contraction t a x i := by
    simp only [F.curvature_swap a i, smul_neg, Finset.sum_neg_distrib, h1]
  have h3 : (G (l₀ + (0 : ℝ) • v)).toFun x = 1 := by
    rw [zero_smul, add_zero]
    exact hG.self_of_nhds.toFun_eq_one (mem_univ x) fun i => by rw [h0]
  set d : Fin 4 → ℝ := fun k => T.frameDeriv k (fun y => fderiv ℝ (fun l => θ l y) l₀ v) x
  have h4 (i j : Fin 4) : HasDerivAt (fun s : ℝ => rotated ((G (l₀ + s • v)).toFun x)
      (fun j k => F.curvature a j k x) i j)
      (d j • F.contraction t a x i - d i • F.contraction t a x j) 0 := by
    have h5 := hasDerivAt_toFun hθ h0 hG v hx
    refine (HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ =>
      ((h5 i k).mul (h5 j l)).smul_const (F.curvature a k l x)).congr_deriv ?_
    simp only [h3]
    simp only [Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, add_smul,
      ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero, neg_smul, mul_smul, Finset.sum_neg_distrib,
      ← Finset.smul_sum, h1, h2, smul_neg, neg_neg]
    exact neg_add_eq_sub _ _
  have h5 (s : ℝ) (i : Fin 3) : F.theory.equation (G (l₀ + s • v)) a x i.succ =
      selfDual (rotated ((G (l₀ + s • v)).toFun x) fun j k => F.curvature a j k x) i := by
    rw [← funext₂ fun j k => F.curvature_stretch (G (l₀ + s • v)) (ha.1.isSmoothAt x) j k]
    rfl
  have h6 : HasDerivAt (fun (s : ℝ) (i : Fin 4) => F.theory.equation (G (l₀ + s • v)) a x i)
      (fun i => (scalarPart w - w) i) 0 := by
    refine hasDerivAt_pi.2 (Fin.cases ?_ fun i => ?_)
    · refine (hasDerivAt_const (0 : ℝ) (0 : ℍ[ℝ])).congr_deriv ?_
      rw [PiLp.sub_apply, scalarPart_apply]
      exact (sub_self _).symm
    · have h7 : (scalarPart w - w) i.succ =
          -(∑ k, d k • valueSymbol ℍ[ℝ] k (F.contraction t a x)) i.succ := by
        rw [PiLp.sub_apply, scalarPart_apply, hw]
        exact zero_sub _
      simp only [h5, h7]
      refine ((h4 _ _).add (h4 _ _)).congr_deriv ?_
      fin_cases i <;> simp [Fin.sum_univ_four, valueSymbol_apply, symbolMatrix] <;> abel
  exact (PiLp.hasFDerivAt_toLp 2 _).comp_hasDerivAt (0 : ℝ) h6

end FurtherProofs.Orbifold.MetricFrame
