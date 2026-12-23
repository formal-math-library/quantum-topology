/-
A value of the gradient vector field on a chart with the Euclidean metric.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# The gradient vector field on an eigenform of the curl

In a chart with the Euclidean metric the abelian components `c (cos (k x₂), -sin (k x₂), 0) J` are
an eigenform of the rotation with eigenvalue `k`, so the vector field `*F` multiplies them by `k`
and the downward flow decays like `exp (-k t)`.  This fixes the signs in the equation of a
trajectory and the cyclic order in the star.

## Main definitions

* `GaugeAnalysis.curlEigen`: the components.

## Main results

* `GaugeAnalysis.vectorField_curlEigen`: the eigenvalue.
* `GaugeAnalysis.flow_curlEigen`: the decaying family solves the equation of a trajectory, and the
  growing one does not.
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis

/-- The components `c (cos (k x₂), -sin (k x₂), 0) J`. -/
def curlEigen (c k : ℝ) (x : Coord 3) : Fin 3 → End3 :=
  fun μ => ![c * Real.cos (k * x 2), -(c * Real.sin (k * x 2)), 0] μ • generator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {P : BifoldBundle A}
  (L : SpinLift P (U \ (S ∪ w))) {i : A.Index}

/-- The partial derivatives of the components. -/
theorem pderiv_curlEigen (c k : ℝ) (x : Coord 3) (μ ν : Fin 3) :
    pderiv μ (fun y => curlEigen c k y ν) x =
      ((if μ = 2 then k else 0) *
        ![-(c * Real.sin (k * x 2)), -(c * Real.cos (k * x 2)), 0] ν) • generator := by
  have hp : HasFDerivAt (fun y : Coord 3 => k * y 2)
      (k • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul k
  fin_cases ν
  · have h : HasFDerivAt (fun y : Coord 3 => (c * Real.cos (k * y 2)) • generator) _ x :=
      (hp.cos.const_mul c).smul_const generator
    show pderiv μ (fun y : Coord 3 => (c * Real.cos (k * y 2)) • generator) x = _
    rw [pderiv, h.fderiv]
    fin_cases μ <;> (simp [zero_smul_end] <;> try module)
  · have h : HasFDerivAt (fun y : Coord 3 => (-(c * Real.sin (k * y 2))) • generator) _ x :=
      ((hp.sin.const_mul c).fun_neg).smul_const generator
    show pderiv μ (fun y : Coord 3 => (-(c * Real.sin (k * y 2))) • generator) x = _
    rw [pderiv, h.fderiv]
    fin_cases μ <;> (simp [zero_smul_end] <;> try module)
  · simp [pderiv, curlEigen, zero_smul_end]

/-- On the eigenform the vector field of the zero perturbation is multiplication by `k`. -/
theorem vectorField_curlEigen (hg : ∀ y, g.gram i y = 1) {B : FrameOneForm A} {c k : ℝ}
    (hB : ∀ y, B i y = curlEigen c k y) (x : Coord 3) (μ : Fin 3) :
    vectorField g ([] : Perturbation A U w) L B i x μ = k • B i x μ := by
  have hd : ∀ α β, pderiv α (fun y => B i y β) x =
      ((if α = 2 then k else 0) *
        ![-(c * Real.sin (k * x 2)), -(c * Real.cos (k * x 2)), 0] β) • generator := fun α β => by
    rw [show (fun y => B i y β) = fun y => curlEigen c k y β from funext fun y => by rw [hB]]
    exact pderiv_curlEigen c k x α β
  have hm : ∀ r t : ℝ, (r • generator) * (t • generator) = (r * t) • (generator * generator) :=
    fun r t => by
      rw [show (r • generator) * (t • generator) = r • (generator * t • generator) from
        ContinuousLinearMap.smul_comp _ _ _, show generator * t • generator =
        t • (generator * generator) from ContinuousLinearMap.comp_smul _ _ _, smul_smul]
  have hF : ∀ α β, curvature B i x α β =
      pderiv α (fun y => B i y β) x - pderiv β (fun y => B i y α) x := fun α β => by
    simp [curvature, hB, curlEigen, hm, mul_comm]
  show starTwo g (curvature B) i x μ + _ = _
  rw [gradient_nil_eq]
  simp only [starTwo, hg, hF, hd]
  simp only [hB]
  fin_cases μ <;>
    simp [curlEigen, Matrix.one_apply, zero_smul_end, smul_smul] <;> module

/-- The family `exp (-k t)` times the eigenform solves the equation of a trajectory; for `k ≠ 0`
the family `exp (k t)` times it does not, at the origin. -/
theorem flow_curlEigen (hg : ∀ y, g.gram i y = 1) {B B' : ℝ → FrameOneForm A} {k : ℝ}
    (hB : ∀ t y, B t i y = curlEigen (Real.exp (-(k * t))) k y)
    (hB' : ∀ t y, B' t i y = curlEigen (Real.exp (k * t)) k y) :
    (∀ t x μ, deriv (fun s => B s i x μ) t +
      vectorField g ([] : Perturbation A U w) L (B t) i x μ = 0) ∧
    (k ≠ 0 → deriv (fun s => B' s i 0 0) 0 +
      vectorField g ([] : Perturbation A U w) L (B' 0) i 0 0 ≠ 0) := by
  refine ⟨fun t x μ => ?_, fun hk h => ?_⟩
  · have hd : HasDerivAt (fun s => B s i x μ) (-k • B t i x μ) t := by
      have he : HasDerivAt (fun s : ℝ => Real.exp (-(k * s))) (Real.exp (-(k * t)) * -k) t :=
        (((hasDerivAt_id t).const_mul k).fun_neg.congr_deriv (by simp)).exp
      have e : (fun s => B s i x μ) = fun s =>
          (Real.exp (-(k * s))) • curlEigen 1 k x μ := funext fun s => by
        rw [hB]
        fin_cases μ <;> simp [curlEigen, smul_smul, smul_zero_end, zero_smul_end]
      rw [e]
      refine (he.smul_const (curlEigen 1 k x μ)).congr_deriv ?_
      rw [show B t i x μ = Real.exp (-(k * t)) • curlEigen 1 k x μ from congrFun e t]
      module
    rw [hd.deriv, vectorField_curlEigen L hg (hB t)]
    module
  · have hd : HasDerivAt (fun s => B' s i 0 0) (k • generator) 0 := by
      have he : HasDerivAt (fun s : ℝ => Real.exp (k * s)) k 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).exp
      have e : (fun s => B' s i 0 0) = fun s => Real.exp (k * s) • generator :=
        funext fun s => by simp [hB', curlEigen]
      rw [e]
      exact he.smul_const generator
    rw [hd.deriv, vectorField_curlEigen L hg (hB' 0)] at h
    simp only [hB', mul_zero, Real.exp_zero, curlEigen, PiLp.zero_apply, Real.cos_zero, mul_one,
      Matrix.cons_val_zero, one_smul] at h
    have := congrArg (fun f : End3 => f (EuclideanSpace.single 1 1) 2) h
    simp [generator, ofMatrix_apply] at this
    exact hk (by linarith)

end GaugeAnalysis
