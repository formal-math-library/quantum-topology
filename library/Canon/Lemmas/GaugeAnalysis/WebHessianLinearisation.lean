/-
The extended Hessian as the linearisation of the gradient vector field and the gauge directions.
-/
import Canon.Lemmas.GaugeAnalysis.WebCovariance
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# The extended Hessian as a linearisation

Along the line `B + s b` the curvature has the velocity `d_B b`, so the second row of the
extended Hessian on 1-forms is the derivative of the gradient vector field `*F + V`.  The covariant
curl of a covariant derivative is the bracket with the curvature, so at a flat connection that row
kills the infinitesimal gauge transformations.

## Main results

* `GaugeAnalysis.hasDerivAt_curvature_line`, `GaugeAnalysis.hasDerivAt_vectorField_line`: the velocities
  along a line of connections.
* `GaugeAnalysis.extendedHessian_eq_deriv_vectorField`: the Hessian is the linearised vector field.
* `GaugeAnalysis.covCurl_covDeriv`: `d_B (d_B γ) = [F_B, γ]`.
* `GaugeAnalysis.extendedHessian_covDeriv_of_flat`: gauge directions at a flat connection.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M}

section General

variable {n : ℕ} {A : BifoldAtlas n I M S}

/-- The partial derivative of a point on a line of functions. -/
theorem pderiv_line {f h : Coord n → End3} {x : Coord n} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) (μ : Fin n) (s : ℝ) :
    pderiv μ (fun y => f y + s • h y) x = pderiv μ f x + s • pderiv μ h x := by
  have e : HasFDerivAt (fun y => f y + s • h y) (fderiv ℝ f x + s • fderiv ℝ h x) x :=
    hf.hasFDerivAt.add (hh.hasFDerivAt.const_smul s)
  simp only [pderiv, e.fderiv]
  rfl

variable {B b : FrameOneForm A} {i : A.Index} {x : Coord n}

/-- The curvature on the line `B + s b` is a quadratic polynomial in `s`, with linear term
`d_B b`. -/
theorem curvature_line (hB : ∀ μ, DifferentiableAt ℝ (fun y => B i y μ) x)
    (hb : ∀ μ, DifferentiableAt ℝ (fun y => b i y μ) x) (s : ℝ) (μ ν : Fin n) :
    curvature (B + s • b) i x μ ν = curvature B i x μ ν + s • covCurl B b i x μ ν +
      s ^ 2 • (b i x μ * b i x ν - b i x ν * b i x μ) := by
  show pderiv μ (fun y => B i y ν + s • b i y ν) x - pderiv ν (fun y => B i y μ + s • b i y μ) x +
      ((B i x μ + s • b i x μ) * (B i x ν + s • b i x ν) -
        (B i x ν + s • b i x ν) * (B i x μ + s • b i x μ)) = _
  have e₁ : ∀ a c : End3, (s • a) * c = s • (a * c) := fun a c =>
    ContinuousLinearMap.smul_comp s a c
  have e₂ : ∀ a c : End3, a * (s • c) = s • (a * c) := fun a c => a.comp_smul s c
  have e₃ : ∀ a : End3, s • s • a = (s * s) • a := fun a => smul_smul s s a
  rw [pderiv_line (hB ν) (hb ν), pderiv_line (hB μ) (hb μ)]
  simp only [curvature, covCurl, mul_add, add_mul, e₁, e₂, e₃, smul_sub, smul_add, pow_two]
  abel

/-- The velocity of the curvature on the line `B + s b` is the covariant curl `d_B b`. -/
theorem hasDerivAt_curvature_line (hB : ∀ μ, DifferentiableAt ℝ (fun y => B i y μ) x)
    (hb : ∀ μ, DifferentiableAt ℝ (fun y => b i y μ) x) (μ ν : Fin n) :
    HasDerivAt (fun s : ℝ => curvature (B + s • b) i x μ ν) (covCurl B b i x μ ν) 0 := by
  rw [funext fun s => curvature_line hB hb s μ ν]
  simpa [FlatModel.zero_smul_end] using!
    (((hasDerivAt_id (0 : ℝ)).smul_const (covCurl B b i x μ ν)).const_add
    (curvature B i x μ ν)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (b i x μ * b i x ν - b i x ν * b i x μ))

/-- The covariant curl of a covariant derivative is the bracket of the curvature with the
section. -/
theorem covCurl_covDeriv {γ : FrameZeroForm A} (hB : ∀ μ, DifferentiableAt ℝ (fun y => B i y μ) x)
    (hγ : ContDiffAt ℝ ∞ (γ i) x) (μ ν : Fin n) :
    covCurl B (covDeriv B γ) i x μ ν =
      curvature B i x μ ν * γ i x - γ i x * curvature B i x μ ν := by
  have dγ : DifferentiableAt ℝ (γ i) x := hγ.differentiableAt (by simp)
  have key : ∀ μ ν, pderiv μ (fun y => covDeriv B γ i y ν) x =
      pderiv μ (pderiv ν (γ i)) x +
        (pderiv μ (fun y => B i y ν) x * γ i x + B i x ν * pderiv μ (γ i) x -
          (pderiv μ (γ i) x * B i x ν + γ i x * pderiv μ (fun y => B i y ν) x)) := fun μ ν => by
    have d1 : DifferentiableAt ℝ (pderiv ν (γ i)) x := DifferentiableAt.clm_apply
      ((hγ.fderiv_right (m := (1 : WithTop ℕ∞)) (WithTop.coe_le_coe.2 le_top)).differentiableAt
        one_ne_zero) (differentiableAt_const _)
    have d2 : DifferentiableAt ℝ (fun y => B i y ν * γ i y) x := (hB ν).mul dγ
    have d3 : DifferentiableAt ℝ (fun y => γ i y * B i y ν) x := dγ.mul (hB ν)
    rw [← pderiv_mul_end (hB ν) dγ μ, ← pderiv_mul_end dγ (hB ν) μ]
    show fderiv ℝ (fun y => pderiv ν (γ i) y + (B i y ν * γ i y - γ i y * B i y ν)) x _ = _
    have d4 : HasFDerivAt (fun y => pderiv ν (γ i) y + (B i y ν * γ i y - γ i y * B i y ν))
        (fderiv ℝ (pderiv ν (γ i)) x + (fderiv ℝ (fun y => B i y ν * γ i y) x -
          fderiv ℝ (fun y => γ i y * B i y ν) x)) x :=
      d1.hasFDerivAt.add (d2.hasFDerivAt.sub d3.hasFDerivAt)
    rw [d4.fderiv]
    rfl
  simp only [covCurl, key]
  simp only [covDeriv, curvature, pderiv_comm hγ μ ν, mul_add, add_mul, mul_sub, sub_mul,
    mul_assoc]
  abel

end General

variable {A : BifoldAtlas 3 I M S} (g : BifoldMetric A) {P : BifoldBundle A}
  (L : SpinLift P (U \ (S ∪ w))) {B b : FrameOneForm A} {i : A.Index} {x : Coord 3}

/-- The vector field of the zero perturbation has the velocity `*d_B b` on the line `B + s b`. -/
theorem hasDerivAt_vectorField_line (hB : ∀ μ, DifferentiableAt ℝ (fun y => B i y μ) x)
    (hb : ∀ μ, DifferentiableAt ℝ (fun y => b i y μ) x) (μ : Fin 3) :
    HasDerivAt (fun s : ℝ => vectorField g ([] : Perturbation A U w) L (B + s • b) i x μ)
      (starTwo g (covCurl B b) i x μ) 0 := by
  have h : HasDerivAt (fun s : ℝ => (Real.sqrt (g.gram i x).det)⁻¹ •
      ∑ d, g.gram i x μ d • curvature (B + s • b) i x (d + 1) (d + 2))
      (starTwo g (covCurl B b) i x μ) 0 :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun d _ =>
      (hasDerivAt_curvature_line hB hb (d + 1) (d + 2)).fun_const_smul
        (g.gram i x μ d)).fun_const_smul _
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  show starTwo g (curvature (B + s • b)) i x μ + _ = _
  rw [FlatModel.gradient_nil_eq]
  exact add_zero _

/-- On 1-forms the second row of the extended Hessian is the derivative of the gradient vector
field. -/
theorem extendedHessian_eq_deriv_vectorField (hB : ∀ μ, DifferentiableAt ℝ (fun y => B i y μ) x)
    (hb : ∀ μ, DifferentiableAt ℝ (fun y => b i y μ) x) (μ : Fin 3) :
    (extendedHessian g ([] : Perturbation A U w) L B (0, b)).2 i x μ =
      deriv (fun s : ℝ => vectorField g ([] : Perturbation A U w) L (B + s • b) i x μ) 0 := by
  rw [(hasDerivAt_vectorField_line g L hB hb μ).deriv]
  have hd : Perturbation.gradientDeriv ([] : Perturbation A U w) g L B b = 0 := by
    funext j y ν
    simp [Perturbation.gradientDeriv, FlatModel.gradient_nil_eq]
  have hc : covDeriv B 0 i x μ = 0 := by
    simp [covDeriv, pderiv]
  show starTwo g (covCurl B b) i x μ + Perturbation.gradientDeriv _ g L B b i x μ -
    covDeriv B 0 i x μ = _
  rw [hd, hc]
  simp

/-- At a flat connection the second row of the extended Hessian kills the infinitesimal gauge
transformations `d_B γ`. -/
theorem extendedHessian_covDeriv_of_flat {γ : FrameZeroForm A}
    (hB : ∀ μ, DifferentiableAt ℝ (fun y => B i y μ) x) (hγ : ContDiffAt ℝ ∞ (γ i) x)
    (hF : ∀ μ ν, curvature B i x μ ν = 0) :
    (extendedHessian g ([] : Perturbation A U w) L B (0, covDeriv B γ)).2 i x = 0 := by
  funext μ
  have hd : Perturbation.gradientDeriv ([] : Perturbation A U w) g L B (covDeriv B γ) = 0 := by
    funext j y ν
    simp [Perturbation.gradientDeriv, FlatModel.gradient_nil_eq]
  have hc : covDeriv B 0 i x μ = 0 := by
    simp [covDeriv, pderiv]
  show starTwo g (covCurl B (covDeriv B γ)) i x μ + Perturbation.gradientDeriv _ g L B _ i x μ -
    covDeriv B 0 i x μ = 0
  rw [hd, hc]
  simp [starTwo, covCurl_covDeriv hB hγ, hF]

end GaugeAnalysis
