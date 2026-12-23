/-
The logarithm of a determinant along complexified vectors.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Calculus
import Canon.Lemmas.Symplectic.NilpotentSlice.Regular
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The logarithm of a determinant

The derivative of the logarithm of the determinant of a family of matrices with positive determinant
is the trace of the logarithmic derivative of the family.

## Main result

* `FurtherTheory.Faithful.cderiv_log_det`
-/

open Complex Filter Topology
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ξ : X × X} {x : X}

/-- The derivative of a composite with a holomorphic map. -/
theorem cderiv_holomorphic_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {g : V → W} {f : X → V}
    (hg : DifferentiableAt ℂ g (f x)) (hf : DifferentiableAt ℝ f x) :
    cderiv ξ (fun y => g (f y)) x = fderiv ℂ g (f x) (cderiv ξ f x) := by
  have h : fderiv ℝ (fun y => g (f y)) x = _ :=
    ((hg.hasFDerivAt.restrictScalars ℝ).comp x hf.hasFDerivAt).fderiv
  simp [cderiv, h]

variable {m : ℕ} {G : X → Matrix (Fin m) (Fin m) ℂ}

/-- The determinant is a holomorphic function. -/
theorem differentiable_det : Differentiable ℂ (Matrix.det : Matrix (Fin m) (Fin m) ℂ → ℂ) := by
  have h : ∀ i j, ContDiff ℂ 1 fun Y : Matrix (Fin m) (Fin m) ℂ => Y i j := fun i j =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).contDiff
  simp only [funext fun Y : Matrix (Fin m) (Fin m) ℂ => Matrix.det_apply' Y]
  exact (ContDiff.sum fun σ _ => contDiff_const.mul
    (contDiff_prod fun i _ => h _ _)).differentiable one_ne_zero

/-- The derivative of the determinants of a family is the trace against the adjugate. -/
theorem cderiv_det (hG : DifferentiableAt ℝ G x) :
    cderiv ξ (fun y => (G y).det) x = ((G x).adjugate * cderiv ξ G x).trace := by
  rw [cderiv_holomorphic_comp (differentiable_det _) hG]
  have h1 : HasDerivAt (fun s : ℂ => G x + s • cderiv ξ G x) (cderiv ξ G x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (cderiv ξ G x)).const_add (G x)
  exact ((differentiable_det (G x)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h1
    (by simp)).unique (Symplectic.NilpotentSlice.hasDerivAt_det_add_smul _ _)

/-- **The derivative of the logarithm of the determinant.** -/
theorem cderiv_log_det (hG : DifferentiableAt ℝ G x)
    (h : ∀ᶠ y in 𝓝 x, 0 < (G y).det.re ∧ (G y).det.im = 0) :
    cderiv ξ (fun y => (Real.log (G y).det.re : ℂ)) x = ((G x)⁻¹ * cderiv ξ G x).trace := by
  have e : (fun y => (Real.log (G y).det.re : ℂ)) =ᶠ[𝓝 x] fun y => Complex.log (G y).det := by
    filter_upwards [h] with y hy
    rw [Complex.ofReal_log hy.1.le]
    exact congrArg _ (Complex.ext rfl hy.2.symm)
  have h1 : (G x).det ∈ slitPlane := .inl h.self_of_nhds.1
  have h2 : DifferentiableAt ℝ (fun y => (G y).det) x :=
    ((differentiable_det (G x)).restrictScalars ℝ).comp x hG
  have h3 := (Complex.hasStrictDerivAt_log h1).hasDerivAt.hasFDerivAt
  refine (cderiv_congr e).trans
    ((cderiv_holomorphic_comp (f := fun y => (G y).det) h3.differentiableAt h2).trans ?_)
  rw [cderiv_det hG, h3.fderiv, Matrix.inv_def]
  simp [mul_comm]

end FurtherTheory.Faithful
