import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Bundle
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Density
import Canon.Lemmas.Manifold.DifferentialOperator.AdjointSymbol

/-!
# The `∂̄`-Laplacian is elliptic

The double commutator of the `∂̄`-Laplacian of a power of a positive line bundle with functions is a
multiplication. So it is a differential operator of order two on the vector bundle, and its symbol
at a covector is minus the square norm of the part of type `(0, 1)` for the metric of the positive
line bundle.

## Main definitions

* `FurtherTheory.Faithful.PositiveLine.lineLaplacian`: the operator on the vector bundle.
* `FurtherTheory.Faithful.PositiveLine.laplacianSymbol`: the square norm of a covector.

## Main results

* `FurtherTheory.Faithful.PositiveLine.isEllipticOperator_lineLaplacian`: it is elliptic.
-/

open MeasureTheory Filter Matrix Manifold
open scoped Manifold ContDiff ComplexConjugate ComplexOrder Topology

noncomputable section

namespace FurtherTheory.Faithful.PositiveLine

variable {n m : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {L : PositiveLine n m M P} (k : ℕ)

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] (ν : L.Density)

/-- The `∂̄`-Laplacian on the sections of the vector bundle. -/
def lineLaplacian : L.LineSections k →ₗ[ℝ] L.LineSections k :=
  (L.lineEquiv k).toLinearMap ∘ₗ (laplacian ν k).restrictScalars ℝ ∘ₗ
    (L.lineEquiv k).symm.toLinearMap

/-- The function that a smooth function is in the coordinates at a point. -/
def inChart (L : PositiveLine n m M P) (φ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (p : M) (z : Fin m → ℂ) : ℝ :=
  φ ((L.chart p).symm z)

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem contDiffAt_inChart (φ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) {p : M} {z : Fin m → ℂ}
    (hz : z ∈ (L.chart p).target) : ContDiffAt ℝ ∞ (L.inChart φ p) z :=
  ((φ.contMDiff.comp_contMDiffOn (L.contMDiffOn_symm p)).contDiffOn).contDiffAt
    ((L.chart p).open_target.mem_nhds hz)

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The values of a section of the vector bundle as complex numbers. -/
def value (L : PositiveLine n m M P) {k : ℕ} (s : L.LineSections k) (p : M) : ℂ :=
  s.1 p

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem value_smulFun (φ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (s : L.LineSections k) (p : M) :
    L.value (contMDiffSections.smulFun φ s) p = (φ p : ℂ) * L.value s p :=
  Complex.real_smul

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem value_commutatorFun (A : L.LineSections k →ₗ[ℝ] L.LineSections k)
    (φ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (s : L.LineSections k) (p : M) :
    L.value (commutatorFun A φ s) p =
      L.value (A (contMDiffSections.smulFun φ s)) p - (φ p : ℂ) * L.value (A s) p := by
  rw [← value_smulFun]
  rfl

theorem value_lineLaplacian (s : L.LineSections k) (p : M) :
    L.value (lineLaplacian k ν s) p = -weightedDiv (fun y => k * L.weight p y - ν.log p y)
      (dbarGrad (L.weight p) (L.coeff k (L.ofLine k (L.value s)) p)) (L.chart p p) :=
  (L.isField_grad k (L.ofLine_mem k s.2)).coeff_adjSection ν
    ((L.chart p).map_source (L.mem_source p))

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem coeff_ofLine_smulFun (φ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (s : L.LineSections k) (p : M) :
    L.coeff k (L.ofLine k (L.value (contMDiffSections.smulFun φ s))) p =
      fun z => (L.inChart φ p z : ℂ) * L.coeff k (L.ofLine k (L.value s)) p z := by
  funext z
  rw [coeff, coeff, ofLine, ofLine, value_smulFun, proj_lift, inChart, mul_assoc, mul_div_assoc]

/-- The double commutator of the Laplacian with two functions. -/
theorem value_commutatorFun_commutatorFun_lineLaplacian (φ ψ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (s : L.LineSections k) (p : M) :
    L.value (commutatorFun (commutatorFun (lineLaplacian k ν) φ) ψ s) p =
      -(dHol (dbarGrad (L.weight p) (fun z => (L.inChart ψ p z : ℂ)) (L.chart p p))
          (fun z => (L.inChart φ p z : ℂ)) (L.chart p p) +
        dHol (dbarGrad (L.weight p) (fun z => (L.inChart φ p z : ℂ)) (L.chart p p))
          (fun z => (L.inChart ψ p z : ℂ)) (L.chart p p)) * L.value s p := by
  have hz := (L.chart p).map_source (L.mem_source p)
  have hn := (L.chart p).open_target.mem_nhds hz
  have h := weightedDiv_dbarGrad_commutator (ψ := fun y => k * L.weight p y - ν.log p y)
    ((L.contDiffOn_weight p).contDiffAt hn) (L.posDef_levi p _ hz).isUnit
    (contDiffAt_ofReal_comp (contDiffAt_inChart φ hz))
    (contDiffAt_ofReal_comp (contDiffAt_inChart ψ hz))
    (((L.ofLine_mem k (s := L.value s) s.2).2 p).contDiffAt hn)
  have hφ : ∀ χ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯, L.inChart χ p (L.chart p p) = χ p := fun χ => by
    rw [inChart, (L.chart p).left_inv (L.mem_source p)]
  rw [hφ, hφ, L.coeff_ofLine_self k _ p] at h
  simp only [value_commutatorFun, value_lineLaplacian, coeff_ofLine_smulFun]
  linear_combination -h

/-- The Laplacian is a differential operator of order two. -/
theorem isDifferentialOperator_lineLaplacian :
    IsDifferentialOperator 2 (lineLaplacian k ν) := fun φ ψ =>
  isDifferentialOperator_of_pointwise (fun p => LinearMap.mulLeft ℝ
    (-(dHol (dbarGrad (L.weight p) (fun z => (L.inChart ψ p z : ℂ)) (L.chart p p))
          (fun z => (L.inChart φ p z : ℂ)) (L.chart p p) +
        dHol (dbarGrad (L.weight p) (fun z => (L.inChart φ p z : ℂ)) (L.chart p p))
          (fun z => (L.inChart ψ p z : ℂ)) (L.chart p p))))
    (value_commutatorFun_commutatorFun_lineLaplacian k ν φ ψ)

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem fderiv_inChart (φ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (p : M) (v : Fin m → ℂ) :
    fderiv ℝ (L.inChart φ p) (L.chart p p) v =
      (mvfderiv (𝓡 n) φ p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (L.chartDeriv p v) := by
  have hφ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) φ ((L.chart p).symm (L.chart p p)) :=
    φ.contMDiff.mdifferentiableAt (by simp)
  have h := mfderiv_comp (L.chart p p) hφ (L.mdifferentiableAt_symm p)
  have e : ∀ q, q = p → (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) φ q : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
      mvfderiv (𝓡 n) φ p := by
    rintro _ rfl
    rfl
  rw [← e _ ((L.chart p).left_inv (L.mem_source p)), ← mfderiv_eq_fderiv]
  exact congrArg (fun T : (Fin m → ℂ) →L[ℝ] ℝ => T v) h

/-- The principal symbol of the Laplacian. -/
def laplacianSymbol (L : PositiveLine n m M P) (p : M)
    (ξ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : ℂ :=
  dbarPairing (L.weight p) (fun z => (ξ (L.chartDeriv p z) : ℂ))
    (fun z => (ξ (L.chartDeriv p z) : ℂ)) (L.chart p p)

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem fderiv_ofReal {α : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ} (hα : DifferentiableAt ℝ α z)
    (v : Fin m → ℂ) : fderiv ℝ (fun y => (α y : ℂ)) z v = fderiv ℝ α z v := by
  have h : HasFDerivAt (fun y => (α y : ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ α z) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hα.hasFDerivAt
  rw [h.fderiv]
  rfl

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem fderiv_covector (p : M) (ξ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (z v : Fin m → ℂ) :
    fderiv ℝ (fun y => (ξ (L.chartDeriv p y) : ℂ)) z v = ξ (L.chartDeriv p v) := by
  have h : HasFDerivAt (fun y => ξ (L.chartDeriv p y)) (ξ ∘L L.chartDeriv p) z :=
    (ξ ∘L L.chartDeriv p).hasFDerivAt
  rw [fderiv_ofReal h.differentiableAt, h.fderiv]
  rfl

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem laplacianSymbol_ne_zero {p : M} {ξ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    L.laplacianSymbol p ξ ≠ 0 := by
  refine (dbarPairing_self_pos (L.posDef_levi p _ ((L.chart p).map_source (L.mem_source p)))
    fun h0 => hξ ?_).ne'
  ext v
  obtain ⟨w, rfl⟩ := (L.bijective_chartDeriv p).2 v
  have h1 : dBar w (fun z => (ξ (L.chartDeriv p z) : ℂ)) (L.chart p p) = 0 := by
    rw [dBar_eq_sum]
    exact Finset.sum_eq_zero fun c _ => (congrArg (_ • ·) (congrFun h0 c)).trans (smul_zero _)
  have h2 := congrArg Complex.re h1
  rw [dBar, wirtinger, fderiv_covector, fderiv_covector] at h2
  simpa using h2

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem dbarPairing_inChart {φ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯} {p : M}
    {ξ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hξ : ∀ v, fderiv ℝ (L.inChart φ p) (L.chart p p) v = ξ (L.chartDeriv p v)) :
    dbarPairing (L.weight p) (fun z => (L.inChart φ p z : ℂ)) (fun z => (L.inChart φ p z : ℂ))
      (L.chart p p) = L.laplacianSymbol p ξ := by
  have h : fderiv ℝ (fun z => (L.inChart φ p z : ℂ)) (L.chart p p) =
      fderiv ℝ (fun z => (ξ (L.chartDeriv p z) : ℂ)) (L.chart p p) := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_covector, fderiv_ofReal ((contDiffAt_inChart φ ((L.chart p).map_source
      (L.mem_source p))).differentiableAt (by simp)), hξ]
  simp only [laplacianSymbol, dbarPairing, dbarGrad, dBar, wirtinger, h]

/-- The Laplacian is elliptic. -/
theorem isEllipticOperator_lineLaplacian : IsEllipticOperator 2 (lineLaplacian k ν) := by
  refine ⟨isDifferentialOperator_lineLaplacian k ν, fun p ξ =>
    LinearMap.mulLeft ℝ (-L.laplacianSymbol p ξ), fun p φ hφ s => ?_, fun p ξ hξ => ?_⟩
  · have h1 : contMDiffSections.smulFun φ (contMDiffSections.smulFun φ s) =
        contMDiffSections.smulFun (φ ^ 2) s :=
      Subtype.ext (funext fun y => by simp [smul_smul, sq])
    have h2 := value_commutatorFun_commutatorFun_lineLaplacian k ν φ φ s p
    rw [dHol_dbarGrad_ofReal, dbarPairing_inChart (fderiv_inChart φ p), value_commutatorFun,
      value_commutatorFun, h1, hφ, Complex.ofReal_zero, zero_mul, zero_mul, sub_zero,
      sub_zero] at h2
    have h3 : L.value (lineLaplacian k ν (contMDiffSections.smulFun (φ ^ 2) s)) p =
        ((2 : ℕ).factorial : ℝ) • (-L.laplacianSymbol p (mvfderiv (𝓡 n) φ p) * L.value s p) := by
      rw [h2, Complex.real_smul]
      norm_num [Nat.factorial]
      ring
    exact h3
  · have h : -L.laplacianSymbol p ξ ≠ 0 := neg_ne_zero.2 (laplacianSymbol_ne_zero hξ)
    exact ⟨fun a b hab => mul_left_cancel₀ (M₀ := ℂ) h hab,
      fun b => ⟨(-L.laplacianSymbol p ξ)⁻¹ * (show ℂ from b), mul_inv_cancel_left₀ (G₀ := ℂ) h b⟩⟩

end FurtherTheory.Faithful.PositiveLine
