import Canon.Lemmas.FurtherTheory.Faithful.Operator.Deformation
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.KahlerForm

/-!
# The density of Hitchin's operator

A density whose logarithm has a negative multiple of the metric as Levi form gives Hitchin's
operator: this is the condition `IsHitchinDatum.ricci`.

## Main results

* `FurtherTheory.Faithful.hasFDerivAt_det`: the derivative of a determinant.
* `FurtherTheory.Faithful.IsKahlerForm.dbar_densityForm`: the condition on the density.
-/

open Filter Matrix Disproofs
open scoped Manifold Topology ContDiff ComplexOrder

noncomputable section

namespace FurtherTheory.Faithful

/-- **Jacobi's formula** for the derivative of a determinant. -/
theorem hasFDerivAt_det {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    [DecidableEq κ] {A : E → Matrix κ κ ℂ} {A' : Matrix κ κ (E →L[ℝ] ℂ)} {z : E}
    (hA : ∀ a c, HasFDerivAt (fun x => A x a c) (A' a c) z) :
    HasFDerivAt (fun x => (A x).det) (∑ b, ∑ c, (A z).adjugate b c • A' c b) z := by
  simp only [det_apply']
  refine (HasFDerivAt.fun_sum fun σ _ => (HasFDerivAt.finsetProd fun i _ =>
    hA (σ i) i).const_mul ((σ.sign : ℤ) : ℂ)).congr_fderiv ?_
  ext v
  have h1 : ∀ b, ∑ c, (A z).adjugate b c * A' c b v =
      ∑ σ : Equiv.Perm κ, ((σ.sign : ℤ) : ℂ) *
        ((∏ j ∈ Finset.univ.erase b, A z (σ j) j) * A' (σ b) b v) := fun b => by
    have h2 : ∑ c, (A z).adjugate b c * A' c b v = ((A z).updateCol b fun c => A' c b v).det := by
      rw [← cramer_apply, cramer_eq_adjugate_mulVec]
      rfl
    rw [h2, det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
    congr 2
    · exact Finset.prod_congr rfl fun j hj => updateCol_ne (Finset.ne_of_mem_erase hj)
    · exact updateCol_self
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, h1, Finset.mul_sum]
  rw [Finset.sum_comm]

variable {m r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  {J : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {Ω₀ : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {φ : M → ℝ}
  {c : OpenPartialHomeomorph M (Fin r → ℂ)} (hΩ : ∀ x v w, Ω x v w = 2 * Real.pi * Ω₀ x v w)

include hΩ

/-- The matrix of the curvature form is a multiple of the matrix of the metric. -/
theorem metricMatrix_chartForm (x : Fin r → ℂ) :
    metricMatrix (chartForm Ω c) x = Complex.I • kahlerMatrix (𝓡 m) Ω₀ c.symm x := by
  ext a b
  have h : ∀ v w, chartForm Ω c x v w = 2 * Real.pi * Ω₀ (c.symm x)
      (mfderiv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm x v) (mfderiv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm x w) :=
    fun v w => hΩ _ _ _
  simp only [metricMatrix, hermitianMatrix, typePart, h, Matrix.smul_apply, kahlerMatrix,
    Matrix.of_apply, smul_eq_mul]
  push_cast
  linear_combination ((Real.pi : ℂ) * Ω₀ (c.symm x)
      (mfderiv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm x (Pi.single a 1))
      (mfderiv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm x (Pi.single b 1))) * Complex.I_mul_I

variable [IsManifold (𝓡 m) ∞ M] (h : IsKahlerForm (𝓡 m) J Ω₀) (hφ : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ φ)
  {x : Fin r → ℂ} (hc : IsHolomorphicParam (𝓡 m) (fun x => J x) c.symm x)

include h hφ hc

/-- The connection form of a density is the derivative of its logarithm. -/
theorem IsKahlerForm.densityForm_eq (a : Fin r) :
    densityForm (chartForm Ω c) (fun x => φ (c.symm x)) a x =
      dHol (Pi.single a 1) (fun y => (logDensity (𝓡 m) Ω₀ φ c.symm y : ℂ)) x := by
  have hpos : ∀ᶠ y in 𝓝 x, (0 : ℂ) < (kahlerMatrix (𝓡 m) Ω₀ c.symm y).det :=
    hc.eventually.mono fun y hy => (h.posDef hy).det_pos
  obtain ⟨σ, hσ, -, hσ₀⟩ := h.exists_form
  have h1 := fun a b => (contDiffAt_kahlerMatrix hσ hσ₀ hc.contMDiffAt a b).differentiableAt
    (by simp)
  have h2 := hasFDerivAt_det fun a b => (h1 a b).hasFDerivAt
  have h3 : (fun y => ((kahlerMatrix (𝓡 m) Ω₀ c.symm y).det.re : ℂ)) =ᶠ[𝓝 x]
      fun y => (kahlerMatrix (𝓡 m) Ω₀ c.symm y).det :=
    hpos.mono fun y hy => (Complex.eq_re_of_ofReal_le hy.le).symm
  have hd : (kahlerMatrix (𝓡 m) Ω₀ c.symm x).det ≠ 0 := hpos.self_of_nhds.ne'
  have h4 : ContDiffAt ℝ ∞ (fun y => (Real.log (kahlerMatrix (𝓡 m) Ω₀ c.symm y).det.re : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (h.contDiffAt_log_det hc)
  have h5 : ContDiffAt ℝ ∞ (fun y => φ (c.symm y)) x :=
    (hφ.contMDiffAt.comp x hc.contMDiffAt.self_of_nhds).contDiffAt
  have h5' : ContDiffAt ℝ ∞ (fun y => (φ (c.symm y) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x h5
  have h6 : ∀ v, fderiv ℝ (fun y => (φ (c.symm y) : ℂ)) x v =
      (fderiv ℝ (fun y => φ (c.symm y)) x v : ℂ) := fun v => congrArg (fun L => L v)
    (Complex.ofRealCLM.hasFDerivAt.comp x (h5.differentiableAt (by simp)).hasFDerivAt).fderiv
  have h7 : DifferentiableAt ℝ (fun y => (kahlerMatrix (𝓡 m) Ω₀ c.symm y).det.re) x :=
    Complex.reCLM.differentiableAt.comp x h2.differentiableAt
  simp only [logDensity, Complex.ofReal_add]
  rw [dHol, wirtinger_add (h4.differentiableAt (by simp))
    (h5'.differentiableAt (by simp)),
    wirtinger_log h7 (Complex.pos_iff.1 hpos.self_of_nhds).1.ne', wirtinger_congr h3,
    show ((kahlerMatrix (𝓡 m) Ω₀ c.symm x).det.re : ℂ) = _ from h3.self_of_nhds]
  refine congrArg₂ (· + ·) ?_ ?_
  · have h8 : ∀ a b, ⇑(fderiv ℝ (fun y => metricMatrix (chartForm Ω c) y a b) x) = fun v =>
        Complex.I * fderiv ℝ (fun y => kahlerMatrix (𝓡 m) Ω₀ c.symm y a b) x v := fun a b => by
      simp only [metricMatrix_chartForm hΩ, Matrix.smul_apply, smul_eq_mul]
      rw [((h1 a b).hasFDerivAt.const_mul Complex.I).fderiv]
      rfl
    have h9 : (Complex.I • kahlerMatrix (𝓡 m) Ω₀ c.symm x)⁻¹ =
        -Complex.I • (kahlerMatrix (𝓡 m) Ω₀ c.symm x)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd), mul_neg,
        Complex.I_mul_I, neg_neg, one_smul]
    rw [wirtinger, h2.fderiv, metricMatrix_chartForm hΩ, h9, Matrix.inv_def,
      Ring.inverse_eq_inv', div_eq_inv_mul]
    simp only [h8, typePart, _root_.sum_apply, _root_.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    linear_combination (-(2⁻¹ : ℂ) * (kahlerMatrix (𝓡 m) Ω₀ c.symm x).det⁻¹ *
      (kahlerMatrix (𝓡 m) Ω₀ c.symm x).adjugate i j *
      (fderiv ℝ (fun y => kahlerMatrix (𝓡 m) Ω₀ c.symm y j i) x (Pi.single a 1) - Complex.I *
        fderiv ℝ (fun y => kahlerMatrix (𝓡 m) Ω₀ c.symm y j i) x
          (Complex.I • Pi.single a 1))) * Complex.I_mul_I
  · simp only [typePart, wirtinger, h6, smul_eq_mul]

/-- **The condition on the density** of Hitchin's operator. -/
theorem IsKahlerForm.dbar_densityForm {l : ℕ} (hl : levi (logDensity (𝓡 m) Ω₀ φ c.symm) x =
      (-2 * l : ℂ) • kahlerMatrix (𝓡 m) Ω₀ c.symm x) (a b : Fin r) :
    typePart Complex.I (fderiv ℝ (densityForm (chartForm Ω c) (fun x => φ (c.symm x)) a) x)
        (Pi.single b 1) =
      2 * Complex.I * l * metricMatrix (chartForm Ω c) x a b := by
  have h1 : densityForm (chartForm Ω c) (fun x => φ (c.symm x)) a =ᶠ[𝓝 x]
      dHol (Pi.single a 1) fun y => (logDensity (𝓡 m) Ω₀ φ c.symm y : ℂ) :=
    hc.eventually.mono fun y hy => h.densityForm_eq hΩ hφ hy a
  refine (wirtinger_congr h1).trans ((congrFun₂ hl a b).trans ?_)
  rw [metricMatrix_chartForm hΩ, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  linear_combination (-2 * l * kahlerMatrix (𝓡 m) Ω₀ c.symm x a b) * Complex.I_mul_I

end FurtherTheory.Faithful
