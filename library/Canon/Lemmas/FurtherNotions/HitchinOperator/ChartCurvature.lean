/-
The curvature of a Kähler form in complex coordinates.
-/
import Canon.Lemmas.FurtherNotions.HitchinOperator.Christoffel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Trace

/-!
# The curvature of a Kähler form in complex coordinates

The curvature of the Levi-Civita connection `d + Γ` of a Kähler form is complex linear, and the
trace of its product with `√-1` is a second derivative of the logarithm of the determinant of the
metric.

## Main definitions and results

* `FurtherNotions.HitchinOperator.chartCov`: the covariant derivative of vector fields.
* `FurtherNotions.HitchinOperator.chartCurvature`: the curvature.
* `FurtherNotions.HitchinOperator.IsKahlerFormOn.chartCov_commutator`: it is the curvature.
* `FurtherNotions.HitchinOperator.IsKahlerFormOn.trace_chartCurvature`: the trace.
-/

open Filter FurtherTheory.Faithful
open scoped Topology ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherNotions.HitchinOperator

variable {κ : Type*} [Fintype κ]

section Trace

variable [DecidableEq κ]

/-- The trace of the product of a complex linear map with `√-1`, over the real numbers. -/
theorem trace_mulI_comp {L : (κ → ℂ) →L[ℝ] κ → ℂ}
    (hL : ∀ v, L (Complex.I • v) = Complex.I • L v) :
    LinearMap.trace ℝ (κ → ℂ) (mulI κ ∘L L).toLinearMap =
      -2 * (∑ a, L (Pi.single a 1) a).im := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basis fun _ : κ => Complex.basisOneI), Matrix.trace,
    Fintype.sum_sigma, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : (Pi.single a Complex.I : κ → ℂ) = Complex.I • Pi.single a 1 := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  simp only [Fin.sum_univ_two, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basis_apply,
    Pi.basis_repr, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  simp [h1, hL]
  ring

end Trace

variable (B : (κ → ℂ) → (κ → ℂ) →L[ℝ] (κ → ℂ) →L[ℝ] ℝ)

/-- The covariant derivative of the field `Y` along the field `X`. -/
def chartCov (X Y : (κ → ℂ) → κ → ℂ) (x : κ → ℂ) : κ → ℂ :=
  fderiv ℝ Y x (X x) + christoffel B x (X x) (Y x)

/-- The curvature of the connection `d + Γ`. -/
def chartCurvature (z u v : κ → ℂ) : (κ → ℂ) →L[ℝ] κ → ℂ :=
  fderiv ℝ (christoffel B) z u v - fderiv ℝ (christoffel B) z v u +
    (christoffel B z u ∘L christoffel B z v - christoffel B z v ∘L christoffel B z u)

variable {B} {U : Set (κ → ℂ)} (h : IsKahlerFormOn B U) {z : κ → ℂ} (hz : z ∈ U)

namespace IsKahlerFormOn

include h hz

/-- **The curvature** is the commutator of the covariant derivatives. -/
theorem chartCov_commutator {X Y Z : (κ → ℂ) → κ → ℂ} (hX : ContDiffAt ℝ ∞ X z)
    (hY : ContDiffAt ℝ ∞ Y z) (hZ : ContDiffAt ℝ ∞ Z z) :
    chartCov B X (chartCov B Y Z) z - chartCov B Y (chartCov B X Z) z -
      chartCov B (fun _ => fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z)) Z z =
        chartCurvature B z (X z) (Y z) (Z z) := by
  have hΓ : HasFDerivAt (christoffel B) (fderiv ℝ (christoffel B) z) z :=
    ((h.contDiffOn_christoffel.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have hd : ∀ {Y : (κ → ℂ) → κ → ℂ}, ContDiffAt ℝ ∞ Y z → HasFDerivAt Y (fderiv ℝ Y z) z :=
    fun hY => (hY.differentiableAt (by simp)).hasFDerivAt
  have hd2 : HasFDerivAt (fderiv ℝ Z) (fderiv ℝ (fderiv ℝ Z) z) z :=
    ((hZ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h1 : ∀ {Y : (κ → ℂ) → κ → ℂ}, ContDiffAt ℝ ∞ Y z → ∀ u,
      fderiv ℝ (chartCov B Y Z) z u = fderiv ℝ (fderiv ℝ Z) z u (Y z) +
        fderiv ℝ Z z (fderiv ℝ Y z u) + (fderiv ℝ (christoffel B) z u (Y z) (Z z) +
          christoffel B z (fderiv ℝ Y z u) (Z z) + christoffel B z (Y z) (fderiv ℝ Z z u)) :=
    fun {Y} hY u => by
      have h2 : HasFDerivAt (chartCov B Y Z) _ z :=
        (hd2.clm_apply (hd hY)).add ((hΓ.clm_apply (hd hY)).clm_apply (hd hZ))
      rw [h2.fderiv]
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
      abel
  have h3 := (hZ.of_le (m := ((2 : ℕ∞) : WithTop ℕ∞))
    (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp) (X z) (Y z)
  change fderiv ℝ (chartCov B Y Z) z (X z) + christoffel B z (X z) (chartCov B Y Z z) -
    (fderiv ℝ (chartCov B X Z) z (Y z) + christoffel B z (Y z) (chartCov B X Z z)) - _ = _
  rw [h1 hY, h1 hX, h3]
  simp only [chartCov, chartCurvature, map_sub, map_add, add_apply, sub_apply,
    ContinuousLinearMap.comp_apply]
  abel

/-- The derivatives of the Christoffel symbols are complex linear. -/
theorem fderiv_christoffel_smul_I (u v w : κ → ℂ) :
    fderiv ℝ (christoffel B) z u v (Complex.I • w) =
      Complex.I • fderiv ℝ (christoffel B) z u v w := by
  have hΓ : HasFDerivAt (christoffel B) (fderiv ℝ (christoffel B) z) z :=
    ((h.contDiffOn_christoffel.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have h1 := fun w => (hΓ.clm_apply (hasFDerivAt_const v z)).clm_apply (hasFDerivAt_const w z)
  have h2 : (fun x => christoffel B x v (Complex.I • w)) =ᶠ[𝓝 z]
      fun x => mulI κ (christoffel B x v w) :=
    eventually_of_mem (h.isOpen.mem_nhds hz) fun x hx => h.christoffel_smul_I hx v w
  have h3 := congrArg (fun L : (κ → ℂ) →L[ℝ] κ → ℂ => L u)
    (((h1 (Complex.I • w)).congr_of_eventuallyEq h2.symm).unique
      ((mulI κ).hasFDerivAt.comp z (h1 w)))
  simpa using h3

/-- The curvature is complex linear. -/
theorem chartCurvature_smul_I (u v w : κ → ℂ) :
    chartCurvature B z u v (Complex.I • w) = Complex.I • chartCurvature B z u v w := by
  simp only [chartCurvature, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    h.fderiv_christoffel_smul_I hz, h.christoffel_smul_I hz, smul_add, smul_sub]

section Contraction

variable [DecidableEq κ]

/-- The derivatives of the matrix of the form. -/
theorem fderiv_metricMatrix (b c : κ) (v : κ → ℂ) :
    fderiv ℝ (fun x => metricMatrix B x b c) z v = 2⁻¹ *
      ((fderiv ℝ B z v (Pi.single b 1) (Pi.single c 1) : ℂ) +
        Complex.I * (fderiv ℝ B z v (Pi.single b 1) (Complex.I • Pi.single c 1) : ℂ)) := by
  have h1 : ∀ w w' : κ → ℂ, HasFDerivAt (fun x => (B x w w' : ℂ)) _ z := fun w w' =>
    Complex.ofRealCLM.hasFDerivAt.comp z
      (((h.differentiableAt hz).hasFDerivAt.clm_apply (hasFDerivAt_const w z)).clm_apply
        (hasFDerivAt_const w' z))
  have h2 : HasFDerivAt (fun x => metricMatrix B x b c) _ z :=
    ((h1 _ _).add ((h1 _ _).const_mul Complex.I)).const_mul (2⁻¹ : ℂ)
  rw [h2.fderiv]
  simp [mul_add]

/-- The Christoffel symbols on the frame, contracted with the matrix of the form. -/
theorem sum_christoffel_mul (a b c : κ) :
    ∑ e, christoffel B z (Pi.single a 1) (Pi.single b 1) e * metricMatrix B z e c =
      typePart (-Complex.I) (fderiv ℝ (fun x => metricMatrix B x b c) z) (Pi.single a 1) := by
  rw [metricMatrix, sum_mul_hermitianMatrix (h.invariant z hz), typePart, typePart,
    h.fderiv_metricMatrix hz, h.fderiv_metricMatrix hz, h.form_christoffel hz,
    h.form_christoffel hz, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  push_cast
  linear_combination ((4⁻¹ : ℂ) * (fderiv ℝ B z (Complex.I • Pi.single a 1) (Pi.single b 1)
    (Complex.I • Pi.single c 1) : ℂ)) * Complex.I_mul_I

/-- **The contraction of the Christoffel symbols** is the derivative of the logarithm of the
determinant of the matrix of the form. -/
theorem sum_christoffel (v : κ → ℂ) : ∑ b, christoffel B z v (Pi.single b 1) b =
    ∑ a, v a * densityForm B 0 a z := by
  let L : (κ → ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun v => ∑ b, christoffel B z v (Pi.single b 1) b
      map_add' := fun v w => by simp only [map_add, add_apply, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [map_smul, smul_apply, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply] }
  refine (eq_sum_of_I_smul (L := L) (fun v => ?_) v).trans (Finset.sum_congr rfl fun a _ => ?_)
  · change ∑ b, _ = Complex.I * ∑ b, _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h.christoffel_symm hz, h.christoffel_smul_I hz, h.christoffel_symm hz]
    rfl
  · refine congrArg (v a * ·) ?_
    let T : Matrix κ κ ℂ := Matrix.of fun b e =>
      christoffel B z (Pi.single a 1) (Pi.single b 1) e
    let N : Matrix κ κ ℂ := Matrix.of fun b c =>
      typePart (-Complex.I) (fderiv ℝ (fun x => metricMatrix B x b c) z) (Pi.single a 1)
    have h1 : T * metricMatrix B z = N := by
      ext b c
      exact h.sum_christoffel_mul hz a b c
    have h2 : IsUnit (metricMatrix B z).det := isUnit_iff_ne_zero.2
      (det_hermitianMatrix_ne_zero (h.invariant z hz) fun v hv => h.eq_zero hz hv)
    have h3 : T.trace = ((metricMatrix B z)⁻¹ * N).trace := by
      rw [← h1, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h2,
        Matrix.mul_one]
    refine h3.trans ?_
    simp only [densityForm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have h4 : typePart (-Complex.I) (fun v => ((fderiv ℝ (0 : (κ → ℂ) → ℝ) z v : ℝ) : ℂ))
        (Pi.single a 1) = 0 := by
      simp [typePart]
    rw [h4, add_zero]
    rfl

omit [DecidableEq κ] in
/-- The Christoffel symbols are differentiable. -/
theorem hasFDerivAt_christoffel :
    HasFDerivAt (christoffel B) (fderiv ℝ (christoffel B) z) z :=
  ((h.contDiffOn_christoffel.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt

/-- The commutator of the Christoffel symbols has no trace. -/
theorem sum_christoffel_christoffel (u v : κ → ℂ) :
    ∑ b, christoffel B z u (christoffel B z v (Pi.single b 1)) b =
      ∑ b, christoffel B z v (christoffel B z u (Pi.single b 1)) b := by
  have h1 : ∀ u w : κ → ℂ, ∀ b, christoffel B z u w b =
      ∑ e, w e * christoffel B z u (Pi.single e 1) b := fun u w b =>
    eq_sum_of_I_smul (L := (LinearMap.proj b).comp (christoffel B z u).toLinearMap)
      (fun w => congrFun (h.christoffel_smul_I hz u w) b) w
  simp only [h1 u (christoffel B z v _), h1 v (christoffel B z u _)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The Ricci form in coordinates**: where the connection form of the volume form is the
derivative of the real function `L`, the trace of the product of the curvature with `√-1` is a
second derivative of `L`. -/
theorem trace_chartCurvature {L : (κ → ℂ) → ℝ} (hL : ContDiffAt ℝ ∞ L z)
    (hLB : ∀ᶠ x in 𝓝 z, ∀ a, densityForm B 0 a x =
      typePart (-Complex.I) (fun v => (fderiv ℝ L x v : ℂ)) (Pi.single a 1)) (u v : κ → ℂ) :
    LinearMap.trace ℝ (κ → ℂ) (mulI κ ∘L chartCurvature B z u v).toLinearMap =
      fderiv ℝ (fderiv ℝ L) z u (Complex.I • v) - fderiv ℝ (fderiv ℝ L) z v (Complex.I • u) := by
  have hL2 : HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) z) z :=
    ((hL.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h1 : ∀ u v : κ → ℂ, ∑ b, fderiv ℝ (christoffel B) z u v (Pi.single b 1) b =
      2⁻¹ * ((fderiv ℝ (fderiv ℝ L) z u v : ℂ) -
        Complex.I * (fderiv ℝ (fderiv ℝ L) z u (Complex.I • v) : ℂ)) := fun u v => by
    have h2 : HasFDerivAt (fun x => ∑ b, christoffel B x v (Pi.single b 1) b) _ z :=
      HasFDerivAt.fun_sum fun b _ => hasFDerivAt_pi'.1
        (((h.hasFDerivAt_christoffel hz).clm_apply (hasFDerivAt_const v z)).clm_apply
          (hasFDerivAt_const (Pi.single b 1) z)) b
    have h3 : ∀ w : κ → ℂ, HasFDerivAt (fun x => (fderiv ℝ L x w : ℂ)) _ z := fun w =>
      Complex.ofRealCLM.hasFDerivAt.comp z (hL2.clm_apply (hasFDerivAt_const w z))
    have h4 : HasFDerivAt (fun x => 2⁻¹ * ((fderiv ℝ L x v : ℂ) +
        -Complex.I * (fderiv ℝ L x (Complex.I • v) : ℂ))) _ z :=
      ((h3 _).add ((h3 _).const_mul (-Complex.I))).const_mul (2⁻¹ : ℂ)
    have h5 : (fun x => ∑ b, christoffel B x v (Pi.single b 1) b) =ᶠ[𝓝 z] fun x =>
        2⁻¹ * ((fderiv ℝ L x v : ℂ) + -Complex.I * (fderiv ℝ L x (Complex.I • v) : ℂ)) := by
      filter_upwards [hLB, h.isOpen.mem_nhds hz] with x hx hxU
      rw [h.sum_christoffel hxU]
      simp only [hx]
      exact (typePart_eq_sum (Complex.ofRealCLM.comp (fderiv ℝ L x)).toLinearMap v).1.symm
    have h6 := congrArg (fun L : (κ → ℂ) →L[ℝ] ℂ => L u)
      ((h2.congr_of_eventuallyEq h5.symm).unique h4)
    simpa [sub_eq_add_neg, mul_add] using h6
  rw [trace_mulI_comp (h.chartCurvature_smul_I hz u v)]
  simp only [chartCurvature, add_apply, sub_apply, ContinuousLinearMap.comp_apply, Pi.add_apply,
    Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1,
    h.sum_christoffel_christoffel hz u v, sub_self, add_zero]
  simp
  ring

end Contraction

end IsKahlerFormOn

end FurtherNotions.HitchinOperator

end
