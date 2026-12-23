/-
The divergence of a combination of Hamiltonian fields on a cone.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.ChartChange
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Constant
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.PeakFunction
import Canon.Lemmas.FurtherTheory.Faithful.Operator.DensityForm

/-!
# The divergence of a combination of Hamiltonian fields

Let `K` be the Levi form of a real function `N` on `ℂ ^ m`, and let it be invertible.  The vectors
`X i` given by the derivatives of functions `h i` preserve the volume `det K`, so the sum of the
derivatives of functions `φ i` along the `X i` is the divergence of the field `∑ φ i • X i` for this
volume.  Here it is computed for fields of type `(1, 0)`.

## Main result

* `FurtherNotions.HitchinOperator.sum_fderiv_sub_log_det`
-/

open FurtherTheory.Faithful Matrix Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {m : ℕ} {N : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ}

/-- The entries of the Levi form are smooth. -/
theorem contDiffAt_levi (hN : ContDiffAt ℝ ∞ N z) (a b : Fin m) :
    ContDiffAt ℝ ∞ (fun w => levi N w a b) z :=
  contDiffAt_wirtinger (contDiffAt_wirtinger (Complex.ofRealCLM.contDiff.contDiffAt.comp z hN) _ _)
    _ _

variable (hN : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ N w)
include hN

/-- The Levi form is closed. -/
theorem dHol_levi_comm (a b e : Fin m) : dHol (Pi.single e 1) (fun w => levi N w a b) z =
    dHol (Pi.single a 1) (fun w => levi N w e b) z := by
  have h1 : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (fun w => (N w : ℂ)) w := hN.mono fun w hw =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp w hw
  have h2 : ∀ a e, dHol (Pi.single e 1) (fun w => levi N w a b) z =
      dBar (Pi.single b 1) (dHol (Pi.single e 1) (dHol (Pi.single a 1) fun w => (N w : ℂ))) z :=
    fun a e => wirtinger_comm (contDiffAt_wirtinger h1.self_of_nhds _ _) _ _ _ _
  rw [h2, h2]
  exact wirtinger_congr (h1.mono fun w hw => wirtinger_comm hw _ _ _ _)

/-- The derivative of the logarithm of the determinant of the Levi form. -/
theorem dHol_log_det_levi (h0 : (levi N z).det ≠ 0) (e : Fin m) :
    dHol (Pi.single e 1) (fun w => (Real.log (levi N w).det.re : ℂ)) z =
      ∑ b, ∑ a, (levi N z)⁻¹ b a * dHol (Pi.single e 1) (fun w => levi N w a b) z := by
  have h1 : ∀ᶠ w in 𝓝 z, ((levi N w).det.re : ℂ) = (levi N w).det := hN.mono fun w hw => by
    rw [← Complex.conj_eq_iff_re]
    conv_rhs => rw [← isHermitian_levi hw, det_conjTranspose]
    rfl
  have h2 := hasFDerivAt_det fun a b =>
    ((contDiffAt_levi hN.self_of_nhds a b).differentiableAt (by simp)).hasFDerivAt
  have h3 : (levi N z).det.re ≠ 0 := fun h => h0 (by
    rw [← h1.self_of_nhds, h, Complex.ofReal_zero])
  have h4 : DifferentiableAt ℝ (fun w => (levi N w).det.re) z :=
    Complex.reCLM.differentiableAt.comp z h2.differentiableAt
  rw [dHol, wirtinger_log h4 h3, wirtinger_congr h1, h1.self_of_nhds, wirtinger, h2.fderiv,
    inv_def, Ring.inverse_eq_inv',
    div_eq_inv_mul]
  simp only [wirtinger, _root_.sum_apply, _root_.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {ι : Type*} [Fintype ι] {h φ : ι → (Fin m → ℂ) → ℂ} {U : Fin m → (Fin m → ℂ) → ℂ}
  {X : ι → Fin m → ℂ}

/-- **The divergence of a combination of Hamiltonian fields** of type `(1, 0)`: the vectors `X i`
are those of the functions `h i`, and `∑ φ i • X i` is the field `U`. -/
theorem sum_fderiv_sub_log_det (h0 : (levi N z).det ≠ 0) (hh : ∀ i, ContDiffAt ℝ ∞ (h i) z)
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) z) (hU : ∀ a, DifferentiableAt ℝ (U a) z)
    (hX : ∀ i b, ∑ a, X i a * levi N z a b = -Complex.I * dBar (Pi.single b 1) (h i) z)
    (hX' : ∀ i a, ∑ b, levi N z a b * conj (X i b) = Complex.I * dHol (Pi.single a 1) (h i) z)
    (hhol : ∀ᶠ w in 𝓝 z, ∀ a, ∑ i, φ i w * dHol (Pi.single a 1) (h i) w = 0)
    (hbar : ∀ᶠ w in 𝓝 z, ∀ b, -Complex.I * ∑ i, φ i w * dBar (Pi.single b 1) (h i) w =
      ∑ a, U a w * levi N w a b) :
    ∑ i, (fderiv ℝ (φ i) z (X i) -
      φ i z * fderiv ℝ (fun w => (Real.log (levi N w).det.re : ℂ)) z (X i)) =
        ∑ a, dHol (Pi.single a 1) (U a) z := by
  obtain ⟨P, hP⟩ : ∃ P, P = (levi N z)⁻¹ := ⟨_, rfl⟩
  have hKP : ∀ (x : Fin m → ℂ) c, ∑ b, (∑ a, x a * levi N z a b) * P b c = x c := fun x c => by
    have h1 := congrFun (vecMul_vecMul x (levi N z) P) c
    rw [hP, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h0), vecMul_one, ← hP] at h1
    exact h1
  have hPK : ∀ (x : Fin m → ℂ) b, ∑ a, P b a * ∑ c, levi N z a c * x c = x b := fun x b => by
    have h1 := congrFun (mulVec_mulVec x P (levi N z)) b
    rw [hP, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h0), one_mulVec, ← hP] at h1
    exact h1
  -- the fields
  have hX1 : ∀ i c, X i c = -Complex.I * ∑ b, dBar (Pi.single b 1) (h i) z * P b c := fun i c => by
    rw [← hKP (X i) c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hX, mul_assoc]
  have hX2 : ∀ i b, conj (X i b) = Complex.I * ∑ a, P b a * dHol (Pi.single a 1) (h i) z :=
    fun i b => by
      rw [← hPK (fun b => conj (X i b)) b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [hX', mul_left_comm]
  have hd : ∀ (f : (Fin m → ℂ) → ℂ) i, fderiv ℝ f z (X i) =
      ∑ a, X i a * dHol (Pi.single a 1) f z + ∑ b, conj (X i b) * dBar (Pi.single b 1) f z :=
    fun f i => by
      rw [fderiv_eq_dHol_add_dBar, dHol_eq_sum, dBar_eq_sum]
      rfl
  -- the derivatives of the two relations
  have hw : ∀ i (c : ℂ) e, DifferentiableAt ℝ (wirtinger c e (h i)) z := fun i c e =>
    (contDiffAt_wirtinger (hh i) c e).differentiableAt (by simp)
  have hK : ∀ a b, DifferentiableAt ℝ (fun w => levi N w a b) z := fun a b =>
    (contDiffAt_levi hN.self_of_nhds a b).differentiableAt (by simp)
  have hsum : ∀ (c c' : ℂ) e e', wirtinger c e (fun w => ∑ i, φ i w * wirtinger c' e' (h i) w) z =
      ∑ i, wirtinger c e (φ i) z * wirtinger c' e' (h i) z +
        ∑ i, φ i z * wirtinger c e (wirtinger c' e' (h i)) z := fun c c' e e' => by
    rw [wirtinger_sum fun i _ => (hφ i).fun_mul (hw i c' e'), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => wirtinger_mul (hφ i) (hw i c' e')
  have h1 : ∀ b c, -Complex.I * (∑ i, dHol (Pi.single c 1) (φ i) z * dBar (Pi.single b 1) (h i) z -
      ∑ i, dBar (Pi.single b 1) (φ i) z * dHol (Pi.single c 1) (h i) z) =
        ∑ a, dHol (Pi.single c 1) (U a) z * levi N z a b +
          ∑ a, U a z * dHol (Pi.single c 1) (fun w => levi N w a b) z := fun b c => by
    have h2 := wirtinger_congr (c := -Complex.I) (e := Pi.single c 1) (hbar.mono fun w hw => hw b)
    rw [wirtinger_sum fun a _ => (hU a).fun_mul (hK a b)] at h2
    have h3 := wirtinger_congr (c := Complex.I) (e := Pi.single b 1) (hhol.mono fun w hw => hw c)
    have h4 : wirtinger Complex.I (Pi.single b 1) (fun _ : Fin m → ℂ => (0 : ℂ)) z = 0 := by
      simp [wirtinger]
    have h5 := (wirtinger_const_smul (c := -Complex.I) (e := Pi.single c 1) (-Complex.I)
      (DifferentiableAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
        (hφ i).fun_mul (hw i Complex.I (Pi.single b 1)))).symm.trans h2
    rw [hsum, smul_eq_mul] at h5
    rw [hsum, h4] at h3
    have h6 : ∑ i, φ i z * wirtinger Complex.I (Pi.single b 1)
        (wirtinger (-Complex.I) (Pi.single c 1) (h i)) z =
      ∑ i, φ i z * wirtinger (-Complex.I) (Pi.single c 1)
        (wirtinger Complex.I (Pi.single b 1) (h i)) z :=
      Finset.sum_congr rfl fun i _ => by rw [wirtinger_comm (hh i)]
    rw [h6] at h3
    rw [← Finset.sum_add_distrib]
    refine Eq.trans ?_ (h5.trans (Finset.sum_congr rfl fun a _ => wirtinger_mul (hU a) (hK a b)))
    linear_combination Complex.I * h3
  -- the values of the field
  have h3 : ∀ c, ∑ i, φ i z * X i c = U c z := fun c => by
    rw [← hKP (fun a => U a z) c]
    simp only [hX1, Finset.mul_sum, ← hbar.self_of_nhds, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
  have h4 : ∀ b, ∑ i, φ i z * conj (X i b) = 0 := fun b => by
    have h5 : ∑ a, P b a * ∑ i, φ i z * dHol (Pi.single a 1) (h i) z = 0 := by
      simp only [hhol.self_of_nhds, mul_zero, Finset.sum_const_zero]
    simp only [hX2, Finset.mul_sum] at h5 ⊢
    rw [Finset.sum_comm, ← mul_zero Complex.I, ← h5, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∀ f : (Fin m → ℂ) → ℂ, ∑ i, φ i z * fderiv ℝ f z (X i) =
      ∑ a, U a z * dHol (Pi.single a 1) f z := fun f => by
    have h6 : ∀ (x : ι → Fin m → ℂ) (y : Fin m → ℂ),
        ∑ i, φ i z * ∑ a, x i a * y a = ∑ a, (∑ i, φ i z * x i a) * y a := fun x y => by
      simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
      exact Finset.sum_comm
    simp only [hd, mul_add, Finset.sum_add_distrib]
    rw [h6 X, h6 fun i b => conj (X i b)]
    simp only [h3, h4, zero_mul, Finset.sum_const_zero, add_zero]
  have h6 : ∑ i, fderiv ℝ (φ i) z (X i) = ∑ b, ∑ c, P b c * (-Complex.I *
      (∑ i, dHol (Pi.single c 1) (φ i) z * dBar (Pi.single b 1) (h i) z -
        ∑ i, dBar (Pi.single b 1) (φ i) z * dHol (Pi.single c 1) (h i) z)) := by
    have h7 : ∀ i, fderiv ℝ (φ i) z (X i) = ∑ b, ∑ c, P b c * (-Complex.I *
        (dHol (Pi.single c 1) (φ i) z * dBar (Pi.single b 1) (h i) z -
          dBar (Pi.single b 1) (φ i) z * dHol (Pi.single c 1) (h i) z)) := fun i => by
      have h8 : ∑ a, X i a * dHol (Pi.single a 1) (φ i) z = ∑ b, ∑ c, P b c * (-Complex.I *
          (dHol (Pi.single c 1) (φ i) z * dBar (Pi.single b 1) (h i) z)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hX1, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring
      have h9 : ∑ b, conj (X i b) * dBar (Pi.single b 1) (φ i) z = ∑ b, ∑ c, P b c * (Complex.I *
          (dBar (Pi.single b 1) (φ i) z * dHol (Pi.single c 1) (h i) z)) :=
        Finset.sum_congr rfl fun b _ => by
          rw [hX2, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun c _ => by ring
      rw [hd, h8, h9]
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    simp only [h7, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [Finset.sum_sub_distrib, h5, h6, sub_eq_iff_eq_add]
  simp only [h1, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hKP (fun a => dHol (Pi.single c 1) (U a) z) c]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  · have h7 : ∀ a, U a z * dHol (Pi.single a 1) (fun w => (Real.log (levi N w).det.re : ℂ)) z =
        ∑ b, ∑ c, P b c * (U a z * dHol (Pi.single c 1) (fun w => levi N w a b) z) := fun a => by
      rw [dHol_log_det_levi hN h0, ← hP, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [dHol_levi_comm hN a b c, mul_left_comm]
    simp only [h7, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans Finset.sum_comm

end FurtherNotions.HitchinOperator

end
