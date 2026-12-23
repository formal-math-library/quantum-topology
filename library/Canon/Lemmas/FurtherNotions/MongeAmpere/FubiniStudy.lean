/-
The Fubini-Study form on affine space.
-/
import Canon.Lemmas.FurtherNotions.MongeAmpere.Cut
import Canon.Lemmas.FurtherNotions.MongeAmpere.LogPolynomial

/-!
# The Fubini–Study form on affine space

The form has the potential `log (1 + |z|²)`, is positive, and its volume form falls off at infinity.
So the logarithms of polynomials are integrable for it.

## Main definition

* `FurtherNotions.MongeAmpere.fubiniStudy`: the potential.

## Main results

* `FurtherNotions.MongeAmpere.posSemidef_levi_fubiniStudy`
* `FurtherNotions.MongeAmpere.det_levi_fubiniStudy`
* `FurtherNotions.MongeAmpere.integrable_log_norm_eval_mul_det`
-/

open FurtherTheory.Faithful Filter MeasureTheory
open scoped ComplexConjugate ComplexOrder ContDiff

noncomputable section

namespace FurtherNotions.MongeAmpere

/-- The square of the norm of the vector `(1, z)`. -/
def normSqOne (z : Fin 3 → ℂ) : ℝ := 1 + ∑ i, ‖z i‖ ^ 2

/-- The square of the norm of `(1, z)` is at least `1`. -/
theorem one_le_normSqOne (z : Fin 3 → ℂ) : 1 ≤ normSqOne z :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The square of the norm of `(1, z)` is positive. -/
theorem normSqOne_pos (z : Fin 3 → ℂ) : 0 < normSqOne z := one_pos.trans_le (one_le_normSqOne z)

/-- The square of the norm of `(1, z)` is a smooth function of `z`. -/
theorem contDiff_normSqOne : ContDiff ℝ ∞ normSqOne :=
  contDiff_const.add (ContDiff.sum fun i _ => (contDiff_apply ℝ ℂ i).norm_sq ℝ)

/-- The square of the norm of `(1, z)` is one plus the sum of the products of the coordinates of `z`
with their conjugates. -/
theorem ofReal_normSqOne (z : Fin 3 → ℂ) : (normSqOne z : ℂ) = 1 + ∑ i, z i * conj (z i) := by
  simp [normSqOne, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The derivative of the square of the norm of `(1, z)` along `∂/∂z_j` is the conjugate of `z_j`.
-/
theorem dHol_normSqOne (z : Fin 3 → ℂ) (j : Fin 3) :
    dHol (Pi.single j 1) (fun y => (normSqOne y : ℂ)) z = conj (z j) := by
  have hd : ∀ i, DifferentiableAt ℂ (fun y : Fin 3 → ℂ => y i) z := fun i =>
    differentiableAt_apply i z
  have hc : ∀ i, DifferentiableAt ℝ (fun y : Fin 3 → ℂ => conj (y i)) z := fun i =>
    Complex.conjCLE.differentiableAt.comp z ((hd i).restrictScalars ℝ)
  have h0 : wirtinger (-Complex.I) (Pi.single j 1) (fun _ : Fin 3 → ℂ => (1 : ℂ)) z = 0 := by
    simp [wirtinger]
  have h1 : ∀ i, wirtinger (-Complex.I) (Pi.single j 1) (fun y : Fin 3 → ℂ => conj (y i)) z = 0 :=
    fun i => by
      have h := wirtinger_conj (-Complex.I) (Pi.single j 1) (fun y : Fin 3 → ℂ => y i) z
      rwa [show conj (-Complex.I) = Complex.I by simp, show wirtinger Complex.I (Pi.single j 1)
        (fun y : Fin 3 → ℂ => y i) z = 0 from dBar_eq_zero (hd i) _, map_zero] at h
  have h2 : ∀ i, wirtinger (-Complex.I) (Pi.single j 1) (fun y : Fin 3 → ℂ => y i) z =
      (Pi.single j 1 : Fin 3 → ℂ) i := fun i =>
    (dHol_eq_fderiv (hd i) _).trans (congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] ℂ => L _)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).fderiv)
  simp only [ofReal_normSqOne]
  rw [dHol, wirtinger_add (by fun_prop) (DifferentiableAt.fun_sum fun i _ =>
      ((hd i).restrictScalars ℝ).fun_mul (hc i)),
    wirtinger_sum fun i _ => ((hd i).restrictScalars ℝ).fun_mul (hc i)]
  simp only [wirtinger_mul ((hd _).restrictScalars ℝ) (hc _), h0, h1, h2]
  simp [Pi.single_apply]

/-- The Levi form of the square of the norm of `(1, z)` is the identity matrix. -/
theorem levi_normSqOne (z : Fin 3 → ℂ) : levi normSqOne z = 1 := by
  ext a c
  have h1 : dHol (Pi.single a 1) (fun y => (normSqOne y : ℂ)) = fun y => conj (y a) :=
    funext fun y => dHol_normSqOne y a
  rw [levi, Matrix.of_apply, h1]
  have h := wirtinger_conj Complex.I (Pi.single c 1) (fun y : Fin 3 → ℂ => y a) z
  rw [Complex.conj_I] at h
  refine h.trans ?_
  have h2 : wirtinger (-Complex.I) (Pi.single c 1) (fun y : Fin 3 → ℂ => y a) z =
      (Pi.single c 1 : Fin 3 → ℂ) a :=
    (dHol_eq_fderiv (differentiableAt_apply a z) _).trans
      (congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] ℂ => L _)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) a).fderiv)
  rw [h2, Matrix.one_apply, Pi.single_apply]
  split_ifs <;> simp

/-- The potential of the Fubini–Study form. -/
def fubiniStudy (z : Fin 3 → ℂ) : ℝ := Real.log (normSqOne z)

/-- The potential of the Fubini–Study form is smooth. -/
theorem contDiff_fubiniStudy : ContDiff ℝ ∞ fubiniStudy :=
  contDiff_normSqOne.log fun z => (normSqOne_pos z).ne'

/-- The matrix of the vector product with the conjugate of `z`. -/
def crossMatrix (z : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -conj (z 2), conj (z 1); conj (z 2), 0, -conj (z 0); -conj (z 1), conj (z 0), 0]

/-- **The Fubini–Study form.** -/
theorem levi_fubiniStudy (z : Fin 3 → ℂ) : levi fubiniStudy z =
    (((normSqOne z ^ 2)⁻¹ : ℝ) : ℂ) • (1 + (crossMatrix z).conjTranspose * crossMatrix z) := by
  have h0 := (normSqOne_pos z).ne'
  have h1 : deriv (deriv Real.log) (normSqOne z) = -(normSqOne z ^ 2)⁻¹ := by
    rw [Real.deriv_log', deriv_inv]
  refine (levi_comp (v := normSqOne) (Real.contDiffAt_log.2 h0)
    contDiff_normSqOne.contDiffAt).trans ?_
  rw [h1, Real.deriv_log, levi_normSqOne]
  have h2 := ofReal_normSqOne z
  have h3 : (((normSqOne z)⁻¹ : ℝ) : ℂ) = ((normSqOne z ^ 2)⁻¹ : ℝ) * (normSqOne z : ℂ) := by
    push_cast
    field_simp
  rw [h3, h2]
  ext a c
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
    dHol_normSqOne, Pi.star_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, smul_eq_mul]
  generalize (normSqOne z ^ 2)⁻¹ = t
  fin_cases a <;> fin_cases c <;> simp [crossMatrix, -mul_eq_mul_left_iff] <;> ring

/-- The Fubini–Study form is positive semidefinite at every point. -/
theorem posSemidef_levi_fubiniStudy (z : Fin 3 → ℂ) : (levi fubiniStudy z).PosSemidef := by
  rw [levi_fubiniStudy]
  exact (Matrix.PosSemidef.one.add (Matrix.posSemidef_conjTranspose_mul_self _)).smul
    (Complex.zero_le_real.2 (by positivity))

/-- The determinant of the Fubini–Study form is `(1 + |z|²)⁻⁴`. -/
theorem det_levi_fubiniStudy (z : Fin 3 → ℂ) :
    (levi fubiniStudy z).det = (((normSqOne z ^ 4)⁻¹ : ℝ) : ℂ) := by
  have h0 : (normSqOne z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (normSqOne_pos z).ne'
  have h1 : (1 + (crossMatrix z).conjTranspose * crossMatrix z).det = (normSqOne z : ℂ) ^ 2 := by
    rw [ofReal_normSqOne]
    simp [crossMatrix, Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [levi_fubiniStudy, Matrix.det_smul, h1, Fintype.card_fin]
  push_cast
  field_simp

/-- The square of the norm of `(1, z)` is at least `1 + ‖z‖²`, for the maximum norm of `z`. -/
theorem norm_sq_le_normSqOne (z : Fin 3 → ℂ) : 1 + ‖z‖ ^ 2 ≤ normSqOne z := by
  refine add_le_add_right ?_ 1
  obtain ⟨i, hi⟩ : ∃ i, ‖z‖ = ‖z i‖ := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
      fun i => ‖z i‖₊
    refine ⟨i, ?_⟩
    rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hi, coe_nnnorm]
  rw [hi]
  exact Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The square of the norm of `(1, z)` is at most `3 (1 + ‖z‖)²`, for the maximum norm of `z`. -/
theorem normSqOne_le (z : Fin 3 → ℂ) : normSqOne z ≤ 3 * (1 + ‖z‖) ^ 2 := by
  have h1 : ∑ i, ‖z i‖ ^ 2 ≤ ∑ _i : Fin 3, ‖z‖ ^ 2 := Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [normSqOne]
  push_cast at h1
  nlinarith [norm_nonneg z]

/-- The potential of the Fubini–Study form is nonnegative. -/
theorem fubiniStudy_nonneg (z : Fin 3 → ℂ) : 0 ≤ fubiniStudy z :=
  Real.log_nonneg (one_le_normSqOne z)

/-- A density that falls off at infinity like the volume form. -/
def radial (z : Fin 3 → ℂ) : ℝ := ((1 + ‖z‖) ^ 8)⁻¹

/-- The density `(1 + ‖z‖)⁻⁸` is positive. -/
theorem radial_pos (z : Fin 3 → ℂ) : 0 < radial z := by
  have := norm_nonneg z
  rw [radial]
  positivity

/-- The density `(1 + ‖z‖)⁻⁸` is integrable, and so is its product with `1 + ‖z‖`. -/
theorem integrable_radial : Integrable radial ∧
    Integrable fun z => (1 + ‖z‖) * radial z := by
  have hf : Module.finrank ℝ (Fin 3 → ℂ) = 6 := by simp [Module.finrank_pi_fintype]
  have h : ∀ {r : ℕ}, 6 < r → Integrable fun z : Fin 3 → ℂ => ((1 + ‖z‖) ^ r)⁻¹ := fun {r} hr => by
    refine (integrable_one_add_norm (μ := (volume : Measure (Fin 3 → ℂ))) (r := r) (by
      rw [hf]; exact_mod_cast hr)).congr (Eventually.of_forall fun z => ?_)
    have := norm_nonneg z
    simp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  refine ⟨h (by norm_num), (h (r := 7) (by norm_num)).congr (Eventually.of_forall fun z => ?_)⟩
  have := norm_nonneg z
  have h0 : 1 + ‖z‖ ≠ 0 := by positivity
  simp only [radial]
  field_simp

/-- The determinant of the Fubini–Study form is at most `16 (1 + ‖z‖)⁻⁸`. -/
theorem det_fubiniStudy_le (z : Fin 3 → ℂ) : (levi fubiniStudy z).det.re ≤ 16 * radial z := by
  have h0 := norm_nonneg z
  have h1 : (1 + ‖z‖) ^ 2 ≤ 2 * normSqOne z := by
    nlinarith [norm_sq_le_normSqOne z, sq_nonneg (1 - ‖z‖)]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 4
  have h3 := pow_pos (normSqOne_pos z) 4
  rw [det_levi_fubiniStudy, Complex.ofReal_re, radial, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ h3 (by positivity)]
  linarith [h2, show ((1 + ‖z‖) ^ 2) ^ 4 = (1 + ‖z‖) ^ 8 by ring,
    show (2 * normSqOne z) ^ 4 = 16 * normSqOne z ^ 4 by ring]

/-- The density at `z` is at most `(1 + ‖a‖)⁸` times the density at `z - a`. -/
theorem radial_le (a z : Fin 3 → ℂ) : radial z ≤ (1 + ‖a‖) ^ 8 * radial (z - a) := by
  have h1 := norm_nonneg z
  have h2 := norm_nonneg a
  have h3 := norm_nonneg (z - a)
  have h4 : 1 + ‖z - a‖ ≤ (1 + ‖a‖) * (1 + ‖z‖) := by
    nlinarith [norm_sub_le z a, mul_nonneg h1 h2]
  rw [radial, radial, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h4 8

/-- The determinant of the Fubini–Study form is a measurable function. -/
theorem measurable_det_fubiniStudy : Measurable fun z => (levi fubiniStudy z).det.re := by
  simp only [det_levi_fubiniStudy, Complex.ofReal_re]
  exact (contDiff_normSqOne.continuous.pow 4).measurable.inv

/-- The determinant of the Fubini–Study form is nonnegative. -/
theorem det_fubiniStudy_nonneg (z : Fin 3 → ℂ) : 0 ≤ (levi fubiniStudy z).det.re := by
  rw [det_levi_fubiniStudy, Complex.ofReal_re]
  exact (inv_pos.2 (pow_pos (normSqOne_pos z) 4)).le

/-- The volume is finite. -/
theorem integrable_det_fubiniStudy : Integrable fun z => (levi fubiniStudy z).det.re :=
  (integrable_radial.1.const_mul 16).mono' measurable_det_fubiniStudy.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (det_fubiniStudy_nonneg z)]
      exact det_fubiniStudy_le z)

/-- The potential is integrable for the volume form. -/
theorem integrable_fubiniStudy_mul_det :
    Integrable fun z => fubiniStudy z * (levi fubiniStudy z).det.re := by
  refine (integrable_radial.2.const_mul (16 * 4)).mono'
    (contDiff_fubiniStudy.continuous.measurable.mul measurable_det_fubiniStudy).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have h0 := norm_nonneg z
  have h1 : fubiniStudy z ≤ 4 * (1 + ‖z‖) := by
    have h2 := Real.log_le_log (normSqOne_pos z) (normSqOne_le z)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos (x := 3) (by norm_num)
    have h4 := Real.log_le_sub_one_of_pos (x := 1 + ‖z‖) (by positivity)
    rw [fubiniStudy]
    push_cast at h2
    linarith
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (fubiniStudy_nonneg z) (det_fubiniStudy_nonneg z))]
  refine (mul_le_mul h1 (det_fubiniStudy_le z) (det_fubiniStudy_nonneg z)
    (by positivity)).trans_eq ?_
  ring

/-- **The logarithm of a polynomial is integrable** for the volume form. -/
theorem integrable_log_norm_eval_mul_det {P : MvPolynomial (Fin 3) ℂ} (hP : P ≠ 0) :
    Integrable fun z => Real.log ‖MvPolynomial.eval z P‖ * (levi fubiniStudy z).det.re := by
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a P ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (MvPolynomial.funext fun z => by rw [h z, map_zero])
  have hm : Measurable fun y : Fin 3 → ℂ => radial y :=
    ((continuous_const.add continuous_norm).pow 8).measurable.inv
  have h1 := integrable_log_norm_eval_mul ha hm (fun y => (radial_pos y).le)
    (fun c hc y => by simp only [radial, norm_smul, hc, one_mul]) integrable_radial.1
    (integrable_radial.2.mono' ((measurable_norm.const_add 1).log.mul hm).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        have h0 := norm_nonneg y
        have h2 := Real.log_le_sub_one_of_pos (x := 1 + ‖y‖) (by positivity)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (radial_pos y),
          abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact mul_le_mul_of_nonneg_right (by linarith) (radial_pos y).le))
  have h2 := (h1.comp_sub_right a).const_mul (16 * (1 + ‖a‖) ^ 8)
  refine h2.mono ((Real.measurable_log.comp (MvPolynomial.continuous_eval P).norm.measurable).mul
    measurable_det_fubiniStudy).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have h3 : 0 ≤ 16 * (1 + ‖a‖) ^ 8 := by
    have := norm_nonneg a
    positivity
  rw [add_sub_cancel, norm_mul, Real.norm_of_nonneg (det_fubiniStudy_nonneg z),
    norm_mul (16 * (1 + ‖a‖) ^ 8), Real.norm_of_nonneg h3, norm_mul,
    Real.norm_of_nonneg (radial_pos _).le]
  refine (mul_le_mul_of_nonneg_left ((det_fubiniStudy_le z).trans (mul_le_mul_of_nonneg_left
    (radial_le a z) (by norm_num))) (norm_nonneg _)).trans_eq ?_
  ring

end FurtherNotions.MongeAmpere

end
