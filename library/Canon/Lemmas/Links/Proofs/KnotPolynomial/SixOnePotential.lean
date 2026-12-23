import Canon.Lemmas.QuantisationTheory.FiveTwoIntegral.Exponent
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.RootSums
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Potential
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Sum
import Canon.Published.Kashaev.Potential

/-!
# The potential of the double sum of the knot `6₁`

The Kashaev invariant of the knot `6₁` is a double sum over `0 ≤ k ≤ n < N`, whose growth is
governed by the function `Canon.SixOne.potential` of two variables. Each summand is a quotient of
products of the numbers `(q)_ℓ` and their complex conjugates, so the sum also has a potential
function in the sense of `Published.Kashaev.potential`. The two functions differ by the constant
`-πi / 8`, which does not contribute to the growth.

## Main results

* `Published.Links.SixOnePotential.summand_eq`: the factors of a summand.
* `Published.Links.SixOnePotential.potential_eq`: the comparison of the two potentials.
-/

open Complex Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace Published.Links.SixOnePotential

open Canon AndersenKashaev QuantisationTheory.FiveTwo

/-! ### The dilogarithm on the strip -/

/-- The function `Canon.QuantumDilog.dilog` vanishes at the upper end of every vertical line. -/
theorem tendsto_dilog (a : ℝ) :
    Tendsto (fun b : ℝ => QuantumDilog.dilog (a + b * I)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun b => Real.exp (-π * b) *
    ∫ s : ℝ, Real.exp ((2 * a - 1) * s) * ‖QuantumDilog.dilogWeight s‖) (fun b => ?_) ?_
  · rw [QuantumDilog.dilog, QuantumDilog.sechIntegral, ← MeasureTheory.integral_const_mul]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine MeasureTheory.integral_congr_ae (.of_forall fun s => ?_)
    simp only [norm_mul, QuantumDilog.norm_exp_contour]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    simp
    ring
  · simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 Real.pi_pos))).mul_const _

/-- In the variable `u = 2πi (t - 1 / 2)` the function `Canon.QuantumDilog.dilog` is the moment
`AndersenKashaev.sinhMoment 0`. -/
theorem dilog_eq_sinhMoment {u : ℂ} (hu : |u.im| < π) :
    QuantumDilog.dilog (1 / 2 - I * u / (2 * π)) = sinhMoment 0 u := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine sub_eq_zero.1 (eq_zero_of_hasDerivAt_zero (G := fun u =>
    QuantumDilog.dilog (1 / 2 - I * u / (2 * π)) - sinhMoment 0 u) (fun v hv => ?_)
      (fun h hh => ?_) hu)
  · have hre : (1 / 2 - I * v / (2 * π)).re = 1 / 2 + v.im / (2 * π) := by
      rw [show I * v / (2 * (π : ℂ)) = I * v / ((2 * π : ℝ) : ℂ) by push_cast; rfl, sub_re,
        div_ofReal_re]
      simp
      ring
    have him : |v.im / (2 * π)| < 1 / 2 := by
      rw [abs_div, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
      linarith
    obtain ⟨h1, h2⟩ := abs_lt.1 him
    have hd := (FiveTwo.hasDerivAt_dilog (t := 1 / 2 - I * v / (2 * π)) (by rw [hre]; linarith)
      (by rw [hre]; linarith)).comp v
        ((((hasDerivAt_id' v).const_mul I).div_const (2 * π : ℂ)).const_sub (1 / 2))
    refine (hd.sub (hasDerivAt_sinhMoment_zero hv)).congr_deriv ?_
    have he : exp (2 * π * I * (1 / 2 - I * v / (2 * π))) = -exp v := by
      rw [show 2 * π * I * (1 / 2 - I * v / (2 * π)) = π * I + v by
        field_simp; linear_combination (-v) * I_sq, exp_add, exp_pi_mul_I, neg_one_mul]
    rw [FiveTwo.logTerm, he, sub_neg_eq_add]
    ring
  · have ht := ((tendsto_dilog (1 / 2 + h / (2 * π))).comp
      (tendsto_neg_atBot_atTop.comp (tendsto_id.atBot_div_const Real.two_pi_pos))).sub
        (tendsto_sinhMoment zero_le_two hh)
    rw [sub_zero] at ht
    refine ht.congr fun r => congrArg (QuantumDilog.dilog · - _) ?_
    simp only [Function.comp, id]
    push_cast
    field_simp
    linear_combination (h : ℂ) * I_sq

section Strip

variable {z : ℂ} (hz : 0 < z.re) (hz' : z.re < 1)

include hz hz'

/-- The variable `2πi (z - 1 / 2)` lies in the strip of the moments. -/
theorem abs_im_lt : |(2 * π * I * (z - 1 / 2)).im| < π := by
  have h : (2 * π * I * (z - 1 / 2)).im = 2 * π * (z.re - 1 / 2) := by simp
  rw [h, abs_lt]
  constructor <;> nlinarith [Real.pi_pos]

/-- `dilog_eq_sinhMoment` in the variable of the strip `0 < Re z < 1`. -/
theorem dilog_eq : QuantumDilog.dilog z = sinhMoment 0 (2 * π * I * (z - 1 / 2)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [← dilog_eq_sinhMoment (abs_im_lt hz hz')]
  congr 1
  field_simp
  linear_combination (2 * z - 1) * I_sq

/-- On the strip `0 < Re z < 1` the functions `Canon.QuantumDilog.dilog` and
`Published.Kashaev.circleDilog` are reflections of each other. -/
theorem circleDilog_one_sub : Kashaev.circleDilog (1 - z) = QuantumDilog.dilog z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have he : -exp (2 * π * I * (z - 1 / 2)) = exp (-(2 * π * I * (1 - z))) := by
    rw [show -(2 * π * I * (1 - z)) = 2 * π * I * (z - 1 / 2) - π * I by ring, exp_sub,
      exp_pi_mul_I, div_neg, div_one]
  rw [dilog_eq hz hz', sinhMoment_zero (abs_im_lt hz hz'), he, Kashaev.circleDilog]
  field_simp
  linear_combination dilog (exp (-(2 * π * I * (1 - z)))) * I_sq

/-- The inversion formula of the dilogarithm on the strip `0 < Re z < 1`. -/
theorem dilog_add_dilog_one_sub :
    QuantumDilog.dilog z + QuantumDilog.dilog (1 - z) = -π * I * (z ^ 2 - z + 1 / 6) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [dilog_eq hz hz', dilog_eq (z := 1 - z) (by simpa using hz') (by simpa using hz),
    show 2 * π * I * (1 - z - 1 / 2) = -(2 * π * I * (z - 1 / 2)) by ring,
    sinhMoment_zero_add_neg (abs_im_lt hz hz')]
  field_simp
  linear_combination 72 * (2 * z - 1) ^ 2 * I_sq

end Strip

/-- The value of the dilogarithm on the strip at `1 / 2`. -/
theorem dilog_half : QuantumDilog.dilog (1 / 2) = π * I / 24 := by
  rw [dilog_eq (by norm_num) (by norm_num), sub_self, mul_zero, sinhMoment_zero_zero]

/-! ### The double sum and its potential -/

/-- The linear forms in `n` and `k` that occur in the double sum of the knot `6₁`. -/
def doubleSumForms : Fin 4 → List (Fin 2 → ℤ) :=
  ![[![1, 0], ![1, 0], ![0, 1]], [![1, 0]], [![1, -1]], [![0, 1], ![0, 1]]]

/-- The number `(q)_ℓ` at `q = exp (-2πi / N)`, where `ℓ` is the value of a linear form at `n` and
`k`. -/
def factor (N n k : ℕ) (κ : Fin 2 → ℤ) : ℂ :=
  qPochhammer (QuantumDilog.root N)⁻¹ (κ 0 * n + κ 1 * k).toNat

/-- **The factors of the double sum of the knot `6₁`.** Every summand is a quotient of products of
the numbers `(q)_ℓ` and their complex conjugates for the linear forms `ℓ` in `doubleSumForms`. -/
theorem summand_eq {N n k : ℕ} (hk : k ≤ n) (hn : n < N) :
    SixOne.summand N n k =
      ((doubleSumForms 0).map (factor N n k)).prod *
        ((doubleSumForms 1).map fun κ => conj (factor N n k κ)).prod /
      (((doubleSumForms 2).map (factor N n k)).prod *
        ((doubleSumForms 3).map fun κ => conj (factor N n k κ)).prod) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hN : N ≠ 0 := by omega
  have : NeZero N := ⟨hN⟩
  have hq := QuantumDilog.isPrimitiveRoot_root hN
  unfold SixOne.summand factor
  generalize QuantumDilog.root N = q at hq
  have hq0 := Canon.Kashaev.root_ne_zero hq
  have hk0 := Canon.Kashaev.qPochhammer_ne_zero hq (show k < N by omega)
  have hm0 := Canon.Kashaev.qPochhammer_ne_zero hq (show m < N by omega)
  have hconj (j : ℕ) : conj (qPochhammer q⁻¹ j) = qPochhammer q j := by
    have h1 : conj q⁻¹ = q := by rw [map_inv₀, ← Complex.inv_eq_conj (hq.norm'_eq_one hN), inv_inv]
    simp only [qPochhammer, map_prod, map_sub, map_one, map_pow, h1]
  have hnat : ((k : ℤ) + m).toNat = k + m := by omega
  have hchoose : (k + m + 1).choose 2 + (k + 1).choose 2 = k * (k + m + 1) + (m + 1).choose 2 := by
    have : (((k + m + 1).choose 2 + (k + 1).choose 2 : ℕ) : ℚ) =
        ((k * (k + m + 1) + (m + 1).choose 2 : ℕ) : ℚ) := by
      push_cast [Nat.cast_choose_two]
      ring
    exact_mod_cast this
  have hpow : q ^ (k + m + 1).choose 2 * q ^ (k + 1).choose 2 =
      q ^ (k * (k + m + 1)) * q ^ (m + 1).choose 2 := by
    rw [← pow_add, hchoose, pow_add]
  have hsign : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  simp [doubleSumForms, hconj, hnat]
  rw [Canon.Kashaev.qPochhammer_inv hq0, Canon.Kashaev.qPochhammer_inv hq0,
    Canon.Kashaev.qPochhammer_inv hq0]
  field_simp
  rw [pow_add (-1 : ℂ)]
  linear_combination qPochhammer q (k + m) ^ 3 * (-1) ^ m * hpow - qPochhammer q (k + m) ^ 3 *
    (-1) ^ m * q ^ (k * (k + m + 1)) * q ^ (m + 1).choose 2 * hsign

/-- **The potential of the knot `6₁`.** On the triangle `0 < Re y < Re x < 1` the function
`Canon.SixOne.potential` is the potential function `Published.Kashaev.potential` of the double sum
of the knot `6₁`, up to the constant `-πi / 8`. -/
theorem potential_eq {x y : ℂ} (h : (x, y) ∈ SixOne.domain) :
    SixOne.potential x y = Kashaev.potential doubleSumForms ![x, y] - π * I / 8 := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩ := SixOne.domain.re_mem h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8
  have hx' := circleDilog_one_sub h3 h4
  have hy' := circleDilog_one_sub (z := 1 - y) (by simpa using h6) (by simpa using h5)
  have hxy := circleDilog_one_sub (z := 1 - (x - y)) (by simpa using h8) (by simpa using h7)
  rw [sub_sub_cancel] at hx' hy' hxy
  simp only [SixOne.potential, Kashaev.potential, doubleSumForms, Kashaev.factorExponent,
    Kashaev.conjFactorExponent, Kashaev.linearForm]
  simp
  rw [← sub_eq_add_neg x y, circleDilog_one_sub h1 h2, hx', circleDilog_one_sub h5 h6, hy', hxy,
    ← one_div]
  linear_combination dilog_add_dilog_one_sub h7 h8 - dilog_add_dilog_one_sub h1 h2 -
    dilog_add_dilog_one_sub h5 h6 - dilog_half

/-- The two potentials of the knot `6₁` have the same real part, the rate of growth. -/
theorem re_potential {x y : ℂ} (h : (x, y) ∈ SixOne.domain) :
    (SixOne.potential x y).re = (Kashaev.potential doubleSumForms ![x, y]).re := by
  simp [potential_eq h]

end Published.Links.SixOnePotential
