/-
The integrand of a state integral under translations of the logarithmic shapes.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.Convergence
import Canon.Lemmas.FurtherTheorems.StateIntegral.Translation
import Canon.Lemmas.FurtherNotions.Agreement.FaddeevEquations

/-!
# The integrand of a state integral under translations of the shapes

For an integral combination `u` of the gluing equations the translation of the logarithmic shapes by
`ħ u B`, where `ħ = 2 π i b²`, multiplies the exponential factor of the integrand by the exponential
of `u A` and a power of `exp ħ`, and the quantum dilogarithms by finitely many factors.  The
translation takes the lines of integration at some angles to those at other ones.

## Main results

* `FurtherTheorems.StateIntegral.gaussianFactor_translate`: the exponential factor.
* `FurtherTheorems.StateIntegral.tetrahedronDilog_add_nat_mul`: the quantum dilogarithms.
* `FurtherTheorems.StateIntegral.shiftOperator_integrand_translate`: the integrand.
-/

noncomputable section

open Complex MeasureTheory MvPolynomial AndersenKashaev

open scoped Matrix Real

namespace FurtherTheorems.StateIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι} {b : ℂ}

/-- **Translations of the quantum dilogarithm of a tetrahedron** by multiples of `ħ = 2 π i b²`, on
the line at a positive angle. -/
theorem tetrahedronDilog_add_nat_mul (hb : 0 < b.re) {θ : ℝ} (hθ : 0 < θ) (x : ℝ) (c : ℕ) :
    tetrahedronDilog b (I * (1 + b ^ 2) * θ + b * x + c * (2 * π * I * b ^ 2)) =
      (∏ s ∈ Finset.range c, (1 - (exp (2 * π * I * b ^ 2) ^ s)⁻¹ *
        exp (-(I * (1 + b ^ 2) * θ + b * x)))) *
          tetrahedronDilog b (I * (1 + b ^ 2) * θ + b * x) := by
  have hb₀ : b ≠ 0 := AndersenKashaev.ne_zero_of_re_pos hb
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set Z : ℂ := I * (1 + b ^ 2) * θ + b * x with hZ
  let X : ℕ → ℂ := fun c => I * (b + b⁻¹) / 2 - (Z + c * (2 * π * I * b ^ 2)) / (2 * π * b)
  have hX (c : ℕ) : X (c + 1) + I * b = X c := by
    simp only [X]
    push_cast
    field_simp
    ring
  have him (c : ℕ) : (X c).im < (FurtherNotions.dilogPole b).im := by
    have h1 : X c = (-(2 * π)⁻¹ * x : ℝ) + I * ((b + b⁻¹) / 2) * (1 - θ / π : ℝ) -
        (c : ℝ) * (I * b) := by
      rw [← dilogPoint_line hb₀]
      simp only [X, hZ]
      push_cast
      field_simp
      ring
    have h2 : 0 ≤ c * b.re := by positivity
    have h3 := width_pos hb
    rw [h1, sub_im, add_im, ofReal_im, im_line, im_ofReal_mul, I_mul_im, FurtherNotions.dilogPole_im]
    have h4 : width b * (π - θ) / (2 * π) = width b / 2 - width b * θ / (2 * π) := by
      have := Real.pi_ne_zero
      field_simp
    have h5 : 0 < width b * θ / (2 * π) := by have := Real.pi_pos; positivity
    have h6 : width b = b.re + b⁻¹.re := rfl
    linarith
  induction c with
  | zero => simp
  | succ c ih =>
    have h := FurtherNotions.faddeevPhiC_add hb (FurtherNotions.ne_dilogPole hb (him (c + 1)))
      (by rw [hX]; exact FurtherNotions.ne_dilogPole hb (him c))
    rw [Finset.prod_range_succ, mul_right_comm (∏ s ∈ _, _), ← ih]
    refine h.symm.trans ?_
    rw [hX, mul_comm, ← exp_add, ← exp_nat_mul, ← exp_neg, ← exp_add]
    congr 3
    simp only [X, FurtherNotions.dilogPole]
    push_cast
    field_simp
    ring

/-- **The translation of the exponential factor** by `ħ u B`, where `ħ = 2 π i b²`. -/
theorem gaussianFactor_translate (hB : D.B.det ≠ 0) (hb : b ≠ 0) (u l m : ι → ℤ) (Z : ι → ℂ) :
    gaussianFactor D b l m Z = (-1) ^ (u ⬝ᵥ D.ν) * exp (2 * π * I * b ^ 2) ^
      ((u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B)) / 2 + l ⬝ᵥ (u ᵥ* D.B)) *
        gaussianFactor D b (l + u ᵥ* D.A) m fun j => Z j + (u ᵥ* D.B) j * (2 * π * I * b ^ 2) := by
  have hB' : IsUnit (D.B.map (Int.cast : ℤ → ℂ)).det :=
    isUnit_iff_ne_zero.2 (ConjectureProofs.Resurgence.det_map_cast_ne_zero hB)
  have hcast (M : Matrix ι ι ℤ) : (fun j => (((u ᵥ* M) j : ℤ) : ℂ)) =
      (fun j => (u j : ℂ)) ᵥ* M.map (Int.cast : ℤ → ℂ) := by
    funext j
    simp [Matrix.vecMul, dotProduct]
  set Q := D.quadraticMatrix with hQ₀
  set v := (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ) with hv
  set β : ι → ℂ := fun j => (((u ᵥ* D.B) j : ℤ) : ℂ) with hβ
  set α : ι → ℂ := fun j => (((u ᵥ* D.A) j : ℤ) : ℂ) with hα
  set ħ : ℂ := 2 * π * I * b ^ 2 with hħ
  have hQ : Q *ᵥ β = α := by
    rw [hβ, hα, hcast, hcast, (quadraticMatrix_mulVec D hB).2]
  have hQ' : β ⬝ᵥ Q *ᵥ Z = Z ⬝ᵥ α := by
    rw [(quadraticMatrix_mulVec D hB).1, hQ]
  have hvβ : β ⬝ᵥ v = (u ⬝ᵥ D.ν : ℤ) := by
    rw [hβ, hcast, hv, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ hB', Matrix.vecMul_one]
    simp [dotProduct]
  obtain ⟨e, he⟩ := D.two_dvd_exponent u
  have he' : (2 * e : ℂ) = (u ⬝ᵥ D.ν : ℤ) + α ⬝ᵥ β := by
    have : ((2 * e : ℤ) : ℂ) = ((u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B) : ℤ) : ℂ) := by rw [he]
    simpa [dotProduct, hα, hβ] using this
  rw [he, Int.mul_ediv_cancel_left _ two_ne_zero]
  have hs (l : ι → ℤ) (Z : ι → ℂ) : ∑ j, (m j / b ^ 2 - l j) * Z j =
      (fun j => (m j : ℂ)) ⬝ᵥ Z / b ^ 2 - (fun j => (l j : ℂ)) ⬝ᵥ Z := by
    simp only [dotProduct, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hl : ((l ⬝ᵥ (u ᵥ* D.B) : ℤ) : ℂ) = (fun j => (l j : ℂ)) ⬝ᵥ β := by
    simp [dotProduct, hβ]
  have hm : ((m ⬝ᵥ (u ᵥ* D.B) : ℤ) : ℂ) = (fun j => (m j : ℂ)) ⬝ᵥ β := by
    simp [dotProduct, hβ]
  have hl' : (fun j => (((l + u ᵥ* D.A) j : ℤ) : ℂ)) = (fun j => (l j : ℂ)) + α := by
    funext j
    simp [hα]
  have hZ : (fun j => Z j + (u ᵥ* D.B) j * ħ) = Z + ħ • β := by
    funext j
    simp [hβ, mul_comm]
  have hħ₀ : ħ ≠ 0 := by simp [hħ, Real.pi_ne_zero, hb]
  rw [gaussianFactor, gaussianFactor, hs, hs, hZ, hl', ← hħ, ← exp_pi_mul_I, ← exp_int_mul,
    ← exp_int_mul, ← exp_add, ← exp_add]
  refine exp_eq_exp_iff_exists_int.2 ⟨-(m ⬝ᵥ (u ᵥ* D.B)), ?_⟩
  simp only [add_dotProduct, dotProduct_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hQ, hQ', ← hQ₀, ← hv, hvβ]
  push_cast
  rw [hl, hm, dotProduct_comm α Z, dotProduct_comm β α,
    show (e : ℂ) = ((u ⬝ᵥ D.ν : ℤ) + α ⬝ᵥ β) / 2 by rw [← he', mul_div_cancel_left₀ _ two_ne_zero]]
  have h2 : (b : ℂ) ^ 2 = ħ / (2 * π * I) := by
    rw [hħ]
    field_simp
  rw [h2]
  field_simp
  ring

/-- The amount by which the translation of a line by `ħ = 2 π i b²` changes its angle. -/
def angleStep (b : ℂ) : ℝ :=
  2 * π * b.re / width b

omit [Fintype ι] [DecidableEq ι] in
/-- The translation of the lines at some angles gives the lines at other ones. -/
theorem exists_shapes_add (hb : 0 < b.re) (θ : ι → ℝ) (c : ι → ℤ) : ∃ r : ι → ℝ, ∀ x,
    (fun j => shapes b θ x j + c j * (2 * π * I * b ^ 2)) =
      shapes b (fun j => θ j + angleStep b * c j) (x + r) := by
  have hw := width_pos hb
  have hb₀ : b ≠ 0 := AndersenKashaev.ne_zero_of_re_pos hb
  set ρ : ℝ := (b + b⁻¹).im * angleStep b - 2 * π * b.im with hρ
  have h : 2 * π * I * b = I * (b + b⁻¹) * angleStep b + ρ := by
    have h1 : (2 * π * I * b : ℂ) = (2 * π : ℝ) * (I * b) := by push_cast; ring
    apply Complex.ext
    · rw [h1, re_ofReal_mul, I_mul_re, add_re, re_mul_ofReal, I_mul_re, ofReal_re, hρ]
      ring
    · rw [h1, im_ofReal_mul, I_mul_im, add_im, im_mul_ofReal, I_mul_im, ofReal_im, add_zero]
      change 2 * π * b.re = width b * (2 * π * b.re / width b)
      field_simp
  refine ⟨fun j => ρ * c j, fun x => funext fun j => ?_⟩
  have h2 : I * (1 + b ^ 2) = b * (I * (b + b⁻¹)) := by
    field_simp
    ring
  simp only [shapes, Pi.add_apply, h2]
  push_cast
  linear_combination b * c j * h

/-- The products of the equations act on the integrand by translations of the dilogarithms. -/
theorem shiftOperator_integrand_eq (hb : 0 < b.re) {θ : ι → ℝ} (hθ : ∀ j, 0 < θ j) (x : ι → ℝ)
    (c l m : ι → ℤ) :
    shiftOperator (shiftFactors (exp (2 * π * I * b ^ 2)) c)
      (fun l => integrand D b l m (shapes b θ x)) l = gaussianFactor D b l m (shapes b θ x) *
        ∏ j, tetrahedronDilog b (shapes b θ x j + (c j).toNat * (2 * π * I * b ^ 2)) := by
  have h (l : ι → ℤ) (j : ι) : integrand D b (l + Pi.single j 1) m (shapes b θ x) =
      exp (-shapes b θ x j) * integrand D b l m (shapes b θ x) := by
    simp only [integrand, gaussianFactor, ← mul_assoc, ← exp_add]
    congr 2
    have e : ∑ i, (m i / b ^ 2 - ((l + Pi.single j 1 : ι → ℤ) i : ℂ)) * shapes b θ x i =
        ∑ i, (m i / b ^ 2 - l i) * shapes b θ x i - shapes b θ x j := by
      simp only [Pi.add_apply, Pi.single_apply, Int.cast_add, Int.cast_ite, Int.cast_one,
        Int.cast_zero, sub_mul, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    rw [e]
    ring
  rw [shiftOperator_eq_eval h]
  simp only [integrand, shiftFactors, map_prod, map_sub, map_one, map_mul, eval_C, eval_X]
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun j _ =>
    (tetrahedronDilog_add_nat_mul hb (hθ j) (x j) (c j).toNat).symm)

/-- **The integrand of the state integral satisfies the equations up to a translation.** -/
theorem shiftOperator_integrand_translate (hb : 0 < b.re) (hB : D.B.det ≠ 0) (u l m : ι → ℤ)
    {θ θ' x x' : ι → ℝ} (hθ : ∀ j, 0 < θ j) (hθ' : ∀ j, 0 < θ' j)
    (h : (fun j => shapes b θ x j + (u ᵥ* D.B) j * (2 * π * I * b ^ 2)) = shapes b θ' x') :
    shiftOperator (shiftFactors (exp (2 * π * I * b ^ 2)) (u ᵥ* D.B))
      (fun l => integrand D b l m (shapes b θ x)) l = (-1) ^ (u ⬝ᵥ D.ν) * exp (2 * π * I * b ^ 2) ^
        ((u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B)) / 2 + l ⬝ᵥ (u ᵥ* D.B)) *
          shiftOperator (shiftFactors (exp (2 * π * I * b ^ 2)) (-(u ᵥ* D.B)))
            (fun l => integrand D b l m (shapes b θ' x')) (l + u ᵥ* D.A) := by
  rw [shiftOperator_integrand_eq hb hθ, shiftOperator_integrand_eq hb hθ',
    gaussianFactor_translate hB (AndersenKashaev.ne_zero_of_re_pos hb) u l m, h, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j _ => congrArg _ ?_
  have h1 (n : ℤ) : (n.toNat : ℂ) = n + (-n).toNat := by
    have : (n.toNat : ℤ) = n + (-n).toNat := by omega
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
  rw [← congrFun h j, Pi.neg_apply, h1]
  ring

end FurtherTheorems.StateIntegral
