import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.Prefactor
import Canon.StatementNotions.DescendantMatrix
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The state integral over shapes and over planes

The state integral of a Neumann–Zagier datum is an integral over the logarithmic shapes `Z` along
the lines of a strict angle structure, or one over `z = Z / (2 π b)` along a plane parallel to the
real one.

## Main results

* `FurtherTheorems.NeumannZagierIntegral.exists_hasStateIntegral_iff_stateIntegral`: the two integrals
  agree, up to an eighth root of unity.
-/

noncomputable section

open Complex MeasureTheory

open scoped Matrix Real

namespace FurtherTheorems.NeumannZagierIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The integrand over the logarithmic shapes, in terms of the one over the planes. -/
theorem stateIntegrand_eq (D : NeumannZagierDatum ι) {b : ℂ} (hb : b ≠ 0) (l m : ι → ℤ)
    (z : ι → ℂ) :
    D.stateIntegrand b (-l) m z =
      exp ((π * I + 2 * π * I * b ^ 2 / 2) ^ 2 / (2 * (2 * π * I * b ^ 2)) *
        ((fun j => (D.f j : ℂ)) ⬝ᵥ (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ))) *
      (StateIntegral.gaussianFactor D b l m (fun j => 2 * π * b * z j) *
        ∏ j, StateIntegral.tetrahedronDilog b (2 * π * b * z j)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hd (j : ι) : StateIntegral.tetrahedronDilog b (2 * π * b * z j) =
      faddeevPhiC b (I * (b + b⁻¹) / 2 - z j) := by
    rw [StateIntegral.tetrahedronDilog, mul_div_cancel_left₀ _ (by simp [hb])]
  have hz : (fun j => 2 * π * b * z j) = (2 * π * b) • z := rfl
  rw [NeumannZagierDatum.stateIntegrand, StateIntegral.gaussianFactor, Finset.prod_congr rfl
    fun j _ => hd j, mul_comm _ (∏ j, _), mul_left_comm, mul_assoc, ← exp_add, ← exp_add, hz]
  congr 2
  have hs : ∑ j, (m j / b ^ 2 - l j : ℂ) * (2 * π * b * z j) =
      2 * π * ∑ j, (b * (-l) j + b⁻¹ * m j : ℂ) * z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.neg_apply, Int.cast_neg]
    field_simp
    ring
  simp only [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hs]
  rw [← add_assoc, add_left_inj]
  set w := (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun i => (D.ν i : ℂ)
  change -π * I * (_ * (fun j => (D.f j : ℂ)) ⬝ᵥ w - _ + _) = _
  generalize (fun j => (D.f j : ℂ)) ⬝ᵥ w = x
  generalize z ⬝ᵥ w = y
  generalize z ⬝ᵥ D.quadraticMatrix *ᵥ z = u
  field_simp
  linear_combination
    (-I ^ 2 * (b ^ 2 + 1) ^ 2 * x + 4 * I * b * (b ^ 2 + 1) * y - 4 * b ^ 2 * u) * I_sq

/-- **The state integral over shapes and over planes.**  The state integral with the parameters `l`
and `m` is the integral over a plane `Im z = η` with the monomials `-l` and `m`, up to an eighth
root of unity that the datum determines.  The heights `η` are those of the strict angle structures
at which the integral converges absolutely. -/
theorem exists_hasStateIntegral_iff_stateIntegral (D : NeumannZagierDatum ι) :
    ∃ ζ : ℂ, ζ ^ 8 = 1 ∧ ∀ (b : ℂ) (l m : ι → ℤ) (s : ℂ) (E : Set (ι → ℝ)),
      E = {η | (∃ θ ∈ StateIntegral.strictAngles D, η = ((b + b⁻¹).re / (2 * π)) • θ) ∧
        Integrable fun t : ι → ℝ => D.stateIntegrand b (-l) m fun i => t i + η i * I} →
      (HasStateIntegral D b l m s ↔ 0 < b.re ∧ D.B.det ≠ 0 ∧ E.Nonempty ∧
        ∀ η ∈ E, ζ * D.stateIntegral b (-l) m η = s) := by
  by_cases hB : D.B.det = 0
  · exact ⟨1, one_pow 8, fun _ _ _ _ _ _ => iff_of_false (fun h => h.2.1 hB) fun h => h.2.1 hB⟩
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set N := Fintype.card ι
  let ζ : ℂ := (8 * π ^ 3 / D.B.det) ^ (1 / 2 : ℂ) / ((2 * π * I) ^ (1 / 2 : ℂ)) ^ 3 *
    √|(D.B.det : ℝ)| * (2 * π / ((2 * π) ^ (1 / 2 : ℂ) * (2 * π * I) ^ (1 / 2 : ℂ))) ^ N
  refine ⟨ζ, ?_, ?_⟩
  · have hd : (D.B.det : ℂ) ≠ 0 := Int.cast_ne_zero.2 hB
    have h2 (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by simp
    have h8 (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 8 = x ^ 4 := by rw [← h2 x, ← pow_mul, h2]
    have h24 (x : ℂ) : ((x ^ (1 / 2 : ℂ)) ^ 3) ^ 8 = x ^ 12 := by
      rw [← pow_mul, ← h2 x, ← pow_mul, h2]
    have hs : (√|(D.B.det : ℝ)| : ℂ) ^ 8 = D.B.det ^ 4 := by
      have h : √|(D.B.det : ℝ)| ^ 8 = D.B.det ^ 4 := by
        rw [pow_mul _ 2 4, Real.sq_sqrt (abs_nonneg _), Even.pow_abs (by decide)]
      rw [← ofReal_pow, h, ofReal_pow, ofReal_intCast]
    have h1 : (2 * π / ((2 * π) ^ (1 / 2 : ℂ) * (2 * π * I) ^ (1 / 2 : ℂ))) ^ 8 = 1 := by
      rw [div_pow, mul_pow (_ ^ (1 / 2 : ℂ)), h8, h8, mul_pow _ I, I_pow_four]
      field_simp
    rw [mul_pow, mul_pow, div_pow, h8, h24, hs, ← pow_mul, mul_comm N, pow_mul, h1, one_pow,
      mul_pow _ I, pow_mul I 4 3, I_pow_four]
    field_simp
    norm_num
  rintro b l m s _ rfl
  refine and_congr_right fun hb => and_congr_right fun _ => ?_
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  let f (θ t : ι → ℝ) : ℂ :=
    let Z : ι → ℂ := fun j => I * (1 + b ^ 2) * θ j + b * t j
    StateIntegral.gaussianFactor D b l m Z * ∏ j, StateIntegral.tetrahedronDilog b (Z j)
  let g (η t : ι → ℝ) : ℂ := D.stateIntegrand b (-l) m fun i => t i + η i * I
  let E : ℂ := exp ((π * I + 2 * π * I * b ^ 2 / 2) ^ 2 / (2 * (2 * π * I * b ^ 2)) *
    ((fun j => (D.f j : ℂ)) ⬝ᵥ (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ)))
  have hfg (θ t : ι → ℝ) : E * f θ t = g (((b + b⁻¹).re / (2 * π)) • θ)
      ((2 * π)⁻¹ • t + (-(b + b⁻¹).im / (2 * π)) • θ) := by
    refine Eq.trans ?_ (stateIntegrand_eq D hb0 l m _).symm
    have h : (fun j => I * (1 + b ^ 2) * θ j + b * t j) = fun j => 2 * π * b *
        ((((2 * π)⁻¹ • t + (-(b + b⁻¹).im / (2 * π)) • θ) j : ℝ) +
          ((((b + b⁻¹).re / (2 * π)) • θ) j : ℝ) * I) := by
      funext j
      have h1 := re_add_im (b + b⁻¹)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      have h2 (x y : ℂ) : 2 * π * b * ((2 * π : ℂ)⁻¹ * t j + -y / (2 * π) * θ j +
          x / (2 * π) * θ j * I) = b * t j + b * (-y + x * I) * θ j := by
        field_simp
        ring
      have h3 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
      rw [h2]
      linear_combination -b * I * θ j * h1 + b * (b + b⁻¹).im * θ j * I_sq - I * θ j * h3
    exact congrArg (fun Z : ι → ℂ => E * (StateIntegral.gaussianFactor D b l m Z *
      ∏ j, StateIntegral.tetrahedronDilog b (Z j))) h
  have key (θ : ι → ℝ) : (Integrable (f θ) ↔ Integrable (g (((b + b⁻¹).re / (2 * π)) • θ))) ∧
      prefactor D b * ∫ t, f θ t =
        ζ * D.stateIntegral b (-l) m (((b + b⁻¹).re / (2 * π)) • θ) := by
    set η := ((b + b⁻¹).re / (2 * π)) • θ
    set δ := (-(b + b⁻¹).im / (2 * π)) • θ
    have hE : E ≠ 0 := exp_ne_zero _
    have h2π : (2 * π)⁻¹ ≠ 0 := by positivity
    constructor
    · rw [← integrable_const_mul_iff hE.isUnit, funext (hfg θ),
        integrable_comp_smul_iff volume (fun t => g η (t + δ)) h2π]
      exact (measurePreserving_add_right volume δ).integrable_comp_emb (g := g η)
        (MeasurableEquiv.addRight δ).measurableEmbedding
    · have h : E * ∫ t, f θ t = (2 * π) ^ N * ∫ t, g η t := by
        rw [← integral_const_mul, funext (hfg θ),
          Measure.integral_comp_smul volume (fun t => g η (t + δ)), integral_add_right_eq_self,
          Module.finrank_fintype_fun_eq_card, inv_pow, inv_inv, abs_of_nonneg (by positivity),
          real_smul]
        push_cast
        rfl
      have h' : b / ((2 * π) ^ (1 / 2 : ℂ) * ((2 * π * I) ^ (1 / 2 : ℂ) * b)) * (2 * π) =
          2 * π / ((2 * π) ^ (1 / 2 : ℂ) * (2 * π * I) ^ (1 / 2 : ℂ)) := by
        field_simp
      calc _ = (8 * π ^ 3 / D.B.det) ^ (1 / 2 : ℂ) / ((2 * π * I) ^ (1 / 2 : ℂ) * b) ^ 3 *
            (b / ((2 * π) ^ (1 / 2 : ℂ) * ((2 * π * I) ^ (1 / 2 : ℂ) * b))) ^ N *
              (E * ∫ t, f θ t) := mul_assoc _ _ _
        _ = (8 * π ^ 3 / D.B.det) ^ (1 / 2 : ℂ) / ((2 * π * I) ^ (1 / 2 : ℂ) * b) ^ 3 *
            (2 * π / ((2 * π) ^ (1 / 2 : ℂ) * (2 * π * I) ^ (1 / 2 : ℂ))) ^ N * ∫ t, g η t := by
          rw [h, ← mul_assoc, mul_assoc (_ / _), ← mul_pow, h']
        _ = _ := by
          have hd : (√|(D.B.det : ℝ)| : ℂ) ≠ 0 := by simpa using hB
          change _ = ζ * ((b ^ 3 * √|(D.B.det : ℝ)| : ℂ)⁻¹ * ∫ t, g η t)
          generalize ∫ t, g η t = x
          simp only [ζ]
          field_simp
  constructor
  · rintro ⟨⟨θ, hθ, hi⟩, h⟩
    refine ⟨⟨_, ⟨θ, hθ, rfl⟩, (key θ).1.1 hi⟩, ?_⟩
    rintro _ ⟨⟨θ, hθ, rfl⟩, hi⟩
    exact (key θ).2.symm.trans (h θ ⟨hθ, (key θ).1.2 hi⟩)
  · rintro ⟨⟨_, ⟨θ, hθ, rfl⟩, hi⟩, h⟩
    exact ⟨⟨θ, hθ, (key θ).1.2 hi⟩, fun θ hθ =>
      (key θ).2.trans (h _ ⟨⟨θ, hθ.1, rfl⟩, (key θ).1.1 hθ.2⟩)⟩

end FurtherTheorems.NeumannZagierIntegral

end
