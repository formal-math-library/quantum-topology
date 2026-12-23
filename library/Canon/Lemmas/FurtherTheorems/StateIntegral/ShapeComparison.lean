/-
The integral over the logarithmic shapes as a state integral.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.ContourValue
import Canon.Lemmas.FurtherTheorems.StateIntegral.Convergence

/-!
# The two forms of the state integral of a triangulation

In the variables `x` with `Z = π i (1 + b²) - 2 π b x` the integral over the logarithmic shapes `Z`
is the state integral with the quadratic form `B⁻¹ A`, up to a factor that does not depend on the
shapes.

## Main results

* `FurtherTheorems.StateIntegral.HasShapeIntegral.hasStateIntegral`
-/

noncomputable section

open Complex MeasureTheory AndersenKashaev

open scoped Matrix Real

namespace FurtherTheorems.StateIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι} {b : ℂ} {l m : ι → ℤ}
  {s : ℂ}

/-- The shift `B⁻¹ (ν - A 1)` of the parameters. -/
def shift (D : NeumannZagierDatum ι) : ι → ℂ :=
  (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun i => D.ν i - ∑ j, D.A i j

/-- The factor by which the two integrands differ. -/
def shapeFactor (D : NeumannZagierDatum ι) (b : ℂ) (l m : ι → ℤ) : ℂ :=
  gaussianFactor D b l m fun _ => π * I * (1 + b ^ 2)

theorem shapeFactor_ne_zero : shapeFactor D b l m ≠ 0 := exp_ne_zero _

/-- **The integrand in the variables `x`.** -/
theorem integrand_eq (hb : b ≠ 0) (hB : D.B.det ≠ 0) (x : ι → ℂ) :
    integrand D b l m (fun j => π * I * (1 + b ^ 2) - 2 * π * b * x j) =
      shapeFactor D b l m * ((∏ j, faddeevPhiC b (x j) ^ (1 : ι → ℕ) j) *
        exp (-(π * I * (x ⬝ᵥ D.quadraticMatrix *ᵥ x)) + 2 * π * ∑ j,
          ((l j + shift D j / 2) * b - (m j - shift D j / 2) / b) * x j)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 (j : ι) : tetrahedronDilog b (π * I * (1 + b ^ 2) - 2 * π * b * x j) =
      faddeevPhiC b (x j) ^ (1 : ι → ℕ) j := by
    rw [Pi.one_apply, pow_one, tetrahedronDilog]
    congr 1
    field_simp
    ring
  rw [integrand, shapeFactor]
  change gaussianFactor D b l m _ *
    ∏ j, tetrahedronDilog b (π * I * (1 + b ^ 2) - 2 * π * b * x j) = _
  simp only [h1]
  rw [mul_left_comm, mul_comm]
  congr 1
  set Q := D.quadraticMatrix with hQ
  set β := (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ) with hβ
  have hw : shift D = β - Q *ᵥ 1 := by
    rw [hβ, hQ, NeumannZagierDatum.quadraticMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub,
      shift]
    congr 1
    funext i
    simp [Matrix.mulVec, dotProduct]
  have hs : (1 : ι → ℂ) ⬝ᵥ Q *ᵥ x = x ⬝ᵥ Q *ᵥ 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ConjectureProofs.Resurgence.quadraticMatrix_transpose D hB, dotProduct_comm]
  set ζ : ℂ := π * I * (1 + b ^ 2) with hζ
  have hZ : (fun j => ζ - 2 * π * b * x j) = ζ • (1 : ι → ℂ) - (2 * π * b) • x := by
    funext j
    simp
  have h2 : ∑ j, ((l j + shift D j / 2) * b - (m j - shift D j / 2) / b) * x j =
      ∑ j, (l j * b - m j / b) * x j + (b + b⁻¹) / 2 * (x ⬝ᵥ β - x ⬝ᵥ Q *ᵥ 1) := by
    rw [← dotProduct_sub, ← hw, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    ring
  have h3 : ∑ j, (m j / b ^ 2 - l j) * (ζ - 2 * π * b * x j) =
      ∑ j, (m j / b ^ 2 - l j) * ζ + 2 * π * ∑ j, (l j * b - m j / b) * x j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    ring
  rw [h2, gaussianFactor, gaussianFactor, h3, ← hQ, ← hβ, hZ, ← exp_add,
    show (fun _ : ι => ζ) = ζ • (1 : ι → ℂ) by funext j; simp]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hs]
  generalize ∑ j, (l j * b - m j / b) * x j = S₁, ∑ j, (m j / b ^ 2 - l j) * ζ = S₂,
    x ⬝ᵥ Q *ᵥ 1 = p₁, x ⬝ᵥ β = p₂, x ⬝ᵥ Q *ᵥ x = p₃, (1 : ι → ℂ) ⬝ᵥ Q *ᵥ 1 = p₄,
    (1 : ι → ℂ) ⬝ᵥ β = p₅
  congr 1
  rw [hζ]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- The lines of the variables `x` at the heights `ε` are those of the shapes at certain angles. -/
theorem sub_eq_shapes (hb : 0 < b.re) (ε t : ι → ℝ) :
    (fun j => π * I * (1 + b ^ 2) - 2 * π * b * (t j + ε j * I)) =
      shapes b (fun j => π - 2 * π * ε j / width b)
        (-(2 * π) • t + fun j => -((b + b⁻¹).im * (2 * π * ε j / width b))) := by
  have hb₀ : b ≠ 0 := Complex.ne_zero_of_re_pos hb
  have hw : (width b : ℂ) ≠ 0 := ofReal_ne_zero.2 (width_pos hb).ne'
  have h1 : b + b⁻¹ = width b + (b + b⁻¹).im * I := (re_add_im (b + b⁻¹)).symm
  have h2 : 1 + b ^ 2 = b * (width b + (b + b⁻¹).im * I) := by
    rw [← h1]
    field_simp
    ring
  funext j
  rw [shapes, h2]
  generalize (b + b⁻¹).im = V
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- **The two integrals** over lines that correspond to each other. -/
theorem integrable_and_integral_eq (hb : 0 < b.re) (hB : D.B.det ≠ 0) (ε : ι → ℝ) :
    let f : (ι → ℝ) → ℂ := fun t => (∏ j, faddeevPhiC b (t j + ε j * I) ^ (1 : ι → ℕ) j) *
      exp (-(π * I * ((fun j => (t j + ε j * I : ℂ)) ⬝ᵥ D.quadraticMatrix *ᵥ
        fun j => (t j + ε j * I : ℂ))) + 2 * π * ∑ j,
          ((l j + shift D j / 2) * b - (m j - shift D j / 2) / b) * (t j + ε j * I))
    let g : (ι → ℝ) → ℂ := fun t =>
      integrand D b l m (shapes b (fun j => π - 2 * π * ε j / width b) t)
    (Integrable f ↔ Integrable g) ∧
      ∫ t, g t = (2 * π) ^ Fintype.card ι * shapeFactor D b l m * ∫ t, f t := by
  intro f g
  have hb₀ : b ≠ 0 := Complex.ne_zero_of_re_pos hb
  set v : ι → ℝ := fun j => -((b + b⁻¹).im * (2 * π * ε j / width b)) with hv
  have h1 (t : ι → ℝ) : shapeFactor D b l m * f t = g (-(2 * π) • t + v) := by
    rw [← integrand_eq hb₀ hB]
    exact congrArg _ (sub_eq_shapes hb ε t)
  have hπ : -(2 * π) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · rw [← integrable_const_mul_iff (isUnit_iff_ne_zero.2 (shapeFactor_ne_zero (D := D) (b := b)
      (l := l) (m := m))) f]
    simp only [h1]
    rw [integrable_comp_smul_iff volume (fun t => g (t + v)) hπ]
    refine ⟨fun h => ?_, fun h => h.comp_add_right v⟩
    simpa using h.comp_add_right (-v)
  · have h2 : ∫ t, shapeFactor D b l m * f t = |((-(2 * π)) ^ Module.finrank ℝ (ι → ℝ))⁻¹| •
        ∫ t, g t := by
      simp only [h1]
      rw [Measure.integral_comp_smul volume (fun t => g (t + v)), integral_add_right_eq_self g v]
    rw [integral_const_mul, Module.finrank_fintype_fun_eq_card, abs_inv, abs_pow, abs_neg,
      abs_of_pos Real.two_pi_pos, real_smul] at h2
    rw [mul_assoc, h2]
    push_cast
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ (by simp [Real.pi_ne_zero]))]

/-- **The integral over the shapes is the state integral** with the quadratic form `B⁻¹ A`, up to a
factor that does not depend on the shapes. -/
theorem HasShapeIntegral.hasStateIntegral (h : HasShapeIntegral D b l m s) :
    HasStateIntegral D.quadraticMatrix 1 (fun j => l j + shift D j / 2)
      (fun j => m j - shift D j / 2) b
        (s / ((2 * π) ^ Fintype.card ι * shapeFactor D b l m)) := by
  obtain ⟨hb, hB, ⟨θ, ⟨θ'', hθ, hg⟩, hi⟩, hs⟩ := h
  have hw := width_pos hb
  have hπ := Real.pi_pos
  choose q hq using ConjectureProofs.Resurgence.exists_rat_quadraticMatrix D
  have hA : D.quadraticMatrix = (Matrix.of fun i j => (q i j : ℝ)).map ofReal := by
    ext i j
    simp [hq]
  let ε : ι → ℝ := fun j => width b * (π - θ j) / (2 * π)
  have hε (j : ι) : 0 < ε j ∧ ε j < width b / 2 := by
    have h1 := (hθ j).1
    have h2 : 0 < π - θ j := by linarith [(hθ j).2]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have e : (fun j => π - 2 * π * ε j / width b) = θ := by
    funext j
    simp only [ε]
    field_simp
    ring
  obtain ⟨h1, h2⟩ := integrable_and_integral_eq (l := l) (m := m) hb hB ε
  rw [e] at h1 h2
  have key := Supplements.StateIntegral.hasStateIntegral_of_integrable
    (A := Matrix.of fun i j => (q i j : ℝ)) (B := 1) (l := fun j => l j + shift D j / 2)
    (m := fun j => m j - shift D j / 2) (ε := ε) (δ := 0) hb
    (fun j => ⟨(hε j).1, le_rfl, by simpa, by simpa [width] using (hε j).2⟩)
  rw [← hA] at key
  have hf : Supplements.StateIntegral.contourIntegrand D.quadraticMatrix 1
      (fun j => l j + shift D j / 2) (fun j => m j - shift D j / 2) b ε 0 =
        fun t : ι → ℝ => (∏ j, faddeevPhiC b (t j + ε j * I) ^ (1 : ι → ℕ) j) *
          exp (-(π * I * ((fun j => (t j + ε j * I : ℂ)) ⬝ᵥ D.quadraticMatrix *ᵥ
            fun j => (t j + ε j * I : ℂ))) + 2 * π * ∑ j,
              ((l j + shift D j / 2) * b - (m j - shift D j / 2) / b) * (t j + ε j * I)) := by
    funext t
    simp [Supplements.StateIntegral.contourIntegrand]
  rw [hf] at key
  convert key (h1.2 hi) using 1
  rw [div_eq_iff (mul_ne_zero (pow_ne_zero _ (by simp [Real.pi_ne_zero])) shapeFactor_ne_zero),
    mul_comm, ← h2]
  exact (hs θ ⟨⟨θ'', hθ, hg⟩, hi⟩).symm

end FurtherTheorems.StateIntegral

end
