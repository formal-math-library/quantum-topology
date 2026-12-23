/-
The state integral of the figure-eight knot over the logarithmic shapes of its tetrahedra.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.Convergence
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightLine
import Canon.Lemmas.FurtherTheorems.StateIntegral.PlaneIntegral

/-!
# The figure-eight knot and its strict angle structures

For the matrices of the figure-eight knot the integral over the logarithmic shapes, at the angles of
a strict angle structure, is an integral over the plane, and so an integral over a line.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.mem_strictAngles_iff`: the strict angle structures.
* `FurtherTheorems.StateIntegral.FigureEight.integral_strictAngles`: where the integral converges, and
  its value as an integral over a line.
-/

noncomputable section

open Complex MeasureTheory AndersenKashaev

open scoped Matrix Real

namespace FurtherTheorems.StateIntegral.FigureEight

variable {b : ℂ} {D : NeumannZagierDatum Bool} {l m : Bool → ℤ} {θ : Bool → ℝ}

/-- The vector `B⁻¹ν` of the figure-eight knot. -/
theorem inv_B_mulVec (hD : HasMatrices D) :
    ((D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ)) = fun _ => 1 := by
  rw [inv_B hD, hD.ν]
  funext i
  cases i <;> norm_num [Matrix.mulVec, dotProduct]

/-- The strict angle structures of the figure-eight knot. -/
theorem mem_strictAngles_iff (hD : HasMatrices D) :
    θ ∈ strictAngles D ↔ 0 < θ false ∧ 0 < θ true ∧ θ false + θ true < π := by
  constructor
  · rintro ⟨θ'', hp, h⟩
    have h0 := congrFun h false
    have h1 := congrFun h true
    simp [hD.A, hD.B, hD.ν, Matrix.mulVec, dotProduct] at h0 h1
    have := hp false
    have := hp true
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨fun _ => π - θ false - θ true, ?_, ?_⟩
    · rintro (_ | _) <;> exact ⟨by assumption, by linarith, by linarith⟩
    · funext i
      cases i <;> simp [hD.A, hD.B, hD.ν, Matrix.mulVec, dotProduct] <;> ring

/-- The integrand over the logarithmic shapes in the coordinates of the plane. -/
theorem integrand_eq_mul_planeKernel (hD : HasMatrices D) (hb : b ≠ 0) (t : Bool → ℝ) :
    let Z : Bool → ℂ := fun j => I * (1 + b ^ 2) * θ j + b * t j
    let w : Bool → ℂ := fun j => I * ((b + b⁻¹) / 2) * (1 - θ j / π : ℝ)
    gaussianFactor D b l m Z * ∏ j, tetrahedronDilog b (Z j) =
      exp (-(π * I * (b + b⁻¹) *
        (frequency b (l false) (m false) + frequency b (l true) (m true)))) *
        planeKernel b (frequency b (l false) (m false)) (frequency b (l true) (m true))
          ((-(2 * π)⁻¹ * t false : ℝ) + w false) ((-(2 * π)⁻¹ * t true : ℝ) + w true) := by
  intro Z w
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hx (j : Bool) : tetrahedronDilog b (Z j) = faddeevPhiC b ((-(2 * π)⁻¹ * t j : ℝ) + w j) := by
    rw [tetrahedronDilog, dilogPoint_line hb]
  have hZ (j : Bool) : Z j = π * I * (1 + b ^ 2) - 2 * π * b * ((-(2 * π)⁻¹ * t j : ℝ) + w j) := by
    rw [← dilogPoint_line hb]
    simp only [Z]
    field_simp
    ring
  simp only [hx, Fintype.prod_bool, planeKernel]
  have key : gaussianFactor D b l m Z = exp (-(π * I * (b + b⁻¹) *
      (frequency b (l false) (m false) + frequency b (l true) (m true)))) *
        exp (-(π * I * (((-(2 * π)⁻¹ * t false : ℝ) + w false) +
          ((-(2 * π)⁻¹ * t true : ℝ) + w true)) ^ 2) - π * (b + b⁻¹) *
            (((-(2 * π)⁻¹ * t false : ℝ) + w false) + ((-(2 * π)⁻¹ * t true : ℝ) + w true)) +
          2 * π * (frequency b (l false) (m false) * ((-(2 * π)⁻¹ * t false : ℝ) + w false) +
            frequency b (l true) (m true) * ((-(2 * π)⁻¹ * t true : ℝ) + w true))) := by
    rw [← exp_add, gaussianFactor, quadraticMatrix_eq hD, inv_B hD, hD.ν]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, Matrix.of_apply, hZ, frequency]
    generalize ((-(2 * π)⁻¹ * t false : ℝ) : ℂ) + w false = x
    generalize ((-(2 * π)⁻¹ * t true : ℝ) : ℂ) + w true = y
    simp
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [key]
  ring

/-- **The integral over the logarithmic shapes** at the angles of a strict angle structure: where it
converges absolutely, and its value as an integral over a line. -/
theorem integral_strictAngles (hD : HasMatrices D) (hb : 0 < b.re) (hθ : θ ∈ strictAngles D) :
    let y : Bool → ℝ := fun j => width b / 2 * (1 - θ j / π)
    let f : (Bool → ℝ) → ℂ := fun t =>
      let Z : Bool → ℂ := fun j => I * (1 + b ^ 2) * θ j + b * t j
      gaussianFactor D b l m Z * ∏ j, tetrahedronDilog b (Z j)
    (∀ j, y j ∈ Set.Ioo 0 (width b / 2)) ∧
    (Integrable f ↔ ∀ j,
      y false + y true - width b / 2 + (frequency b (l j) (m j)).re ∈ Set.Ioo 0 (y j)) ∧
    (Integrable f → ∫ t, f t =
      4 * π ^ 2 * exp (-(π * I * (((b + b⁻¹) / 2) ^ 2 + 1 / 4 + (b + b⁻¹) *
        frequency b (l false) (m false) + frequency b (l true) (m true) ^ 2))) *
          ∫ t : ℝ, lineIntegrand b l m (t + y false * I)) := by
  intro y f
  obtain ⟨h0, h1, h2⟩ := (mem_strictAngles_iff hD).1 hθ
  have hθ' (j : Bool) : θ j ∈ Set.Ioo 0 π := by
    cases j <;> exact ⟨by assumption, by linarith⟩
  have hπ := Real.pi_pos
  set u := frequency b (l false) (m false)
  set v := frequency b (l true) (m true)
  let w : Bool → ℂ := fun j => I * ((b + b⁻¹) / 2) * (1 - θ j / π : ℝ)
  have hw (j : Bool) : (w j).im = y j := by
    rw [im_line]
    simp only [y]
    field_simp
  have hw' (j : Bool) : |(w j).im| < width b / 2 := abs_im_line_lt hb (hθ' j)
  have hy (j : Bool) : y j ∈ Set.Ioo 0 (width b / 2) := by
    have h3 : 0 < 1 - θ j / π := sub_pos.2 ((div_lt_one hπ).2 (hθ' j).2)
    have h4 := hw' j
    rw [hw, abs_lt] at h4
    exact ⟨mul_pos (half_pos (width_pos hb)) h3, h4.2⟩
  obtain ⟨e, he, he'⟩ := exists_measurePreserving
  let P : ℝ × ℝ → ℂ := fun s => planeKernel b u v (s.1 + w false) (s.2 + w true)
  set κ := exp (-(π * I * (b + b⁻¹) * (u + v)))
  have hf : f = fun t => κ * (P ∘ e) ((-(2 * π)⁻¹) • t) := funext fun t => by
    simp only [f, P, Function.comp_apply, he', Pi.smul_apply, smul_eq_mul]
    exact integrand_eq_mul_planeKernel hD (AndersenKashaev.ne_zero_of_re_pos hb) t
  have hc : -(2 * π)⁻¹ ≠ 0 := by simp [hπ.ne']
  have hint : Integrable f ↔ Integrable P := by
    rw [hf, integrable_const_mul_iff (exp_ne_zero _).isUnit,
      integrable_comp_smul_iff volume (P ∘ e) hc, he.integrable_comp_emb e.measurableEmbedding]
  refine ⟨hy, ?_, fun h => ?_⟩
  · rw [hint, integrable_planeKernel_iff hb (hw' _) (hw' _), hw, hw, Bool.forall_bool]
  · have h3 : ∫ t, (P ∘ e) t = ∫ s, P s := he.integral_comp e.measurableEmbedding P
    have h4 : ∫ s : ℝ, exp (2 * π * (u - v) * (s + w false)) *
        (faddeevPhiC b (s + w false) / faddeevPhiC b (-(s + w false) - I * v)) =
          ∫ t : ℝ, lineIntegrand b l m (t + y false * I) := by
      rw [← integral_add_right_eq_self (fun t : ℝ => lineIntegrand b l m (t + y false * I))
        (w false).re]
      refine integral_congr_ae (.of_forall fun s => ?_)
      have h5 : (s + (w false).re : ℝ) + y false * I = s + w false := by
        rw [← hw, ofReal_add, add_assoc, re_add_im]
      simp only [h5, lineIntegrand, u, v]
    rw [hf, integral_const_mul, Measure.integral_comp_smul volume (P ∘ e), h3,
      integral_planeKernel hb (hw' _) (hw' _) (hint.1 h), h4, Module.finrank_fintype_fun_eq_card,
      Fintype.card_bool, real_smul, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [mul_right_comm, ← exp_add, mul_comm]
    congr 1
    · rw [neg_sq, inv_pow, inv_inv, abs_of_pos (by positivity)]
      push_cast
      ring
    · congr 1
      ring

/-- **The integral over the logarithmic shapes** is a constant times the integral of the
one-dimensional integrand over a line. -/
theorem exists_line_of_hasShapeIntegral (hD : HasMatrices D) {v : ℂ}
    (h : HasShapeIntegral D b l m v) :
    let ω : Bool → ℂ := fun j => frequency b (l j) (m j)
    ∃ y : ℝ, (ω false - ω true).re < y ∧ -(ω false).re < y ∧ y < ((b + b⁻¹) / 2).re ∧
      y < ((b + b⁻¹) / 2 - ω true).re ∧
      v = 4 * π ^ 2 * exp (-(π * I * (((b + b⁻¹) / 2) ^ 2 + 1 / 4 + (b + b⁻¹) * ω false +
        ω true ^ 2))) * ∫ t : ℝ, lineIntegrand b l m (t + y * I) := by
  intro ω
  obtain ⟨hb, -, ⟨θ, hθ⟩, h⟩ := h
  obtain ⟨hy, hint, hv⟩ := integral_strictAngles (l := l) (m := m) hD hb hθ.1
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := Bool.forall_bool.1 (hint.1 hθ.2)
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := Bool.forall_bool.1 hy
  refine ⟨_, ?_, ?_, ?_, ?_, (h θ hθ).symm.trans (hv hθ.2)⟩ <;> simp only [sub_re, re_half, ω] <;>
    linarith

/-- **The value of the integral over the logarithmic shapes**, in terms of two solutions `w` at
`exp (2 π i b²)` and two solutions `w'` at `exp (-2 π i / b²)`. -/
theorem eq_of_hasShapeIntegral (hD : HasMatrices D) {v τ σ : ℂ} (hτ : τ = b ^ 2)
    (hσ : σ = -τ⁻¹) (hτ₀ : 0 < τ.im) (h : HasShapeIntegral D b l m v) {w w' : Fin 2 → ℂ}
    (hw : ∀ i, ∃ N : ℕ, ∀ M ≥ N, jet ((1 + τ) / 2) i (translateSum τ (l false) (l true) M) =
      weight τ (l false) (l true) * eulerProduct τ ((1 + τ) / 2) ^ 2 * w i)
    (hw' : ∀ i, ∃ N : ℕ, ∀ M ≥ N, jet ((1 + σ) / 2) i (translateSum σ (m false) (m true) M) =
      weight σ (m false) (m true) * eulerProduct σ ((1 + σ) / 2) ^ 2 * w' i) :
    v = 2 * π ^ 2 * exp (-(π * I / 4)) * (wave (-τ / 8) * wave (σ / 8) *
      wave σ ^ (m false * m true) * (b⁻¹ * w 0 * w' 1 - b * w 1 * w' 0)) := by
  have him : 0 < b.im := by
    have := h.1
    rw [hτ, pow_two, mul_im] at hτ₀
    by_contra! h0
    nlinarith
  obtain ⟨y, h₁, h₂, h₃, h₄, hv⟩ := exists_line_of_hasShapeIntegral hD h
  exact hv.trans (integral_lineIntegrand_eq h.1 him h₂ h₁ h₃ h₄ hτ hσ hw hw')

end FurtherTheorems.StateIntegral.FigureEight
