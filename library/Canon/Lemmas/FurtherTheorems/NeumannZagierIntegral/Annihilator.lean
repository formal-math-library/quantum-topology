/-
The q-difference equations of the state integral of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.Annihilator
import Canon.FurtherTheorems.NeumannZagierIntegral

/-!
# The q-difference equations of the state integral of the figure-eight knot

* `FurtherTheorems.NeumannZagierIntegral.FigureEight.mem_solutions_iff`: the solutions of all linear
  q-difference equations of the state integral are those of two equations of first order.
-/

open FurtherTheorems.StateIntegral.FigureEight

open scoped Matrix

namespace FurtherTheorems.NeumannZagierIntegral.FigureEight

open Complex in
open scoped Real in
/-- The prefactor as a function of `b`. -/
private theorem exists_prefactor_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : NeumannZagierDatum ι} (hB : D.B.det ≠ 0) :
    ∃ (c : ℂ) (x : ℚ), c ≠ 0 ∧ ∀ b : ℂ, b ≠ 0 →
    prefactor D b = c * b ^ (-3 : ℤ) *
      (exp (2 * π * I * b ^ 2 * x) * exp (-(2 * π * I) / b ^ 2 * (-x : ℚ))) := by
  have h (x y : ℂ) (hx : x ≠ 0) : x ^ y ≠ 0 := fun h => hx ((cpow_eq_zero_iff x y).1 h).1
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hB' : (D.B.det : ℂ) ≠ 0 := Int.cast_ne_zero.2 hB
  have hR : (2 * π * I) ^ (1 / 2 : ℂ) ≠ 0 := h _ _ (by simp)
  have hS : (2 * π : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := h _ _ (by simp)
  have hC : (8 * π ^ 3 / D.B.det : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := h _ _ (div_ne_zero (by simp) hB')
  set x : ℚ :=
    ((fun j => (D.f j : ℚ)) ⬝ᵥ (D.B.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun j => (D.ν j : ℚ)) / 8 with hx
  have hi : (D.B.map (Int.cast : ℤ → ℂ))⁻¹ = (D.B.map (Int.cast : ℤ → ℚ))⁻¹.map (Rat.cast) := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 : (D.B.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
      have := (Int.castRingHom ℚ).map_det D.B
      rw [RingHom.mapMatrix_apply] at this
      exact fun h0 => hB (Int.cast_injective (α := ℚ) ((this.trans h0).trans Int.cast_zero.symm))
    have h2 := congrArg (Matrix.map · (Rat.castHom ℂ))
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h1))
    rw [Matrix.map_mul, Matrix.map_map, Matrix.map_one _ (map_zero _) (map_one _)] at h2
    refine Eq.trans ?_ h2
    congr 1
  have hs : ((fun j => (D.f j : ℂ)) ⬝ᵥ (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ)) =
      8 * x := by
    rw [hi, hx]
    simp [dotProduct, Matrix.mulVec]
    ring
  refine ⟨(8 * π ^ 3 / D.B.det) ^ (1 / 2 : ℂ) / ((2 * π * I) ^ (1 / 2 : ℂ)) ^ 3 *
    ((2 * π) ^ (1 / 2 : ℂ) * (2 * π * I) ^ (1 / 2 : ℂ))⁻¹ ^ Fintype.card ι * exp (4 * π * I * x), x,
    mul_ne_zero (mul_ne_zero (div_ne_zero hC (pow_ne_zero 3 hR)) (pow_ne_zero _ (inv_ne_zero
      (mul_ne_zero hS hR)))) (exp_ne_zero _), fun b hb => ?_⟩
  have e₁ : b / ((2 * π) ^ (1 / 2 : ℂ) * ((2 * π * I) ^ (1 / 2 : ℂ) * b)) =
      ((2 * π) ^ (1 / 2 : ℂ) * (2 * π * I) ^ (1 / 2 : ℂ))⁻¹ := by
    field_simp
  have e₂ : (π * I + 2 * π * I * b ^ 2 / 2) ^ 2 / (2 * (2 * π * I * b ^ 2)) * (8 * x) =
      4 * π * I * x + (2 * π * I * b ^ 2 * x + -(2 * π * I) / b ^ 2 * (-x : ℚ)) := by
    push_cast
    field_simp
    ring
  rw [prefactor, hs, e₁, e₂, exp_add, exp_add, mul_pow, zpow_neg]
  field_simp

/-- The prefactor is not zero. -/
private theorem prefactor_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : NeumannZagierDatum ι} {b : ℂ} (hb : b ≠ 0) (hB : D.B.det ≠ 0) : prefactor D b ≠ 0 := by
  obtain ⟨c, x, hc, h⟩ := exists_prefactor_eq hB
  simp [h b hb, hc, hb]

/-- **The solutions for the figure-eight knot** are those of two equations of first order. -/
theorem mem_solutions_iff {D : NeumannZagierDatum Bool} (hD : HasMatrices D) {K : Type*} [Field K]
    [Algebra ℂ K] {q : K} (hq : q ≠ 0) {y : (Bool → ℤ) → K} :
    y ∈ solutions D q ↔
      (∀ a b, y (pair a b) - y (pair (a + 1) b) = -q ^ (a + 1) * y (pair (a + 1) (b + 1))) ∧
        ∀ a b, y (pair a b) - y (pair a (b + 1)) = -q ^ (b + 1) * y (pair (a + 1) (b + 1)) := by
  refine Iff.trans ?_ (forall_sum_eq_zero_iff hD hq)
  have hp {b : ℂ} (hb : 0 < (b ^ 2).im) : prefactor D b ≠ 0 :=
    prefactor_ne_zero (fun h => by simp [h] at hb) (by rw [hD.B]; decide)
  have hq' (z : ℂ) : Function.Periodic.qParam 1 z = Complex.exp (2 * Real.pi * Complex.I * z) := by
    simp [Function.Periodic.qParam]
  refine forall₅_congr fun n c k e s => imp_congr_left ⟨fun h b l m v hb hv => ?_,
    fun h τ b l m v hb hv => ?_⟩
  · have h1 := h ⟨b ^ 2, hb⟩ b l m (fun i => prefactor D b * v i) (pow_two b).symm fun i => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hv i
      exact ⟨h₁, h₂, h₃, fun θ hθ => (congrArg (prefactor D b * ·) (h₄ θ hθ) :)⟩
    simp only [hq', mul_left_comm _ (prefactor D b), ← Finset.mul_sum] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hp hb)
  · have hb' : 0 < (b ^ 2).im := by
      rw [pow_two, hb]
      exact τ.im_pos
    have h1 := h b l m (fun i => v i / prefactor D b) hb' fun i => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hv i
      exact ⟨h₁, h₂, h₃, fun θ hθ =>
        (eq_div_iff (hp hb')).2 ((mul_comm _ _).trans (h₄ θ hθ))⟩
    rw [hq', ← hb, ← pow_two]
    simpa only [← mul_div_assoc, ← Finset.sum_div, div_eq_zero_iff, hp hb', or_false] using h1

end FurtherTheorems.NeumannZagierIntegral.FigureEight
