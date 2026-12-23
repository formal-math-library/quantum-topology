/-
Powers and conjugates of non-hyperbolic elements of a model.
-/
import Canon.Lemmas.Kleinian.Tile.AccidentalCurve
import Canon.Lemmas.Kleinian.Tile.CapCusp

/-!
# No accidental parabolics from the peripheral ones

If every peripheral parabolic of a component is parabolic in the model, then so is every element
of which a nonzero power is conjugate to a power of a peripheral one: an automorphism of the
half-plane is hyperbolic exactly when one, equivalently every, nonzero power of it is.

## Main results

* `Kleinian.Tile.four_lt_sq_trace_zpow_iff`: powers.
* `Kleinian.Tile.sq_trace_le_four_of_conj_zpow`: the step from a peripheral element.
* `Kleinian.Tile.sq_trace_le_four_of_peripheral`: at a cap of a component.
-/

open Complex Set Hyperbolic
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Tile

/-- A matrix acting as a dilation is diagonal with different entries. -/
theorem diagonal_of_smul_eq_mul {M : SL(2, ℝ)} {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1)
    (h : ∀ z : UpperHalfPlane, ((M • z : UpperHalfPlane) : ℂ) = c * z) :
    M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 ≠ M 1 1 := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M.2
  have key : ∀ s : ℝ, 0 < s →
      M 0 1 = -(c * M 1 0 * s ^ 2) ∧ M 0 0 = c * M 1 1 := fun s hs => by
    let z : UpperHalfPlane := ⟨(s : ℂ) * I, by simpa using hs⟩
    have hne : (M 1 0 : ℂ) * z + M 1 1 ≠ 0 := by
      simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero (M : GL (Fin 2) ℝ) z
    have hz := h z
    rw [UpperHalfPlane.coe_specialLinearGroup_apply] at hz
    simp at hz
    rw [div_eq_iff hne] at hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp [z] at hre him
    exact ⟨by linear_combination hre, mul_right_cancel₀ hs.ne' (by linear_combination him)⟩
  obtain ⟨h1, h2⟩ := key 1 one_pos
  obtain ⟨h3, -⟩ := key 2 two_pos
  have h10 : M 1 0 = 0 := by
    have : c * M 1 0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hc.ne'
  refine ⟨by rw [h1, h10]; ring, h10, fun e => hc1 ?_⟩
  have h11 : M 1 1 ≠ 0 := fun e' => by rw [e', e, h10] at hdet; simp [e'] at hdet
  exact mul_right_cancel₀ h11 (by rw [one_mul, ← h2, e])

/-- The trace of a conjugate. -/
theorem trace_conj_real (A f : SL(2, ℝ)) :
    (A⁻¹ * f * A) 0 0 + (A⁻¹ * f * A) 1 1 = f 0 0 + f 1 1 := by
  have h : ((A⁻¹ * f * A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (f : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  simpa [Matrix.trace_fin_two] using h

/-- A power of an automorphism of the half-plane is hyperbolic exactly when the automorphism is,
unless the exponent is zero. -/
theorem four_lt_sq_trace_zpow_iff (f : SL(2, ℝ)) {n : ℤ} (hn : n ≠ 0) :
    4 < ((f ^ n) 0 0 + (f ^ n) 1 1) ^ 2 ↔ 4 < (f 0 0 + f 1 1) ^ 2 := by
  constructor <;> intro hh
  · by_contra htr
    obtain ⟨A, c, hc, hc1, hA⟩ := exists_smul_eq_mul_of_four_lt hh
    obtain ⟨h01, h10, hne⟩ := diagonal_of_smul_eq_mul hc hc1 hA
    set M := A⁻¹ * f ^ n * A
    set R := A⁻¹ * f * A
    have hcomm : M * R = R * M := by simp only [M, R]; group
    have e : ∀ i j, (M * R) i j = (R * M) i j := fun i j => by rw [hcomm]
    have hR01 : R 0 1 = 0 := by
      have := e 0 1
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h01] at this
      exact (mul_eq_zero.1 (show (M 0 0 - M 1 1) * R 0 1 = 0 by
        linear_combination this)).resolve_left
        (sub_ne_zero.2 hne)
    have hR10 : R 1 0 = 0 := by
      have := e 1 0
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h10] at this
      exact (mul_eq_zero.1 (show (M 0 0 - M 1 1) * R 1 0 = 0 by
        linear_combination -this)).resolve_left
        (sub_ne_zero.2 hne)
    have hdet : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact R.2
    rw [hR01, zero_mul, sub_zero] at hdet
    rw [← trace_conj_real A f] at htr
    have heq : R 0 0 = R 1 1 := by nlinarith [sq_nonneg (R 0 0 - R 1 1)]
    have hR : R = 1 ∨ R = -1 := by
      rw [heq] at hdet
      rcases mul_self_eq_one_iff.1 hdet with h | h
      · exact Or.inl (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
          fin_cases i <;> fin_cases j <;> simp [heq, h, hR01, hR10])
      · exact Or.inr (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
          fin_cases i <;> fin_cases j <;> simp [heq, h, hR01, hR10])
    have hM : M = R ^ n := by simp only [M, R]; rw [← MulAut.conj_symm_apply, map_zpow]; rfl
    refine hne ?_
    rcases hR with h | h <;> rw [hM, h]
    · simp
    · rcases Int.even_or_odd n with he | ho
      · simp [he.neg_one_zpow]
      · simp [ho.neg_one_zpow]
  · obtain ⟨A, c, hc, hc1, hA⟩ := exists_smul_eq_mul_of_four_lt hh
    have hpow : ∀ (k : ℕ) (z : UpperHalfPlane),
        ((((A⁻¹ * f * A) ^ k) • z : UpperHalfPlane) : ℂ) = (c ^ k : ℝ) * z := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        intro z
        rw [pow_succ, mul_smul, ih, hA, pow_succ, Complex.ofReal_mul, mul_assoc]
    suffices key : ∀ k : ℕ, k ≠ 0 → 4 < ((f ^ k) 0 0 + (f ^ k) 1 1) ^ 2 by
      obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
      · rw [zpow_natCast]
        exact key k (by simpa using hn)
      · rw [zpow_neg, zpow_natCast, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        simpa [add_comm] using key k (by simpa using hn)
    intro k hk
    have hck : c ^ k ≠ 1 := fun e => hc1 ((pow_eq_one_iff_of_nonneg hc.le hk).1 e)
    obtain ⟨h01, -, hne⟩ := diagonal_of_smul_eq_mul (pow_pos hc k) hck (hpow k)
    have hM : (A⁻¹ * f * A) ^ k = A⁻¹ * f ^ k * A := by
      rw [← MulAut.conj_symm_apply, ← map_pow]; rfl
    rw [hM] at h01 hne
    rw [← trace_conj_real A (f ^ k)]
    set N := A⁻¹ * f ^ k * A
    have hdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact N.2
    rw [h01, zero_mul, sub_zero] at hdet
    nlinarith [mul_self_pos.2 (sub_ne_zero.2 hne)]

/-- An element of which a nonzero power is conjugate to a power of one that is not hyperbolic is
not hyperbolic. -/
theorem sq_trace_le_four_of_conj_zpow {c f r : SL(2, ℝ)} {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : c * f ^ a * c⁻¹ = r ^ b) (hr : (r 0 0 + r 1 1) ^ 2 ≤ 4) :
    (f 0 0 + f 1 1) ^ 2 ≤ 4 := by
  by_contra hf
  refine hr.not_gt ((four_lt_sq_trace_zpow_iff r hb).1 ?_)
  have h' : c⁻¹ * r ^ b * c = f ^ a := by rw [← h]; group
  rw [← trace_conj_real c (r ^ b), h']
  exact (four_lt_sq_trace_zpow_iff f ha).2 (not_le.1 hf)

/-- **No accidental parabolic at a cap.**  Let a map `Φ` of the half-plane, univalent in some
coordinates, carry `r` to a matrix `B` of trace `±2`, and let its image contain a cap whose circle
passes through a fixed point of `B`.  Then no element of which a nonzero power is conjugate to a
power of `r` is hyperbolic. -/
theorem sq_trace_le_four_of_peripheral {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h {z | 0 < z.im})
    (hi : InjOn h {z | 0 < z.im}) {Φ : ℂ → OnePoint ℂ} {C : SL(2, ℂ)}
    (hΦ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity C (Φ z) = h z) {r : SL(2, ℝ)} {B : SL(2, ℂ)}
    (hrB : ∀ z : UpperHalfPlane,
      Φ ((r • z : UpperHalfPlane) : ℂ) = moebiusAtInfinity B (Φ z))
    (hB : B.val.trace ^ 2 = 4) {x : OnePoint ℂ} (hx : moebiusAtInfinity B x = x) {u : Wall}
    (hux : u.idealValue x = 0) (hcap : u.cap ⊆ Φ '' {z | 0 < z.im})
    {c f : SL(2, ℝ)} {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hcf : c * f ^ a * c⁻¹ = r ^ b) :
    (f 0 0 + f 1 1) ^ 2 ≤ 4 :=
  sq_trace_le_four_of_conj_zpow ha hb hcf (sq_trace_le_four_of_cap hd hi hΦ hrB hB hx hux hcap)

end Kleinian.Tile
