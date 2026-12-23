/-
A hyperbolic real matrix is a dilation in some frame.
-/
import Canon.Lemmas.Kleinian.Tile.ParabolicFibre
import Mathlib.Topology.Algebra.Order.Field

/-!
# Hyperbolic automorphisms of the half-plane

An accidental parabolic of a tile comes from a hyperbolic automorphism of the half-plane, and
such an automorphism is, after a change of frame, a dilation.

## Main results

* `Kleinian.Tile.exists_smul_eq_mul_of_four_lt`: the frame.
-/

open UpperHalfPlane
open scoped MatrixGroups

namespace Kleinian.Tile

/-- A real matrix whose trace exceeds two in absolute value acts, in some frame, as a
dilation. -/
theorem exists_smul_eq_mul_of_four_lt {f : SL(2, ℝ)} (hf : 4 < (f 0 0 + f 1 1) ^ 2) :
    ∃ (A : SL(2, ℝ)) (c : ℝ), 0 < c ∧ c ≠ 1 ∧
      ∀ z : ℍ, (((A⁻¹ * f * A) • z : ℍ) : ℂ) = c * z := by
  set t := f 0 0 + f 1 1
  set d := Real.sqrt (t ^ 2 - 4)
  have hd : 0 < d := Real.sqrt_pos.2 (by linarith)
  have hd2 : d ^ 2 = t ^ 2 - 4 := Real.sq_sqrt (by linarith)
  set l := (t + d) / 2
  set m := (t - d) / 2
  have hlm : l * m = 1 := by simp only [l, m]; linear_combination (-1 / 4 : ℝ) * hd2
  have hdet : f 0 0 * f 1 1 - f 0 1 * f 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact f.2
  obtain ⟨p, q, r, s, hps, h1, h2, h3, h4⟩ : ∃ p q r s : ℝ, p * s - q * r ≠ 0 ∧
      f 0 0 * p + f 0 1 * r = l * p ∧ f 1 0 * p + f 1 1 * r = l * r ∧
      f 0 0 * q + f 0 1 * s = m * q ∧ f 1 0 * q + f 1 1 * s = m * s := by
    by_cases hc : f 1 0 = 0
    · have hl : f 0 0 = l ∧ f 1 1 = m ∨ f 0 0 = m ∧ f 1 1 = l := by
        have hprod : (f 0 0 - l) * (f 0 0 - m) = 0 := by
          rw [hc] at hdet
          simp only [t, l, m] at hlm ⊢
          linear_combination hlm - hdet
        rcases mul_eq_zero.1 hprod with h | h
        · exact Or.inl ⟨by linarith, by simp only [l, m, t] at *; linarith⟩
        · exact Or.inr ⟨by linarith, by simp only [l, m, t] at *; linarith⟩
      have hne : l - m ≠ 0 := by simp only [l, m]; intro h; linarith
      rcases hl with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hne' : m - l ≠ 0 := fun h => hne (by linarith)
        refine ⟨1, f 0 1, 0, m - l, by simpa using hne', ?_, ?_, ?_, ?_⟩
        all_goals simp [hc, ha, hb]
        ring
      · refine ⟨f 0 1, 1, l - m, 0, by simpa using fun h => hne (by linarith), ?_, ?_, ?_, ?_⟩
        all_goals simp [hc, ha, hb]
        ring
    · refine ⟨l - f 1 1, m - f 1 1, f 1 0, f 1 0, ?_, ?_, by ring, ?_, by ring⟩
      · rw [show (l - f 1 1) * f 1 0 - (m - f 1 1) * f 1 0 = f 1 0 * d by
          simp only [l, m]; ring]
        exact mul_ne_zero hc hd.ne'
      all_goals simp only [l, m, t] at hd2 ⊢
      all_goals linear_combination (-1 / 4 : ℝ) * hd2 - hdet
  set δ := p * s - q * r
  obtain ⟨A, hAv⟩ : ∃ A : SL(2, ℝ),
      (A : Matrix (Fin 2) (Fin 2) ℝ) = !![p / δ, q; r / δ, s] := ⟨⟨_, by
    rw [Matrix.det_fin_two_of]; field_simp; simp only [δ]⟩, rfl⟩
  have hl0 : l ≠ 0 := left_ne_zero_of_mul_eq_one hlm
  have hm0 : m ≠ 0 := right_ne_zero_of_mul_eq_one hlm
  refine ⟨A, l / m, ?_, ?_, fun z => ?_⟩
  · rw [show m = l⁻¹ from eq_inv_of_mul_eq_one_right hlm, div_inv_eq_mul]
    exact mul_self_pos.2 hl0
  · rw [Ne, div_eq_one_iff_eq hm0]
    simp only [l, m]
    intro h
    linarith
  · obtain ⟨M, hMv⟩ : ∃ M : SL(2, ℝ), (M : Matrix (Fin 2) (Fin 2) ℝ) = !![l, 0; 0, m] :=
      ⟨⟨_, by rw [Matrix.det_fin_two_of]; linarith⟩, rfl⟩
    have hM : A⁻¹ * f * A = M := by
      have h : f * A = A * M := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.SpecialLinearGroup.coe_mul, hAv, hMv, Matrix.mul_apply,
            Fin.sum_univ_two] <;>
          first
            | linear_combination (1 / δ : ℝ) * h1
            | linear_combination (1 / δ : ℝ) * h2
            | linear_combination h3
            | linear_combination h4
      rw [mul_assoc, h, inv_mul_cancel_left]
    rw [hM, coe_specialLinearGroup_apply]
    simp [hMv]
    field_simp

end Kleinian.Tile
