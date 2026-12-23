/-
The Koszul formula in a frame of a Riemannian manifold and in an orthonormal frame.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Koszul formula in two frames

The Koszul formula gives the coefficients of the Levi-Civita connection in a frame `E` with the Gram
matrix `G` and the brackets `c`. In an orthonormal frame `T = R E` they are half sums of the
structure functions of the frame. Both are metric and have no torsion, so they agree.

## Main results

* `Supplements.sum_leviCivita_mul`: the comparison at one point.
-/

open Matrix

namespace Supplements

variable {n : Type*}

/-- A metric connection is determined by its torsion. -/
theorem eq_of_metric_of_torsion {S b : n → n → n → ℝ} (hS : ∀ i j m, S i j m = -S i m j)
    (hb : ∀ i j m, S i j m - S j i m = b i j m) (i j m : n) :
    (b i j m - b j m i + b m i j) / 2 = S i j m := by
  rw [← hb, ← hb, ← hb]
  linarith [hS i j m, hS j i m, hS m i j]

variable [Fintype n] [DecidableEq n]

/-- **The Koszul formula in two frames**, at one point of a manifold. The orthonormal frame is
`T i = ∑ μ, R i μ • E μ`; `dR μ` and `dG μ` are the derivatives of `R` and of the Gram matrix `G`
along `E μ`, and `c` and `b` are the structure functions of `E` and of `T`. -/
theorem sum_leviCivita_mul {R G : Matrix n n ℝ} (h : R * G * Rᵀ = 1) (hG : Gᵀ = G)
    (dR dG : n → Matrix n n ℝ) (hdG : ∀ μ, (dG μ)ᵀ = dG μ)
    (hd : ∀ μ, dR μ * G * Rᵀ + R * dG μ * Rᵀ + R * G * (dR μ)ᵀ = 0) (c b Γ : n → n → n → ℝ)
    (hc : ∀ μ ν ρ, c μ ν ρ = -c ν μ ρ)
    (hΓ : ∀ μ ν ρ, Γ μ ν ρ = 1 / 2 * ∑ σ, G⁻¹ ρ σ * (dG μ ν σ + dG ν μ σ - dG σ μ ν +
      ∑ τ, (c μ ν τ * G τ σ - c μ σ τ * G τ ν - c ν σ τ * G τ μ)))
    (hb : ∀ i j ν, ∑ m, b i j m * R m ν = ∑ μ, R i μ * dR μ j ν - ∑ μ, R j μ * dR μ i ν +
      ∑ μ, ∑ σ, R i μ * R j σ * c μ σ ν) (i j ν : n) :
    ∑ m, (b i j m - b j m i + b m i j) / 2 * R m ν =
      ∑ μ, R i μ * (dR μ j ν + ∑ σ, R j σ * Γ μ σ ν) := by
  have hR : G * Rᵀ * R = 1 := mul_eq_one_comm.1 (by rwa [← mul_assoc])
  -- the connection with the last index lowered
  let L : n → Matrix n n ℝ := fun μ => Matrix.of (Γ μ) * G
  have hL : ∀ μ σ κ, L μ σ κ = 1 / 2 * (dG μ σ κ + dG σ μ κ - dG κ μ σ +
      ∑ τ, (c μ σ τ * G τ κ - c μ κ τ * G τ σ - c σ κ τ * G τ μ)) := fun μ σ κ => by
    set K : n → ℝ := fun κ => dG μ σ κ + dG σ μ κ - dG κ μ σ +
      ∑ τ, (c μ σ τ * G τ κ - c μ κ τ * G τ σ - c σ κ τ * G τ μ)
    have h1 : Γ μ σ = (1 / 2 : ℝ) • G⁻¹ *ᵥ K := funext fun ρ => hΓ μ σ ρ
    have h2 : Γ μ σ ᵥ* G = (1 / 2 : ℝ) • K := by
      rw [← hG, vecMul_transpose, h1, mulVec_smul, mulVec_mulVec,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (.of_mul_eq_one _ (by rwa [← mul_assoc]))),
        one_mulVec]
    exact congrFun h2 κ
  have hs : ∀ μ σ κ, dG μ σ κ = dG μ κ σ := fun μ σ κ => congrFun (congrFun (hdG μ) κ) σ
  let S : n → n → n → ℝ := fun i j m => ∑ μ, R i μ * ((dR μ + R * Matrix.of (Γ μ)) * (G * Rᵀ)) j m
  have hS : ∀ i j m, S i j m = -S i m j := fun i j m => by
    have h1 : ∀ μ, (dR μ + R * Matrix.of (Γ μ)) * (G * Rᵀ) +
        ((dR μ + R * Matrix.of (Γ μ)) * (G * Rᵀ))ᵀ = 0 := fun μ => by
      have h2 : L μ + (L μ)ᵀ = dG μ := by
        ext σ κ
        rw [Matrix.add_apply, transpose_apply, hL, hL, hs μ κ σ]
        simp only [hc κ σ, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
        ring
      rw [← hd μ, ← h2]
      simp only [L, transpose_add, transpose_mul, transpose_transpose, hG, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_assoc]
      abel
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [← mul_add]
    exact (congrArg (R i μ * ·) (congrFun (congrFun (h1 μ) j) m)).trans (mul_zero _)
  have hT : ∀ i j m, S i j m - S j i m = b i j m := fun i j m => by
    have h1 : ∀ μ σ, Γ μ σ - Γ σ μ = c μ σ := fun μ σ => by
      have h2 : (Γ μ σ - Γ σ μ) ᵥ* G = c μ σ ᵥ* G := by
        rw [sub_vecMul]
        funext κ
        have h3 : L μ σ κ - L σ μ κ = ∑ τ, c μ σ τ * G τ κ := by
          rw [hL, hL, hs κ σ μ]
          simp only [hc σ μ, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
          ring
        exact h3
      have h4 := congrArg (· ᵥ* (Rᵀ * R)) h2
      simpa only [vecMul_vecMul, ← Matrix.mul_assoc, hR, vecMul_one] using h4
    let X : n → n → n → ℝ := fun i j => R i ᵥ* Matrix.of fun μ => (dR μ + R * Matrix.of (Γ μ)) j
    have h5 : ∀ i j m, S i j m = (X i j ᵥ* (G * Rᵀ)) m := fun i j m => by
      rw [vecMul_vecMul]
      rfl
    have h6 : X i j - X j i = b i j ᵥ* R := funext fun ν => by
      have h7 : ∀ i j, X i j ν =
          ∑ μ, R i μ * dR μ j ν + ∑ μ, ∑ σ, R i μ * R j σ * Γ μ σ ν := fun i j => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        simp only [mul_assoc, ← Finset.mul_sum, ← mul_add]
        rfl
      have h8 : ∑ μ, ∑ σ, R j μ * R i σ * Γ μ σ ν = ∑ μ, ∑ σ, R i μ * R j σ * Γ σ μ ν := by
        rw [Finset.sum_comm]
        simp only [mul_comm (R j _)]
      refine Eq.trans ?_ (hb i j ν).symm
      simp only [Pi.sub_apply, h7, h8, ← h1, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [h5, h5, ← Pi.sub_apply, ← sub_vecMul, h6, vecMul_vecMul, ← Matrix.mul_assoc, h, vecMul_one]
  simp only [eq_of_metric_of_torsion hS hT, S, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  refine congrArg (R i μ * ·) ?_
  have h1 : (dR μ + R * Matrix.of (Γ μ)) * (G * Rᵀ) * R = dR μ + R * Matrix.of (Γ μ) := by
    rw [Matrix.mul_assoc, hR, Matrix.mul_one]
  exact congrFun (congrFun h1 j) ν

end Supplements
