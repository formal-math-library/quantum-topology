/-
Lemmas only: the square of a modular matrix exchanges the labels with their duals.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The square of a modular matrix

Let an invertible matrix `S` and its inverse diagonalise the fusion matrices, and let `S` satisfy
the relation of the modular group with the diagonal matrix of the twists.  Then `S * S` has entries
only between a label and its dual.

`S * S` exchanges the characters of the fusion ring, so it is monomial, for a permutation `φ` of the
labels.  The entries of `S` at `φ` and at the duals are proportional, and the relation, summed over
the duals, makes the rows of `S` at a label and at the dual of its image under `φ` proportional.

## Main result

* `Matrix.mul_self_apply_eq_zero`
-/

namespace Matrix

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- Two columns of an invertible matrix are not proportional. -/
theorem eq_of_col_eq_mul {A B : Matrix Λ Λ ℂ} (h : B * A = 1) {x y : Λ} {k : ℂ}
    (hk : ∀ a, A a x = k * A a y) : x = y := by
  by_contra hne
  have h1 : (B * A) x x = k * (B * A) x y := by
    simp only [mul_apply, hk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h, one_apply_eq, one_apply_ne hne, mul_zero] at h1
  exact one_ne_zero h1

/-- **The square of the modular matrix** exchanges the labels with their duals. -/
theorem mul_self_apply_eq_zero {N : Λ → Matrix Λ Λ ℂ} {o : Λ} {star : Λ → Λ}
    (hinv : Function.Involutive star) (ho : ∀ a b, N a o b = if b = a then 1 else 0)
    (hstar : ∀ a b, N a b o = if b = star a then 1 else 0) {S : Matrix Λ Λ ℂ}
    (hdet : IsUnit S.det) {l l' : Λ → Λ → ℂ} (hS : ∀ a, N a * S = S * diagonal (l a))
    (hS' : ∀ a, N a * S⁻¹ = S⁻¹ * diagonal (l' a)) {θ : Λ → ℂ} (hθ : ∀ x, θ x ≠ 0)
    (hθs : ∀ x, θ (star x) = θ x) {c : ℂ}
    (hST : ∀ x y, θ x * (S * diagonal θ * S) x y * θ y = c * S x y) {x z : Λ} (h : z ≠ star x) :
    (S * S) z x = 0 := by
  have hS1 := mul_nonsing_inv S hdet
  have hS2 := nonsing_inv_mul S hdet
  have hcol {x y : Λ} {k : ℂ} (h : ∀ a, S a x = k * S a y) : x = y := eq_of_col_eq_mul hS2 h
  have hrow {x y : Λ} {k : ℂ} (h : ∀ a, S x a = k * S y a) : x = y :=
    eq_of_col_eq_mul (A := Sᵀ) (B := S⁻¹ᵀ) (by rw [← transpose_mul, hS1, transpose_one]) h
  -- the eigenvalues are quotients of entries
  have hl (a y) : S a y = S o y * l a y := by
    have h1 := congrFun₂ (hS a) o y
    rw [mul_diagonal] at h1
    rw [← h1]
    simp [mul_apply, ho]
  have hu (y) : S o y ≠ 0 := fun h0 => by
    have h1 := congrFun₂ hS2 y y
    rw [mul_apply, one_apply_eq, Finset.sum_eq_zero fun a _ => by rw [hl, h0, zero_mul, mul_zero]]
      at h1
    exact zero_ne_one h1
  -- the square is monomial
  set M := S⁻¹ * S⁻¹ with hM
  have hSM : S * S * M = 1 := by
    rw [hM, Matrix.mul_assoc, ← Matrix.mul_assoc S S⁻¹, hS1, Matrix.one_mul, hS1]
  have hN (a) : S⁻¹ * N a = diagonal (l a) * S⁻¹ := by
    have h1 := congrArg (S⁻¹ * · * S⁻¹) (hS a)
    simpa only [← Matrix.mul_assoc, hS2, Matrix.one_mul, Matrix.mul_assoc _ S S⁻¹, hS1,
      Matrix.mul_one] using h1
  have hlM (a x y) : l a x * M x y = M x y * l' a y := by
    have h1 : diagonal (l a) * M = M * diagonal (l' a) := by
      rw [hM, ← Matrix.mul_assoc, ← hN, Matrix.mul_assoc, hS', Matrix.mul_assoc]
    simpa only [diagonal_mul, mul_diagonal] using congrFun₂ h1 x y
  have hex (y) : ∃ x, (S * S) y x * M x y ≠ 0 := by
    have h1 := congrFun₂ hSM y y
    rw [mul_apply, one_apply_eq] at h1
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    exact ⟨x, hx⟩
  choose φ hφ using hex
  have hφM (y) : M (φ y) y ≠ 0 := right_ne_zero_of_mul (hφ y)
  have hMφ {x y} (hx : M x y ≠ 0) : x = φ y := by
    refine hcol (k := S o x / S o (φ y)) fun a => ?_
    have h1 : l a x = l a (φ y) := by
      rw [mul_right_cancel₀ hx ((hlM a x y).trans (mul_comm _ _)),
        mul_right_cancel₀ (hφM y) ((hlM a (φ y) y).trans (mul_comm _ _))]
    rw [hl a x, hl a (φ y), h1]
    field_simp [hu (φ y)]
  have hinj : Function.Injective φ := fun y y' hy => by
    refine eq_of_col_eq_mul hSM (k := M (φ y) y / M (φ y) y') fun a => ?_
    by_cases ha : a = φ y
    · rw [ha, div_mul_cancel₀ _ (hy ▸ hφM y')]
    · rw [not_not.1 fun h => ha (hMφ h), not_not.1 fun h => ha ((hMφ h).trans hy.symm), mul_zero]
  have hsurj : Function.Surjective φ := Finite.surjective_of_injective hinj
  have hSS {w x} (hx : (S * S) w x ≠ 0) : x = φ w := by
    obtain ⟨y, rfl⟩ := hsurj x
    by_contra hne
    have h1 := congrFun₂ hSM w y
    rw [mul_apply, one_apply_ne fun h => hne (congrArg φ h.symm), Finset.sum_eq_single (φ y)
      (fun a _ ha => by rw [not_not.1 fun h => ha (hMφ h), mul_zero]) (by simp)] at h1
    exact mul_ne_zero hx (hφM y) h1
  -- the entries at the duals
  have hE' (w a) : S w (star a) = l a (φ w) * S w o := by
    have h1 (b) : S⁻¹ (φ w) b = M (φ w) w * S w b := by
      have h2 : S⁻¹ = M * S := by rw [hM, Matrix.mul_assoc, hS2, Matrix.mul_one]
      rw [h2, mul_apply, Finset.sum_eq_single w
        (fun y _ hy => by rw [not_not.1 fun h => hy (hinj (hMφ h)).symm, zero_mul]) (by simp)]
    have h2 := congrFun₂ (hN a) (φ w) o
    rw [diagonal_mul, mul_apply] at h2
    simp only [hstar, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      h1] at h2
    exact mul_left_cancel₀ (hφM w) (h2.trans (mul_left_comm _ _ _))
  have hE (w a) : S w (star a) * S o (φ w) = S w o * S a (φ w) := by
    rw [hE', hl a]
    ring
  have hv (w) : S w o ≠ 0 := fun h0 => by
    have h1 := congrFun₂ hS1 w w
    rw [mul_apply, one_apply_eq, Finset.sum_eq_zero fun a _ => by
      rw [← hinv a, hE', h0, mul_zero, zero_mul]] at h1
    exact zero_ne_one h1
  -- the square commutes with the twists
  have hP : diagonal θ * (S * diagonal θ * S) * diagonal θ = c • S := by
    ext x y
    rw [mul_diagonal, diagonal_mul, smul_apply, smul_eq_mul, hST]
  have hc : c ≠ 0 := fun h0 => by
    have h1 : S * diagonal θ * S = 0 := by
      ext x y
      have h2 := hST x y
      rw [h0, zero_mul] at h2
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (hθ y))).resolve_left (hθ x)
    have h2 := congrArg (S⁻¹ * · * S⁻¹) h1
    simp only [← Matrix.mul_assoc, hS2, Matrix.one_mul, Matrix.mul_assoc _ S S⁻¹, hS1,
      Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at h2
    exact hθ o (by simpa using congrFun₂ h2 o o)
  have hcomm : diagonal θ * (S * S) = S * S * diagonal θ := by
    have h1 : diagonal θ * S * (c • S * S) = c • S * S * (diagonal θ * S) := by
      rw [← hP]
      simp only [Matrix.mul_assoc]
    rw [smul_mul, smul_mul, Matrix.mul_smul] at h1
    have h2 := congrArg (· * S⁻¹) (smul_right_injective _ hc h1)
    simpa only [Matrix.mul_assoc, hS1, Matrix.mul_one] using h2
  have hθφ (w) : θ (φ w) = θ w := by
    have h1 := congrFun₂ hcomm w (φ w)
    rw [diagonal_mul, mul_diagonal, mul_comm] at h1
    exact (mul_left_cancel₀ (left_ne_zero_of_mul (hφ w)) h1).symm
  -- the relation, summed over the duals
  have hsum (y w) : S o (φ y) * S w o * (S * diagonal θ * S) y (φ w) =
      S y o * S o (φ w) * (S * diagonal θ * S) w (φ y) := by
    simp only [mul_apply (M := S * diagonal θ), mul_diagonal, Finset.mul_sum]
    rw [← Equiv.sum_comp hinv.toPerm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 := hE y x
    have h2 := hE w (star x)
    rw [hinv] at h2
    simp only [Function.Involutive.coe_toPerm, hθs]
    linear_combination (S w o * θ x * S (star x) (φ w)) * h1 - S y o * S x (φ y) * θ x * h2
  have hstarφ (y) : y = star (φ y) := by
    refine hrow (k := S y o / S o (φ y)) fun z => ?_
    obtain ⟨w, rfl⟩ := hsurj z
    have h1 := hST y (φ w)
    have h2 := hST w (φ y)
    have h3 := hE w (star (φ y))
    rw [hθφ] at h1 h2
    rw [hinv] at h3
    rw [div_mul_eq_mul_div, eq_div_iff (hu _)]
    refine mul_left_cancel₀ (mul_ne_zero hc (hv w)) ?_
    linear_combination θ y * θ w * hsum y w - S o (φ y) * S w o * h1 + S y o * S o (φ w) * h2 +
      c * S y o * h3
  by_contra h0
  rw [hSS h0, ← hstarφ] at h
  exact h rfl

end Matrix
