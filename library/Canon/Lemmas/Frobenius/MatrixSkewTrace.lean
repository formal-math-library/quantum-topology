import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A perfect pairing on integer matrices that is not symmetric

On the ring of `2 × 2` integer matrices the sum of the two off-diagonal entries is an additive
map `θ` whose pairing `(a, b) ↦ θ (a * b)` is perfect but not symmetric.

* `Matrix.offDiagAddHom`: the sum of the off-diagonal entries, as an additive map to `ℤ`.
* `Matrix.bijective_compHom_offDiagAddHom_mul`: the map `a ↦ (b ↦ θ (a * b))` from the matrices
  to their additive maps to `ℤ` is bijective.
* `Matrix.offDiagAddHom_mul_ne`: `θ (a * b) ≠ θ (b * a)` for two matrix units `a`, `b`.
-/

namespace Matrix

/-- The sum of the two off-diagonal entries of a `2 × 2` integer matrix, as an additive map. -/
def offDiagAddHom : Matrix (Fin 2) (Fin 2) ℤ →+ ℤ where
  toFun m := m 0 1 + m 1 0
  map_zero' := rfl
  map_add' a b := by
    simp only [add_apply]
    ring

/-- The additive map `offDiagAddHom` sends a matrix `m` to `m 0 1 + m 1 0`. -/
@[simp]
theorem offDiagAddHom_apply (m : Matrix (Fin 2) (Fin 2) ℤ) : offDiagAddHom m = m 0 1 + m 1 0 :=
  rfl

/-- An additive map on the `2 × 2` integer matrices is determined by its values on the four
matrix units. -/
theorem addMonoidHom_apply_eq (φ : Matrix (Fin 2) (Fin 2) ℤ →+ ℤ)
    (m : Matrix (Fin 2) (Fin 2) ℤ) :
    φ m = m 0 0 * φ (single 0 0 1) + m 0 1 * φ (single 0 1 1) + m 1 0 * φ (single 1 0 1) +
      m 1 1 * φ (single 1 1 1) := by
  have hm : m = m 0 0 • single 0 0 (1 : ℤ) + m 0 1 • single 0 1 (1 : ℤ) +
      m 1 0 • single 1 0 (1 : ℤ) + m 1 1 • single 1 1 (1 : ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  conv_lhs => rw [hm]
  simp only [map_add, map_zsmul, smul_eq_mul]

/-- The pairing `(a, b) ↦ offDiagAddHom (a * b)` on the `2 × 2` integer matrices is perfect: the
map sending `a` to `b ↦ offDiagAddHom (a * b)` is a bijection onto the additive maps from the
matrices to `ℤ`. -/
theorem bijective_compHom_offDiagAddHom_mul :
    Function.Bijective ((AddMonoidHom.compHom offDiagAddHom).comp
      (AddMonoidHom.mul (R := Matrix (Fin 2) (Fin 2) ℤ))) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    have h : ∀ b : Matrix (Fin 2) (Fin 2) ℤ, (a * b) 0 1 + (a * b) 1 0 = 0 :=
      fun b => DFunLike.congr_fun ha b
    have h1 := h (single 0 0 1)
    have h2 := h (single 0 1 1)
    have h3 := h (single 1 0 1)
    have h4 := h (single 1 1 1)
    simp [mul_apply, single_apply] at h1 h2 h3 h4
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]
  · intro φ
    refine ⟨!![φ (single 0 1 1), φ (single 1 1 1); φ (single 0 0 1), φ (single 1 0 1)], ?_⟩
    ext b
    rw [addMonoidHom_apply_eq φ b]
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom_apply_apply, AddMonoidHom.mul_apply,
      offDiagAddHom_apply, mul_apply, Fin.sum_univ_two]
    simp
    ring

/-- The sum of the off-diagonal entries is not symmetric on products: it is `1` on
`e₀₀ * e₀₁ = e₀₁` and `0` on `e₀₁ * e₀₀ = 0`. -/
theorem offDiagAddHom_mul_ne :
    offDiagAddHom (single 0 0 (1 : ℤ) * single 0 1 1) ≠
      offDiagAddHom (single 0 1 (1 : ℤ) * single 0 0 1) := by
  simp

end Matrix
