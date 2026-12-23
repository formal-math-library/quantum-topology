/-
Linear forms on the threefold tensor power and the two ways of applying a comultiplication.
-/
import Canon.Lemmas.Hopf.TensorLegs
import Mathlib.Tactic.LinearCombination

/-!
# Linear forms on the threefold tensor power of an algebra

For linear forms `φ₁`, `φ₂`, `φ₃` on a `k`-algebra `H`, `Hopf.formThree φ₁ φ₂ φ₃` is the linear
form `φ₁ ⊗ φ₂ ⊗ φ₃` on `(H ⊗ H) ⊗ H`. It is used to tell elements of the threefold tensor power
apart.

Let `Δ : H → H ⊗ H` be an algebra map and let `g`, `g'` be elements with `Δ g = g ⊗ g` and
`Δ g' = g' ⊗ g'`. For `J = 1 + (g' - 1) ⊗ (g - 1)` the value of `φ₁ ⊗ φ₂ ⊗ φ₃` shows when
`(id ⊗ Δ)(J) (1 ⊗ J) = (Δ ⊗ id)(J) (J ⊗ 1)` (`Hopf.formThree_eq_of_comulLast_mul_eq_map_comul_mul`).
-/

namespace Hopf

open scoped TensorProduct

variable {k : Type*} [CommRing k] {H : Type*} [Ring H] [Algebra k H]

/-- The linear form `φ₁ ⊗ φ₂ ⊗ φ₃` on the threefold tensor power `(H ⊗ H) ⊗ H`. -/
noncomputable def formThree (φ₁ φ₂ φ₃ : H →ₗ[k] k) : (H ⊗[k] H) ⊗[k] H →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map
    ((TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map φ₁ φ₂) φ₃

/-- The value of `φ₁ ⊗ φ₂ ⊗ φ₃` on a pure tensor. -/
theorem formThree_tmul (φ₁ φ₂ φ₃ : H →ₗ[k] k) (a b c : H) :
    formThree φ₁ φ₂ φ₃ ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = φ₁ a * φ₂ b * φ₃ c := by
  simp [formThree]

variable (Δ : H →ₐ[k] H ⊗[k] H)

/-- `(id ⊗ Δ)(x ⊗ (g - 1)) = x ⊗ g ⊗ g - x ⊗ 1 ⊗ 1` when `Δ g = g ⊗ g`. -/
theorem comulLast_tmul_sub_one (x : H) {g : H} (hg : Δ g = g ⊗ₜ[k] g) :
    comulLast H Δ (x ⊗ₜ[k] (g - 1)) =
      (x ⊗ₜ[k] g) ⊗ₜ[k] g - (x ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H) := by
  rw [comulLast_tmul, map_sub, hg, map_one, TensorProduct.tmul_sub, map_sub,
    Algebra.TensorProduct.one_def]
  rfl

/-- `(Δ ⊗ id)((g - 1) ⊗ y) = g ⊗ g ⊗ y - 1 ⊗ 1 ⊗ y` when `Δ g = g ⊗ g`. -/
theorem map_comul_sub_one_tmul {g : H} (hg : Δ g = g ⊗ₜ[k] g) (y : H) :
    Algebra.TensorProduct.map Δ (AlgHom.id k H) ((g - 1) ⊗ₜ[k] y) =
      (g ⊗ₜ[k] g) ⊗ₜ[k] y - ((1 : H) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] y := by
  rw [Algebra.TensorProduct.map_tmul, map_sub, hg, map_one, TensorProduct.sub_tmul,
    Algebra.TensorProduct.one_def]
  rfl

/-- `(1 + a) (1 + b) = 1 + (a + b + a b)` in a ring. -/
theorem one_add_mul_one_add {R : Type*} [Ring R] (a b : R) :
    (1 + a) * (1 + b) = 1 + (a + b + a * b) := by
  rw [add_mul, one_mul, mul_add, mul_one]
  abel

/-- If `(id ⊗ Δ)(J) (1 ⊗ J) = (Δ ⊗ id)(J) (J ⊗ 1)` for `J = 1 + (g' - 1) ⊗ (g - 1)` with
`Δ g = g ⊗ g` and `Δ g' = g' ⊗ g'`, the linear forms on `H` satisfy the identity obtained by
applying `φ₁ ⊗ φ₂ ⊗ φ₃` to both sides. -/
theorem formThree_eq_of_comulLast_mul_eq_map_comul_mul {g g' : H} (hg : Δ g = g ⊗ₜ[k] g)
    (hg' : Δ g' = g' ⊗ₜ[k] g')
    (h : comulLast H Δ (1 + (g' - 1) ⊗ₜ[k] (g - 1)) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) (1 + (g' - 1) ⊗ₜ[k] (g - 1)) =
      Algebra.TensorProduct.map Δ (AlgHom.id k H) (1 + (g' - 1) ⊗ₜ[k] (g - 1)) *
        (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H)
          (1 + (g' - 1) ⊗ₜ[k] (g - 1)))
    (φ₁ φ₂ φ₃ : H →ₗ[k] k) :
    φ₁ (g' - 1) * φ₂ g * φ₃ g - φ₁ (g' - 1) * φ₂ 1 * φ₃ 1 + φ₁ 1 * φ₂ (g' - 1) * φ₃ (g - 1) +
        (φ₁ (g' - 1) * φ₂ (g * (g' - 1)) * φ₃ (g * (g - 1)) -
          φ₁ (g' - 1) * φ₂ (g' - 1) * φ₃ (g - 1)) =
      φ₁ g' * φ₂ g' * φ₃ (g - 1) - φ₁ 1 * φ₂ 1 * φ₃ (g - 1) + φ₁ (g' - 1) * φ₂ (g - 1) * φ₃ 1 +
        (φ₁ (g' * (g' - 1)) * φ₂ (g' * (g - 1)) * φ₃ (g - 1) -
          φ₁ (g' - 1) * φ₂ (g - 1) * φ₃ (g - 1)) := by
  rw [map_add, map_add, map_add, map_add, map_one, map_one, map_one, map_one,
    one_add_mul_one_add, one_add_mul_one_add, add_right_inj,
    comulLast_tmul_sub_one Δ (g' - 1) hg, map_comul_sub_one_tmul Δ hg' (g - 1),
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply,
    Algebra.TensorProduct.includeLeft_apply] at h
  have h' := congrArg (formThree φ₁ φ₂ φ₃) h
  simp only [sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, map_add, map_sub,
    formThree_tmul, one_mul, mul_one] at h' ⊢
  linear_combination h'

end Hopf
