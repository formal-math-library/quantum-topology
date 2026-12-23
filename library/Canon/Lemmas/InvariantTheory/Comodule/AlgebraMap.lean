/-
Comodule algebras as algebras with an algebra map to the tensor product, and as algebras in the
category of comodules.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Algebra

/-!
# Comodule algebras

An algebra with a coaction is a comodule algebra exactly when the coaction is an algebra map, and
exactly when its unit and its multiplication are maps of comodules, for the diagonal coaction
`a ⊗ b ↦ a₀ ⊗ b₀ ⊗ a₁ b₁` on `A ⊗ A`.

## Main results

* `RightComodule.isAlgebraCoaction_iff_exists_algHom`
* `RightComodule.isAlgebraCoaction_iff_mul_comp`
-/

open Coalgebra TensorProduct

namespace RightComodule

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [Semiring A] [Algebra k A]

/-- An algebra with a coaction is a **comodule algebra** exactly when the coaction is an algebra
map. -/
theorem isAlgebraCoaction_iff_exists_algHom (P : RightComodule k H A) :
    P.IsAlgebraCoaction ↔ ∃ ρ : A →ₐ[k] A ⊗[k] H, ρ.toLinearMap = P.coact := by
  refine ⟨fun h => ⟨AlgHom.ofLinearMap P.coact h.coact_one h.coact_mul, rfl⟩, ?_⟩
  rintro ⟨ρ, h⟩
  exact ⟨by rw [← h]; exact map_one ρ, fun a b => by rw [← h]; exact map_mul ρ a b⟩

/-- An algebra with a coaction is a **comodule algebra** exactly when its unit is invariant and
its multiplication is a map of comodules, for the diagonal coaction on `A ⊗ A`. -/
theorem isAlgebraCoaction_iff_mul_comp (P : RightComodule k H A) :
    P.IsAlgebraCoaction ↔ P.coact 1 = 1 ⊗ₜ 1 ∧
      P.coact ∘ₗ LinearMap.mul' k A =
        TensorProduct.map (LinearMap.mul' k A) (LinearMap.mul' k H) ∘ₗ
          TensorProduct.tensorTensorTensorComm k A H A H ∘ₗ
            TensorProduct.map P.coact P.coact := by
  have h : ∀ x y : A ⊗[k] H, x * y =
      TensorProduct.map (LinearMap.mul' k A) (LinearMap.mul' k H)
        (TensorProduct.tensorTensorTensorComm k A H A H (x ⊗ₜ y)) := by
    intro x y
    induction x with
    | zero => simp
    | add x x' h h' => rw [add_mul, h, h', TensorProduct.add_tmul, map_add, map_add]
    | tmul a c =>
      induction y with
      | zero => simp
      | add y y' h h' => rw [mul_add, h, h', TensorProduct.tmul_add, map_add, map_add]
      | tmul b d => simp
  refine ⟨fun hP => ⟨hP.coact_one, TensorProduct.ext' fun a b => ?_⟩,
    fun ⟨h₁, h₂⟩ => ⟨h₁, fun a b => ?_⟩⟩
  · simpa [h] using hP.coact_mul a b
  · simpa [h] using LinearMap.congr_fun h₂ (a ⊗ₜ b)

end RightComodule
