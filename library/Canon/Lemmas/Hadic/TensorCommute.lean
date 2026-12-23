/-
Commutation of the two factors of a completed tensor product.
-/
import Canon.Hadic.Completion
import Canon.Lemmas.Hadic.Completion

/-!
# The two factors of a completed tensor product commute

In a completed tensor product `A ⊗̂ B` of algebras over `k⟦X⟧` the elements `a ⊗̂ 1` commute with
the elements `1 ⊗̂ b`.  This file records that, the consequence for the algebra map
`Hadic.completedTensorLift k f g` out of `A ⊗̂ B`, and the value of an iterated lift on
`(a ⊗̂ b) ⊗̂ c`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A B A₃ : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B] [Ring A₃] [Algebra k⟦X⟧ A₃]

/-- The two inclusions into a completed tensor product commute. -/
theorem commute_inl_inr (a : A) (b : B) : Commute (inl k A B a) (inr k A B b) := by
  rw [commute_iff_eq, inl_mul_inr, inr_mul_inl]

theorem inl_mul_inr_mul_inr (a : A) (x y : B) :
    inl k A B a * inr k A B x * inr k A B y = tmul k a (x * y) := by
  rw [mul_assoc, ← map_mul, inl_mul_inr]

variable {D : Type*} [Ring D] [Algebra k⟦X⟧ D] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) D]

/-- An element that commutes with the images of `f` and `g` commutes with the image of
`completedTensorLift k f g`. -/
theorem commute_completedTensorLift (f : A →ₐ[k⟦X⟧] D) (g : B →ₐ[k⟦X⟧] D)
    (hfg : ∀ a b, Commute (f a) (g b)) (d : D) (hf : ∀ a, Commute (f a) d)
    (hg : ∀ b, Commute (g b) d) (x : completedTensor k A B) :
    Commute (completedTensorLift k f g hfg x) d := by
  have h : LinearMap.mulRight k⟦X⟧ d ∘ₗ (completedTensorLift k f g hfg).toLinearMap =
      LinearMap.mulLeft k⟦X⟧ d ∘ₗ (completedTensorLift k f g hfg).toLinearMap :=
    completedTensor_linearMap_ext k fun a b => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, completedTensorLift_tmul]
      exact ((hf a).mul_left (hg b)).eq
  exact LinearMap.congr_fun h x

/-- The value of an iterated `completedTensorLift` on `(a ⊗̂ b) ⊗̂ c`. -/
theorem completedTensorLift_completedTensorLift_tmul (f₁ : A →ₐ[k⟦X⟧] D) (f₂ : B →ₐ[k⟦X⟧] D)
    (f₃ : A₃ →ₐ[k⟦X⟧] D) (h₁₂ : ∀ a b, Commute (f₁ a) (f₂ b))
    (h : ∀ x c, Commute (completedTensorLift k f₁ f₂ h₁₂ x) (f₃ c)) (a : A) (b : B) (c : A₃) :
    completedTensorLift k (completedTensorLift k f₁ f₂ h₁₂) f₃ h (tmul k (tmul k a b) c) =
      f₁ a * f₂ b * f₃ c := by
  rw [completedTensorLift_tmul, completedTensorLift_tmul]

end Hadic
