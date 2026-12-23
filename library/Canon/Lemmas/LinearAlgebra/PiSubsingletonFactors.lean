/-
Products of modules in which some factors are zero.
-/
import Mathlib.LinearAlgebra.Pi

/-!
# Products of modules with zero factors

A product of modules does not change, up to linear isomorphism, when factors with only one
element are left out: it is isomorphic to the product over the remaining indices, and to the
single factor that is left if there is only one.
-/

namespace LinearEquiv

variable {R : Type*} [Semiring R] {ι : Type*} {A : ι → Type*} [∀ i, AddCommMonoid (A i)]
  [∀ i, Module R (A i)]

/-- A product of modules whose factors outside the indices with the property `p` have only one
element is isomorphic to the product, over the indices with the property `p`, of modules
isomorphic to the factors. -/
theorem nonempty_pi_subtype_of_subsingleton (p : ι → Prop) {B : {i // p i} → Type*}
    [∀ i, AddCommMonoid (B i)] [∀ i, Module R (B i)]
    (h₁ : ∀ i : {i // p i}, Nonempty (A i.1 ≃ₗ[R] B i))
    (h₀ : ∀ i, ¬ p i → Subsingleton (A i)) :
    Nonempty ((∀ i, A i) ≃ₗ[R] ∀ i : {i // p i}, B i) := by
  classical
  let φ : ∀ i : {i // p i}, A i.1 ≃ₗ[R] B i := fun i => (h₁ i).some
  exact ⟨{ toFun := fun c i => φ i (c i.1)
           map_add' := fun c d => funext fun i => map_add (φ i) _ _
           map_smul' := fun r c => funext fun i => map_smul (φ i) _ _
           invFun := fun d i => if h : p i then (φ ⟨i, h⟩).symm (d ⟨i, h⟩) else 0
           left_inv := fun c => funext fun i => by
             by_cases h : p i
             · simp [h]
             · have := h₀ i h
               exact Subsingleton.elim _ _
           right_inv := fun d => funext fun i => by simp [i.2] }⟩

/-- A product of modules all of whose factors but one have only one element is isomorphic to
every module isomorphic to the remaining factor. -/
theorem nonempty_pi_of_subsingleton_of_ne (i₀ : ι) {B : Type*} [AddCommMonoid B] [Module R B]
    (h₁ : Nonempty (A i₀ ≃ₗ[R] B)) (h₀ : ∀ i, i ≠ i₀ → Subsingleton (A i)) :
    Nonempty ((∀ i, A i) ≃ₗ[R] B) := by
  classical
  obtain ⟨φ⟩ := h₁
  exact ⟨{ toFun := fun c => φ (c i₀)
           map_add' := fun c d => map_add φ _ _
           map_smul' := fun r c => map_smul φ _ _
           invFun := fun b i => if h : i = i₀ then h ▸ φ.symm b else 0
           left_inv := fun c => funext fun i => by
             by_cases h : i = i₀
             · subst h
               simp
             · have := h₀ i h
               exact Subsingleton.elim _ _
           right_inv := fun b => by simp }⟩

end LinearEquiv
