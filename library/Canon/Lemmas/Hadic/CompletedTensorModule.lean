/-
The completed tensor product of algebras is the adic completion of the tensor product.
-/
import Canon.Lemmas.Hadic.ModuleCompletion

/-!
# The completed tensor product as an adic completion

The module of the completed tensor product `A ⊗̂ B` of two `k⟦X⟧`-algebras is Mathlib's adic
completion of the module `A ⊗ B` at the ideal `(X)`, in exactly one way.

* `Hadic.existsUnique_completedTensor_linearEquiv`: the identification.
-/

open PowerSeries TensorProduct

namespace Hadic

variable (k : Type*) [CommRing k] (A B : Type*) [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]

/-- **The completed tensor product is `lim (A ⊗ B) / hⁿ (A ⊗ B)`**: there is exactly one linear
isomorphism from `A ⊗̂ B` onto the adic completion of `A ⊗ B` at `(X)` that sends `a ⊗̂ b` to the
image of `a ⊗ b`. -/
theorem existsUnique_completedTensor_linearEquiv :
    ∃! e : completedTensor k A B ≃ₗ[k⟦X⟧]
        AdicCompletion (Ideal.span {(X : k⟦X⟧)}) (A ⊗[k⟦X⟧] B),
      ∀ (a : A) (b : B), e (tmul k a b) =
        AdicCompletion.of (Ideal.span {(X : k⟦X⟧)}) (A ⊗[k⟦X⟧] B) (a ⊗ₜ[k⟦X⟧] b) := by
  refine ⟨completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B),
    fun a b => completionEquivAdicCompletion_tmul k a b, fun e he => ?_⟩
  have h : (e : completedTensor k A B →ₗ[k⟦X⟧] _) ∘ₗ
      ((completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B)).symm : moduleCompletedTensor k A B →ₗ[k⟦X⟧]
        completedTensor k A B) = LinearMap.id := by
    refine moduleCompletedTensor_linearMap_ext k fun a b => ?_
    rw [← completionEquivAdicCompletion_tmul]
    simpa using (he a b).trans (completionEquivAdicCompletion_tmul k a b).symm
  refine LinearEquiv.ext fun x => ?_
  simpa using LinearMap.congr_fun h (completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B) x)

end Hadic
