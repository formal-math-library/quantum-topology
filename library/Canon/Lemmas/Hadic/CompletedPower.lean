/-
Completed tensor powers formed in one step are completed tensor products formed one factor at a
time.
-/
import Canon.Hadic.Core
import Canon.Lemmas.Hadic.TensorPower
import Canon.Lemmas.Hadic.TensorPowerSucc

/-!
# Completed tensor powers as iterated completed tensor products

The completed tensor power `Hadic.completedPower k A n` of an algebra `A` over the power series
ring `k⟦X⟧` is the completion of the tensor power of `A` of order `n`.  For an algebra that is
separated and complete, it is the power formed by iterating the completed tensor product of two
factors: the power of order `1` is `A`, and the power of order `n + 1` is the completed tensor
product of the power of order `n` with `A` (`Hadic.exists_iterated_completedPower`).
-/

open PowerSeries TensorProduct

namespace Hadic

/-- For an algebra `A` that is separated and complete, the completed tensor power of order `1` is
`A`, and the completed tensor power of order `n + 1` is the completed tensor product of the
completed tensor power of order `n` with `A`: there are isomorphisms of algebras that send the
pure tensor `x` to `x`, and `(x₁ ⊗ ⋯ ⊗ xₙ) ⊗̂ a` to `x₁ ⊗ ⋯ ⊗ xₙ ⊗ a`.  So the powers formed in
one step are those formed by iterating the completed tensor product of two factors. -/
theorem exists_iterated_completedPower (k : Type*) [CommRing k] (A : Type*) [Ring A]
    [Algebra k⟦X⟧ A] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] :
    (∃ e : completedPower k A 1 ≃ₐ[k⟦X⟧] A, ∀ x : Fin 1 → A,
      e (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) = x 0) ∧
    ∀ n : ℕ, ∃ e : completedTensor k (completedPower k A n) A ≃ₐ[k⟦X⟧] completedPower k A (n + 1),
      ∀ (x : Fin n → A) (a : A),
        e (tmul k (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) a) =
          toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ (Fin.snoc x a : Fin (n + 1) → A)) :=
  ⟨⟨(completionPiTensorOneEquiv k A).trans (toCompletionEquiv k A).symm, fun x => by
      rw [AlgEquiv.trans_apply, completionPiTensorOneEquiv_tprod]
      exact (toCompletionEquiv k A).symm_apply_apply (x 0)⟩,
    fun n => ⟨completionPiTensorSuccEquiv k A n, completionPiTensorSuccEquiv_tmul k A n⟩⟩

end Hadic
