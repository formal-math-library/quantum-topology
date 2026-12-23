import Canon.Lemmas.Subfactor.InnerProductBimodule
import Canon.Published2.BimoduleForm.Adjoint
import Canon.Published2.BimoduleForm.Frame
import Canon.Published2.PositiveDefiniteInvolution

/-!
# Bimodules with inner products: the notions of the proofs

The proofs on bimodules with inner products use a class of algebras with a definite involution, a
structure of finite frames and an adjoint of a map. Each is the notion of the library with that
name.

## Main results

* `isStarDefinite_iff`: the algebras with a definite involution.
* `frameEquiv`: the frames.
* `adjoint_eq`: the adjoints.
-/

open TensorProduct Subfactor

universe u

namespace Published2.Links.BimoduleForm

/-- The class of algebras whose involution is definite, of the proofs, is the property that the
involution is positive definite, for every star ring. -/
theorem isStarDefinite_iff (A : Type*) [NonUnitalSemiring A] [StarRing A] :
    IsStarDefinite A ↔ IsPositiveDefiniteInvolution A := by
  refine ⟨fun h n a ha => h.eq_zero_of_sum_star_mul_self a ha, fun h => ⟨fun {ι} _ a ha i => ?_⟩⟩
  have := h _ (fun j => a ((Fintype.equivFin ι).symm j))
    ((Equiv.sum_comp (Fintype.equivFin ι).symm fun i => star (a i) * a i).trans ha)
    (Fintype.equivFin ι i)
  simpa using this

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] {X Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}

/-- A frame of an inner product on a bimodule, as the structure of the proofs, is a number `n` with
a family of `n` elements that is a frame of the inner product. -/
def frameEquiv (φ : BimodPairing X) :
    φ.Frame ≃ Σ n : ℕ, {u : Fin n → X // BimoduleForm.IsFrame φ u} where
  toFun F := ⟨F.n, F.u, F.sum_eq⟩
  invFun F := ⟨F.1, F.2.1, F.2.2⟩

/-- The adjoint of a map of bimodules with inner products that the proofs use is the adjoint, for
every map and all inner products with finite frames. -/
theorem adjoint_eq (φ : BimodPairing X) (ψ : BimodPairing Y) (f : X ⟶ Y) :
    BimodPairing.adjoint φ ψ f = BimoduleForm.adjoint φ ψ f :=
  (BimodPairing.eq_adjoint (BimoduleForm.existsUnique_adjoint φ ψ f).choose_spec.1).symm

end Published2.Links.BimoduleForm
