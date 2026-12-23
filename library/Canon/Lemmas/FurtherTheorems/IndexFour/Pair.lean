import Canon.Lemmas.FurtherTheorems.IndexFour.InvarianceDihedral
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# The two families of subfactors of index four with a free parameter

An automorphism `θ` of a factor `A` gives the subfactor `{a ⊕ θ a}` of the matrices `M₂(A)`, and two
involutions `σ`, `τ` give the subfactor `A ^ σ` of the crossed product `A ⋊ τ`. Both have index
four, and every subfactor with a principal graph of type `A` or `D` at this index is one of them.

## Main definitions

* `FurtherTheorems.IndexFour.IsCyclicPair`: the subfactor of an automorphism.
* `FurtherTheorems.IndexFour.IsDihedralPair`: the subfactor of two involutions.
-/

namespace FurtherTheorems.IndexFour

variable {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The algebra `M` is that of the `2 × 2` matrices over `A`, and `N` is `{a ⊕ θ a}` in it. -/
def IsCyclicPair (θ : A ≃⋆ₐ[ℂ] A) (N M : VonNeumannAlgebra H) : Prop :=
  ∃ Ψ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) A,
    ∀ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ N ↔ ∃ a, Ψ x = Matrix.diagonal ![a, θ a]

/-- The algebra `M` is the crossed product of `A` by the involution `τ`, implemented by the
self-adjoint unitary `s`, and `N` is the algebra of the fixed points of `σ` in `A`. -/
def IsDihedralPair (σ τ : A ≃⋆ₐ[ℂ] A) (N M : VonNeumannAlgebra H) : Prop :=
  ∃ (ι : A →⋆ₐ[ℂ] M.toStarSubalgebra) (s : M.toStarSubalgebra), IsInvolutionProduct ι τ s ∧
    star s = s ∧ ∀ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ N ↔ ∃ a, σ a = a ∧ ι a = x

end FurtherTheorems.IndexFour
