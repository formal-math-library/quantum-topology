import Canon.Lemmas.Links2.Proofs.Subfactor.Realisation
import Canon.Subfactor.IsSubfactor

/-!
# The trivial subfactor

A II₁ factor `M` of the proofs is a subfactor of itself, `Canon.Subfactor.self M`.  The left
multiplications by the elements of `M` are a factor `P` on the Hilbert space `L²(M)`, and the
subfactors of `M` are official subfactors of `P`.  The subfactor `self M` is the official subfactor
`P ⊆ P`.

## Main result

* `Published2.Links.Subfactor.isSubfactor_and_eq_self_iff`
-/

open Canon.FiniteVonNeumannAlgebra Canon.Subfactor

universe u

namespace Published2.Links.Subfactor

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]

/-- **The trivial subfactor.**  Let `P` be the von Neumann algebra of the left multiplications by
all elements of `M`.  A subfactor `N` of `M` is officially the subfactor `onL2 N ⊆ P`, and it is the
subfactor `self M` exactly when this is the subfactor `P ⊆ P`. -/
theorem isSubfactor_and_eq_self_iff {P : VonNeumannAlgebra (L2 M)}
    (hP : ∀ T, T ∈ P ↔ ∃ x : M, leftMul x = T) (N : Canon.Subfactor M) :
    Subfactor.IsSubfactor (onL2 N) P ∧ (N = self M ↔ onL2 N = P) := by
  obtain rfl : P = onL2 (self M) := SetLike.ext fun T => (hP T).trans
    ⟨fun ⟨x, h⟩ => ⟨x, mem_self x, h⟩, fun ⟨x, _, h⟩ => ⟨x, h⟩⟩
  refine ⟨⟨onL2_le_self, (isIIOneFactor_onL2 N).1, (isIIOneFactor_onL2 _).1⟩, fun h => h ▸ rfl,
    fun h => SetLike.ext fun x => ?_⟩
  rw [← leftMul_mem_onL2_iff, h, leftMul_mem_onL2_iff]

end Published2.Links.Subfactor
