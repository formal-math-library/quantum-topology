/-
Lemmas on the defining equations of the Grothendieck–Teichmüller Lie algebra.
-/
import Canon.Published.Associator.GrothendieckTeichmuller

/-!
# Lemmas on the defining equations of the Grothendieck–Teichmüller Lie algebra
-/

namespace Published.Associator

variable {R : Type*} [CommRing R]

/-- The Lie series with `ψ` as its only term, of degree `n`, satisfies the equations exactly when
`ψ` is homogeneous of degree `n` and satisfies them. -/
theorem single_mem_grtSolutions_iff {n : ℕ} {ψ : FreeLieAlgebra R (Fin 2)} :
    Pi.single n ψ ∈ grtSolutions R ↔ ψ ∈ grtPart R n := by
  refine ⟨fun h => by simpa using h n, fun h m => ?_⟩
  rcases eq_or_ne m n with rfl | hm
  · rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hm]
    exact zero_mem _

end Published.Associator
