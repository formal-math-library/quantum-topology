import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Bases of direct sums over a given set of indices

## Main result

* `DFinsupp.exists_basis_of_card`
-/

open Module

/-- **A basis of a direct sum** indexed by a set over the summands whose fibres have as many
elements as the dimensions say, such that a vector has a zero component just when its coordinates
over this component vanish. -/
theorem DFinsupp.exists_basis_of_card {k Q ι : Type*} [Field k] {V : Q → Type*}
    [∀ q, AddCommGroup (V q)] [∀ q, Module k (V q)] [∀ q, Module.Finite k (V q)] [Finite ι]
    (p : ι → Q) (hp : ∀ q, Nat.card {i // p i = q} = finrank k (V q)) :
    ∃ b : Basis ι k (Π₀ q, V q), ∀ v q, v q = 0 ↔ ∀ i, p i = q → b.repr v i = 0 := by
  classical
  have e (q : Q) : Nonempty (Fin (finrank k (V q)) ≃ {i // p i = q}) :=
    ⟨(Finite.equivFinOfCardEq (hp q)).symm⟩
  let b (q : Q) : Basis {i // p i = q} k (V q) := (finBasis k (V q)).reindex (e q).some
  refine ⟨(DFinsupp.basis b).reindex (Equiv.sigmaFiberEquiv p), fun v q => ?_⟩
  rw [← (b q).repr.map_eq_zero_iff, Finsupp.ext_iff]
  constructor
  · rintro h i rfl
    exact h ⟨i, rfl⟩
  · rintro h ⟨i, rfl⟩
    exact h i rfl
