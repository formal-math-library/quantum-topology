import Canon.Lemmas.FurtherProofs.BundleQuotient.Setting
import Canon.RingTheory.HopfAlgebra.PointDerivation

/-!
# Irreducible blocks

## Main definition

* `BundleQuotient.BlockRepresentation.IsIrreducible`: the blocks are irreducible under the Lie
  algebra and have determinant one.
-/

noncomputable section

universe u

open HopfAlgebra (PointDerivation)

namespace BundleQuotient.BlockRepresentation

/-- The blocks are irreducible under the Lie algebra and have determinant one. -/
structure IsIrreducible {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (V : BlockRepresentation k H) : Prop where
  eq_bot_or_forall_mem : ∀ (b : ℕ) (U : Submodule k (Fin V.n → k)),
    (∀ u ∈ U, ∀ i, V.block i ≠ b → u i = 0) →
      (∀ ξ, ∀ u ∈ U, (fun j ↦ ∑ i, u i * PointDerivation.toForm k H ξ (V.c i j)) ∈ U) →
        U = ⊥ ∨ ∀ u : Fin V.n → k, (∀ i, V.block i ≠ b → u i = 0) → u ∈ U
  det_eq_one : ∀ b, (Matrix.of fun i j : {i // V.block i = b} ↦ V.c i j).det = 1

end BundleQuotient.BlockRepresentation
