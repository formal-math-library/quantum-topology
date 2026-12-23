/-
Generic elements of the Lie algebra of a semisimple group, without a torus.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.ExistsPinning
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.Reductive
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Regular.Generic

/-!
# Generic elements of a semisimple Lie algebra

A connected group with semisimple Lie algebra has a maximal torus with a root decomposition, so
outside the zeros of an invariant function the invariants determine an element up to conjugacy and
its centraliser is connected.

## Main results

* `FurtherTheory.exists_invariant_generic_of_isSemisimple`: the statement above.
-/

noncomputable section

open WithConv HopfAlgebra

universe u

namespace FurtherTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.HasTrivialRadical k (PointDerivation k H)]

variable (k H) in
/-- There is a nonzero invariant function `δ` on the Lie algebra of a connected semisimple group
such that each `x` with `δ x ≠ 0` is conjugate to every element with the same invariants, and a
function on the group killed by the derivations of the centraliser of `x` is constant along the
right translations by the points that fix `x`. -/
theorem exists_invariant_generic_of_isSemisimple :
    ∃ δ ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions, δ ≠ 0 ∧ ∀ x, δ x ≠ 0 →
      (∀ y, (∀ f ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions, f x = f y) →
        ∃ g, lieAdjointRepresentation k H g x = y) ∧
      ∀ f : H, (∀ ξ, ⁅ξ, x⁆ = 0 → invariantDerivation k H ξ f = 0) →
        ∀ g z, lieAdjointRepresentation k H z x = x → (g * z).ofConv f = g.ofConv f := by
  have hH : IsReductive k H := isReductive_of_isSemisimple
  obtain ⟨X, _, _, _, ⟨P⟩⟩ := hH.exists_pinning
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  exact exists_invariant_generic F

end FurtherTheory

end
