/-
The cohomology with compact support of a space, on classes: cocycles and coboundaries on the
whole space, and the endomorphism induced by a homeomorphism.
-/
import Canon.Lemmas.Duality.CupPairing

/-!
# The cohomology with compact support, on classes

The cohomology with compact support `H_c^q(M; ℚ)` of a space `M` is taken as the subquotient of
the rational cocycles with compact support by the coboundaries of the cochains with compact
support.  This file identifies the cocycles and coboundaries on the whole space with the cocycles
and coboundaries, and defines the endomorphism of `H_c^q(M; ℚ)` induced by a homeomorphism of
`M`.  The cup pairing of an oriented manifold on classes, with `H^j(M; ℚ)` in the first variable
and `H_c^q(M; ℚ)` in the second, is `AlgebraicTopology.Oriented.cohomologyCupPairing`.

## Main statements

* `AlgebraicTopology.cocyclesOn_univ`, `AlgebraicTopology.coboundariesOn_univ`: on the whole
  space, the cocycles and coboundaries on a set are the cocycles and the coboundaries.
-/

open Set Submodule

universe u

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

section Univ

variable {M : Type u} [TopologicalSpace M]

/-- The cocycles on the whole space are the cocycles. -/
theorem cocyclesOn_univ (j : ℕ) : cocyclesOn (univ : Set M) j = singularCocyclesB ℚ M ℚ j := by
  ext ψ
  rw [mem_cocyclesOn, isVanishingOn_univ_iff, singularCocyclesB, LinearMap.mem_ker]

/-- The coboundaries on the whole space are the coboundaries. -/
theorem coboundariesOn_univ (j : ℕ) :
    coboundariesOn (univ : Set M) j = singularCoboundariesB ℚ M ℚ j := by
  ext ψ
  cases j with
  | zero =>
    rw [mem_coboundariesOn_zero, isVanishingOn_univ_iff]
    exact (Submodule.mem_bot ℚ).symm
  | succ i =>
    rw [mem_coboundariesOn_succ]
    simp_rw [isVanishingOn_univ_iff, sub_eq_zero]
    exact ⟨fun ⟨β, h⟩ => ⟨β, h.symm⟩, fun ⟨β, h⟩ => ⟨β, h.symm⟩⟩

end Univ

end FurtherProofs.RationalSurgery.AlgebraicTopology
