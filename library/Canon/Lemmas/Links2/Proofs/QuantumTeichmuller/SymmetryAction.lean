/-
The action of a symmetry of the Farey set on the quantum Teichmüller space: the automorphism used
in the proofs and the official notion.
-/
import Canon.Lemmas.QuantumTeichmuller.MappingClassAction
import Canon.QuantumTeichmuller.MappingClassAction

/-!
# The action of a symmetry on the quantum Teichmüller space

The proofs let a symmetry `φ` of the Farey set act on the quantum Teichmüller space by the
automorphism `FareySet.symmAction κ φ`.  The official notion is the relation
`FareySet.IsMappingClassAction κ φ Ψ`: the automorphism `Ψ` is the action of the diffeomorphism
with the lift `φ`.  For every symmetry exactly one automorphism satisfies it, the one of the
proofs.

## Main results

* `Published2.Links.QuantumTeichmuller.symmAction_eq_iff`: the automorphism of the proofs is the
  official action.
-/

open FareySet FareySet.IdealTriangulation

namespace Published2.Links.QuantumTeichmuller

variable {X : Type*} [TopologicalSpace X] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → X} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R]

/-- For every symmetry of the Farey set, the automorphism of the quantum Teichmüller space used in
the proofs is the official action of the symmetry, and no other automorphism is. -/
theorem symmAction_eq_iff (κ : Rˣ) (φ : orderNormalizer G C)
    (Ψ : quantumTeichmullerSpace G p cusp ι κ ≃ₐ[R] quantumTeichmullerSpace G p cusp ι κ) :
    symmAction κ φ = Ψ ↔ IsMappingClassAction κ φ Ψ := by
  constructor
  · rintro rfl
    exact ⟨fun T => innerFractionSymmEquiv κ φ T, innerFractionSymmEquiv_innerFractionGen φ,
      symmAction_apply_smul φ⟩
  · rintro ⟨A, hA, hΨ⟩
    refine (eq_symmAction φ fun x T => ?_).symm
    rw [← eq_innerFractionSymmEquiv φ T (hA T)]
    exact hΨ x T

end Published2.Links.QuantumTeichmuller
