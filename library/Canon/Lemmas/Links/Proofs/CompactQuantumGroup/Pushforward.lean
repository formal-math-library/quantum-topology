import Canon.Lemmas.QuantumGroup.CompactMatrix.Transfer
import Canon.Published.CompactQuantumGroup.Pushforward

/-!
# The image of a corepresentation under a morphism of compact matrix quantum groups

A map between the algebras of coefficients of two compact matrix quantum groups that respects the
comultiplications carries unitary corepresentations of the first one to corepresentations of the
second one. The construction `CompactMatrixQuantumGroup.CoefficientHom.mapCorep` is the push-forward
`Published.CompactQuantumGroup.Morphism.mapCorep`.

## Main results

* `Published.Links.Pushforward.mapCorep_eq`: the two corepresentations are equal.
-/

universe u

namespace Published.Links.Pushforward

variable {n m : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {H : CompactMatrixQuantumGroup.{u} m}

/-- **Push-forward of corepresentations.** The image
`CompactMatrixQuantumGroup.CoefficientHom.mapCorep` of a unitary corepresentation under a map of the
algebras of coefficients is its push-forward `Published.CompactQuantumGroup.Morphism.mapCorep` along
the morphism of quantum groups with the same underlying map. -/
theorem mapCorep_eq (φ : CompactMatrixQuantumGroup.CoefficientHom G H) (V : UnitaryCorep G) :
    φ.mapCorep V = CompactQuantumGroup.Morphism.mapCorep ⟨φ.toHom, φ.comul_toHom⟩ V := rfl

end Published.Links.Pushforward
