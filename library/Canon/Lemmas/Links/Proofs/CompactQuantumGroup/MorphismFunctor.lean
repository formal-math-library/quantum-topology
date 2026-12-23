import Canon.Lemmas.QuantumGroup.CompactMatrix.Transfer
import Canon.Published.CompactQuantumGroup.Pushforward

/-!
# The functor of a morphism of compact quantum groups in two versions

A `*`-homomorphism of the coefficient algebras of two compact matrix quantum groups that respects
the comultiplications is applied to the entries of unitary corepresentations and leaves the
intertwiners as they are. The functors `CompactMatrixQuantumGroup.CoefficientHom.functor` and
`Published.CompactQuantumGroup.Morphism.functor` of the same homomorphism are equal.

## Main results

* `Published.Links.MorphismFunctor.functor_eq`: the two functors are equal.
-/

namespace Published.Links.MorphismFunctor

open CompactMatrixQuantumGroup CompactQuantumGroup

universe u

variable {n m : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {H : CompactMatrixQuantumGroup.{u} m}

/-- The functor `CompactMatrixQuantumGroup.CoefficientHom.functor` is the functor
`Published.CompactQuantumGroup.Morphism.functor` of the morphism with the same homomorphism of the
coefficient algebras. -/
theorem functor_eq (φ : CoefficientHom G H) :
    φ.functor = Morphism.functor ⟨φ.toHom, φ.comul_toHom⟩ :=
  rfl

end Published.Links.MorphismFunctor
