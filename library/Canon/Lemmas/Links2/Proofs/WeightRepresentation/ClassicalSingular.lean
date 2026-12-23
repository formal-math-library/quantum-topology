import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.FormalLink
import Canon.Lemmas.KacMoody.HighestWeightVectors

/-!
# Highest weight vectors in tensor powers

The proofs on the Drinfeld-Kohno theorem use the vectors of the `n`-th tensor power of a complex
representation `V` that the generators `e i` of Serre's Lie algebra kill and on which the simple
coroots `h i` act by the values of a weight. This is the official space of highest weight vectors of
the official tensor product of `n` copies of `V`.

## Main statements

* `Published2.Links.WeightRepresentation.tensorProduct_eq`: the actions on the tensor power.
* `Published2.Links.WeightRepresentation.classicalSingular_eq`: the spaces of vectors.
-/

open scoped TensorProduct
open Canon Canon.FiniteType

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published2.Links.WeightRepresentation

variable {I : Type} [DecidableEq I] (D : CartanDatum I) (V : Type) [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V] (n : ℕ)

/-- The official tensor product of `n` copies of a representation is the action of the proofs on the
`n`-th tensor power. -/
theorem tensorProduct_eq :
    HighestWeightVectors.tensorProduct (fun _ : Fin n => LieModule.toEnd ℂ (D.lieAlgebra ℂ) V) =
      KZ.blockLie D V Finset.univ :=
  rfl

/-- The singular vectors of an integral weight in the `n`-th tensor power are the official highest
weight vectors of this weight, with zero, for every representation and every `n`. -/
theorem classicalSingular_eq (μ : I → ℤ) :
    Canon.WeightRepresentation.classicalSingular D V n μ =
      HighestWeightVectors.highestWeightVectors (A := D.cartanMatrix)
        (HighestWeightVectors.tensorProduct fun _ : Fin n => LieModule.toEnd ℂ (D.lieAlgebra ℂ) V)
        fun i => (μ i : ℂ) :=
  Submodule.ext fun _ => Canon.WeightRepresentation.mem_classicalSingular.trans
    ⟨fun h => HighestWeightVectors.mem_highestWeightVectors.2 fun i => ⟨h.2 i, h.1 i⟩,
      fun h => ⟨fun i => (HighestWeightVectors.mem_highestWeightVectors.1 h i).2,
        fun i => (HighestWeightVectors.mem_highestWeightVectors.1 h i).1⟩⟩

end Published2.Links.WeightRepresentation
