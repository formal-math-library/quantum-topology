import Canon.Lemmas.RootSystem.WeylMultiplicityCount
import Canon.Published.RootSystem.CharacterMultiplicity

/-!
# Multiplicities in a virtual character

The multiplicity of the simple module of a dominant highest weight in a virtual character is defined
twice, as `QuantumGroup.CartanDatum.weylMultiplicity` and as
`Published.RootSystem.characterMultiplicity`. The two are equal.
-/

namespace Published.Links.CharacterMultiplicity

/-- The multiplicities `QuantumGroup.CartanDatum.weylMultiplicity` and
`Published.RootSystem.characterMultiplicity` of a weight `κ` in a virtual character `E` are equal,
for every Cartan datum with a finite index set. -/
theorem weylMultiplicity_eq {I : Type*} [Fintype I] (C : QuantumGroup.CartanDatum I)
    (E : AddMonoidAlgebra ℤ (I → ℤ)) (κ : I → ℤ) :
    C.weylMultiplicity E κ = Published.RootSystem.characterMultiplicity C E κ :=
  rfl

end Published.Links.CharacterMultiplicity
