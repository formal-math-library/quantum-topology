import Canon.Lemmas.Links.Proofs.LieBialgebra.EnvelopingModule
import Canon.Lemmas.Quantization.DrinfeldYetter.Comonoid

/-!
# The enveloping algebra as an object of the deformed category of Drinfeld–Yetter modules

In the category of dimodules of a Lie bialgebra that is deformed by a Drinfeld associator, an object
is a module with the structure of a dimodule. The object `LieBialgebra.envObj` is the enveloping
algebra with the structure that corresponds to `Published.LieBialgebra.envelopingModule`.

## Main results

* `Published.Links.EnvelopingObject.envObj_eq`: the object and its structure.
-/

universe u v

namespace Published.Links.EnvelopingObject

open Published.LieBialgebra Published.Links.DrinfeldYetter

variable {k : Type u} {g : Type v} [CommRing k] [Algebra ℚ k] [LieRing g] [LieAlgebra k g]

/-- **The enveloping algebra as an object.** For every Drinfeld associator, the object
`LieBialgebra.envObj` of the deformed category of a Lie bialgebra is its enveloping algebra with the
Drinfeld–Yetter module `Published.LieBialgebra.envelopingModule` of the opposite cobracket as
structure, under the correspondence of all dimodules with Drinfeld–Yetter modules, which keeps the
action and the coaction. -/
theorem envObj_eq (L : LieBialgebra k g) (Φ : _root_.LieBialgebra.UnitAssociator k) :
    _root_.LieBialgebra.envObj L Φ = ⟨⟨UniversalEnvelopingAlgebra k g⟩,
      equiv L (UniversalEnvelopingAlgebra k g)
        ⟨envelopingLieRingModule, envelopingLieModule, envelopingModule (opposite L)⟩⟩ :=
  congrArg (LieBialgebra.FormalDimod.mk ⟨UniversalEnvelopingAlgebra k g⟩)
    (EnvelopingModule.envDimod_eq L).symm

end Published.Links.EnvelopingObject
