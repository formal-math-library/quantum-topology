import Canon.Lemmas.Links.Proofs.TensorCat.OrbitCategory
import Canon.Lemmas.TensorCat.Orbit.Halves
import Canon.Published.TensorCat.OrbitParity

/-!
# Odd morphisms of the orbit category of a central involution

The orbit category of a central involution `B` is written in two ways, as `TensorCat.Orbit B` and as
`Published.TensorCat.OrbitCategory C (ZMod 2)`. In both, a morphism is odd when its untwisted
component is zero. The isomorphism of the two categories carries the odd morphisms to the odd
morphisms.

## Main results

* `Published.Links.OrbitParity.isOdd_iff`: the odd morphisms of the two categories.
-/

open CategoryTheory TensorCat

universe v u

namespace Published.Links.OrbitParity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- **Odd morphisms.** A morphism `f` of the orbit category of a central involution is odd in the
sense of `TensorCat.Orbit.IsOdd` exactly when its image under the isomorphism
`Published.Links.OrbitCategory.orbitFunctor` of the orbit categories is odd in the sense of
`Published.TensorCat.OrbitHom.IsOdd`. -/
theorem isOdd_iff (B : CentralInvolution C) {V W : Orbit B} (f : V ⟶ W) :
    letI := OrbitCategory.shift B
    haveI := OrbitCategory.additive_shiftFunctor B
    Orbit.IsOdd f ↔ Published.TensorCat.OrbitHom.IsOdd ((OrbitCategory.orbitFunctor B).map f) :=
  letI := OrbitCategory.shift B
  (Eq.congr_left (OrbitCategory.of_add_of_zero (X := V.obj) (Y := W.obj) f.f₀ f.f₁)).symm

end Published.Links.OrbitParity
