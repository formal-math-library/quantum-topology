import Canon.Lemmas.RingTheory.ExtAlgebra.TensorLeftMap
import Canon.Published3.Hopf.ModuleTensor

/-!
# Tensoring maps of modules over a bialgebra from the left

The map `id ⊗ g` of a map `g` of modules over a bialgebra, which a proof in the library uses, is the
value of the official tensor product functor `Published3.moduleTensoringRight`.

## Main results

* `Published3.Links.ModuleTensor.moduleTensoringRight_map`: the natural transformations agree.
* `Published3.Links.ModuleTensor.moduleTensoringRight_map_app`: their components agree.
-/

universe u

open CategoryTheory

namespace Published3.Links.ModuleTensor

variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H] {M M' : ModuleCat.{u} H}

/-- The natural transformation `- ⊗ M ⟶ - ⊗ M'` of the proof is the official one. -/
theorem moduleTensoringRight_map (g : M ⟶ M') :
    (moduleTensoringRight k H).map g = Bialgebra.tensorLeftNatTrans k g :=
  rfl

/-- The map `id ⊗ g` of the proof is the component of the official natural transformation. -/
theorem moduleTensoringRight_map_app (g : M ⟶ M') (N : ModuleCat.{u} H) :
    ((moduleTensoringRight k H).map g).app N = Bialgebra.tensorLeftMap k N g :=
  rfl

end Published3.Links.ModuleTensor
