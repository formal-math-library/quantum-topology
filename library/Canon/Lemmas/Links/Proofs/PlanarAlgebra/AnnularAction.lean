/-
The action of annular tangles on a shaded planar algebra.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsWord
import Canon.Published.PlanarAlgebra.AnnularAction

/-!
# The linear map of an annular tangle

The linear map `PlanarEmbedding.unaryMap` of a tangle with one input disc, used to compute the
operation of a tangle slice by slice, is the action `Published.PlanarAlgebra.annularAction` of the
annular tangle.

## Main results

* `Published.Links.AnnularAction.unaryMap_eq`: the two linear maps are equal.
-/

open ShadedPlanar

namespace Published.Links.AnnularAction

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] {O : Operations P}

/-- **The action of an annular tangle.**  For each tangle `T` with one input disc, on each shaded
planar algebra, the linear maps `PlanarEmbedding.unaryMap` and
`Published.PlanarAlgebra.annularAction` are equal. -/
theorem unaryMap_eq (h : IsPlanarAlgebra O) {c d : Colour} (T : Picture (fun _ : Unit => c) d) :
    PlanarEmbedding.unaryMap h T = Published.PlanarAlgebra.annularAction h T :=
  LinearMap.ext fun _ => rfl

end Published.Links.AnnularAction
