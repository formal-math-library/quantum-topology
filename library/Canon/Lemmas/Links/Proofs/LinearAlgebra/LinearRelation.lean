import Canon.Export.TQFT.BoundaryRelation
import Canon.Other.Proofs.Lemmas.Algebra.LagrangianRelation

/-!
# Images and preimages under a linear relation

A linear relation from `V` to `W` is a submodule of `V × W`, and it carries submodules of `V`
forwards and submodules of `W` back. The library has these operations over every commutative ring,
`Export.relationImage` and `Export.relationPreimage`, and a second time for real vector spaces,
`Canon.relationImage` and `Canon.relationPreimage`. The latter are the former at the ring `ℝ`.

## Main results

* `Published.Links.LinearRelation.relationImage_eq`: the images agree.
* `Published.Links.LinearRelation.relationPreimage_eq`: the preimages agree.
-/

namespace Published.Links.LinearRelation

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The image `Canon.relationImage` of a subspace under a linear relation of real vector spaces is
the image `Export.relationImage`, which is defined over every commutative ring, at the ring
`ℝ`. -/
theorem relationImage_eq (N : Submodule ℝ (V × W)) (L : Submodule ℝ V) :
    Canon.relationImage N L = Export.relationImage N L :=
  rfl

/-- The preimage `Canon.relationPreimage` of a subspace under a linear relation of real vector
spaces is the preimage `Export.relationPreimage`, which is defined over every commutative ring, at
the ring `ℝ`. -/
theorem relationPreimage_eq (N : Submodule ℝ (V × W)) (L : Submodule ℝ W) :
    Canon.relationPreimage N L = Export.relationPreimage N L :=
  rfl

end Published.Links.LinearRelation
