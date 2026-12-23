import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# The simplicial algebra of functions on the vertices of simplices

At level `n` it is the algebra of functions on the `n + 1` vertices of the `n`-simplex.  Its
tuples form codiscrete simplicial sets, so it is weakly contractible, while no level is zero.

## Main definitions

* `FurtherTheory.vertexFunctions k`: this simplicial algebra.
-/

universe u

open CategoryTheory Opposite

namespace FurtherTheory

variable (k : Type u) [CommRing k]

/-- Functions on the vertices of simplices, as a simplicial algebra. -/
noncomputable def vertexFunctions : SimplicialObject (CommAlgCat.{u} k) where
  obj n := CommAlgCat.of k (Fin (n.unop.len + 1) → k)
  map θ := CommAlgCat.ofHom
    (AlgHom.pi fun i => Pi.evalAlgHom k (fun _ => k) (θ.unop.toOrderHom i))
  map_id _ := rfl
  map_comp _ _ := rfl

end FurtherTheory
