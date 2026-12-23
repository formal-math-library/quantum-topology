/-
The action of a monad on the underlying object of a module.
-/
import Canon.InfinityCat.Monad
import Canon.InfinityCat.MonoidalTensor

/-!
# Actions of monads

A module over a monad `T` has, as the marked entry of its value at the map `[0] → [1]`, `0 ↦ 0`,
the edge of `C` by which `T` acts on its underlying object.

## Main definitions

* `InfinityCat.Monadicity.moduleActionSimplex`: the edge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.Monadicity

variable {C : SSet.{u}}

/-- The action on the underlying object of a module over a monad: the marked entry of the module
at the edge of `0 ↦ 0 : [0] → [1]`. -/
def moduleActionSimplex (T : (monads C) _⦋0⦌) (m : (monadModules C T) _⦋0⦌) : C _⦋1⦌ :=
  markedEntry (((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm m.1.1).app _
    (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).edge)

end InfinityCat.Monadicity
