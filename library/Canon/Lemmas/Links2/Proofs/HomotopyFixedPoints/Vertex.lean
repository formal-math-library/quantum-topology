import Canon.Lemmas.FusionFieldTheory.FixedPoints.ConstantFixedPoint
import Canon.Published2.HomotopyFixedPoints.Comparison

/-!
# The constant homotopy fixed point at a fixed vertex

A vertex of a simplicial set that is fixed by every simplex of a simplicial group is a homotopy
fixed point in the proofs. It is the image of the vertex under the official comparison map from the
fixed points to the homotopy fixed points.

## Main results

* `Published2.Links.HomotopyFixedPoints.vertex_mem_fixedPoints_iff`
* `Published2.Links.HomotopyFixedPoints.constantFixedPoint_eq`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published2.Links.HomotopyFixedPoints

open Published2.HomotopyFixedPoints

variable {G R : SSet.{u}} [GrpObj G] [ModObj G R]

/-- A vertex lies in the official fixed points exactly when every simplex of the group fixes the
degenerate simplex at the vertex. -/
theorem vertex_mem_fixedPoints_iff (r : R _⦋0⦌) : r ∈ (fixedPoints G R).obj (op ⦋0⦌) ↔
    ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c),
      smulApp G R g (R.map (c.unop.const ⦋0⦌ 0).op r) = R.map (c.unop.const ⦋0⦌ 0).op r := by
  refine ⟨fun h c g => h c _ g, fun h c b g => ?_⟩
  obtain rfl : b = (c.unop.const ⦋0⦌ 0).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  exact h c g

/-- **Constant homotopy fixed points agree.** The homotopy fixed point of the proofs at a fixed
vertex is the image of this vertex under the official comparison map. -/
theorem constantFixedPoint_eq (r : R _⦋0⦌) (hr : r ∈ (fixedPoints G R).obj (op ⦋0⦌)) :
    FusionFieldTheory.constantFixedPoint r ((vertex_mem_fixedPoints_iff r).1 hr) =
      (comparison G R).app (op ⦋0⦌) ⟨r, hr⟩ := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  obtain rfl : b = (c.unop.const ⦋0⦌ 0).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rfl

end Published2.Links.HomotopyFixedPoints
