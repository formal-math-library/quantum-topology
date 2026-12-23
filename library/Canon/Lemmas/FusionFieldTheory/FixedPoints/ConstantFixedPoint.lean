/-
Vertices fixed by a simplicial group as homotopy fixed points.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.HomotopyFibres

/-!
# Constant homotopy fixed points

A vertex fixed by every simplex of a simplicial group is a homotopy fixed point, with the vertex
as its underlying point.

* `FusionFieldTheory.constantFixedPoint`: the fixed point.
* `FusionFieldTheory.forget_constantFixedPoint`: its underlying point.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace FusionFieldTheory

variable {G R : SSet.{u}} [GrpObj G] [ModObj G R]

/-- A vertex fixed by every simplex of the group, as a homotopy fixed point. -/
def constantFixedPoint (r₀ : R _⦋0⦌)
    (hfix : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c),
      smulApp G R g (R.map (c.unop.const ⦋0⦌ 0).op r₀) = R.map (c.unop.const ⦋0⦌ 0).op r₀) :
    (homotopyFixedPoints G R) _⦋0⦌ :=
  ⟨Functor.HomObj.ofNatTrans (SSet.const r₀),
    (ofNatTrans_mem_equivariantHom_iff G _ _ _ _).2
      ((isModHom_iff_smulApp G _ _ _).2 fun c g _ => (hfix c g).symm)⟩

/-- The underlying point of the constant fixed point is the vertex. -/
theorem forget_constantFixedPoint (r₀ : R _⦋0⦌)
    (hfix : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c),
      smulApp G R g (R.map (c.unop.const ⦋0⦌ 0).op r₀) = R.map (c.unop.const ⦋0⦌ 0).op r₀) :
    (homotopyFixedPoints.forget G R).app (op ⦋0⦌) (constantFixedPoint r₀ hfix) = r₀ := by
  refine (homotopyFixedPoints.forget_app_apply G R _ _).trans ?_
  change R.map ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op r₀ = r₀
  rw [show ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
    congrArg Quiver.Hom.op (Subsingleton.elim _ _), Functor.map_id_apply]

end FusionFieldTheory
