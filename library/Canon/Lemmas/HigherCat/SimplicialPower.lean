import Canon.Lemmas.HigherCat.SimplicialUnder
import Canon.Lemmas.HigherCat.VertexPower
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Powers of simplicial categories

The power of a simplicial category by the vertices of a simplex has the corresponding power of its
classifying space as classifying space.

## Main definitions

* `HigherCat.simplicialPower D N`: the power.
* `HigherCat.diagNervePower`: its classifying space.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace HigherCat

/-- The power of a simplicial category by the vertices of the `n`-simplex. -/
def simplicialPower (D : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) (N : SimplexCategoryᵒᵖ) :
    SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj L := Cat.of (Fin (N.unop.len + 1) → D.obj L)
  map α := (Functor.pi fun _ => (D.map α).toFunctor).toCatHom
  map_id L := by
    refine congrArg Functor.toCatHom ((congrArg (fun F : D.obj L ⟶ D.obj L =>
      Functor.pi fun _ : Fin (N.unop.len + 1) => F.toFunctor) (D.map_id L)).trans ?_)
    rfl
  map_comp α β := by
    refine congrArg Functor.toCatHom ((congrArg (fun F : D.obj _ ⟶ D.obj _ =>
      Functor.pi fun _ : Fin (N.unop.len + 1) => F.toFunctor) (D.map_comp α β)).trans ?_)
    rfl

variable (D : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) (N : SimplexCategoryᵒᵖ)

/-- The classifying space of a power is the power of the classifying space. -/
def diagNervePower : diagNerve.obj (simplicialPower D N) ≅
    (vertexPower.obj N).obj (diagNerve.obj D) :=
  NatIso.ofComponents (fun L => Equiv.toIso
    { toFun := fun c v =>
        (c : Fin (L.unop.len + 1) ⥤ (Fin (N.unop.len + 1) → D.obj L)) ⋙ Pi.eval _ v
      invFun := fun c => Functor.pi' fun v => (c v : Fin (L.unop.len + 1) ⥤ D.obj L)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => rfl

end HigherCat
