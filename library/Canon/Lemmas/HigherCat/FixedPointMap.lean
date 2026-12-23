/-
The restriction of equivariant maps along a homotopy fixed point of their source.
-/
import Canon.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.Equivariant
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Restriction along a homotopy fixed point

A homotopy fixed point `u` of a simplicial set `P` with an action of a simplicial group `G` is
an equivariant map from the universal space of `G` to `P`. Composition with `u` restricts the
equivariant maps from `P` to a second simplicial set `Y` with an action of `G` to homotopy
fixed points of `Y`.

* `HigherCat.equivariantHom.precomp v`: the restriction of equivariant maps along an equivariant
  map `v` of their sources.
* `HigherCat.homotopyFixedPoints.precomp u`: the restriction along `u`, a map of simplicial sets
  from the equivariant maps from `P` to `Y` to the homotopy fixed points of `Y`.
* `HigherCat.homotopyFixedPoints.map x`: the same composition as a map of simplicial sets in
  `u`, for an equivariant map `x` from `P` to `Y`.

The underlying point of the composite is the value of the equivariant map at the point
underlying `u`, and the path component of the composite depends only on the path components of
`u` and of the equivariant map.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

open homotopyFixedPoints (universalSpace)

section Map

variable {G P Y : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Y]

/-- The map of homotopy fixed points induced by an equivariant map `x` from `P` to `Y`, a vertex
of the simplicial set of equivariant maps: a homotopy fixed point of `P`, an equivariant map
from the universal space of `G` to `P`, goes to its composite with `x`, and a simplex of
homotopy fixed points to its composite with the degenerate simplex on `x`. -/
def homotopyFixedPoints.map (x : (equivariantHom G P Y).toSSet _⦋0⦌) :
    homotopyFixedPoints G P ⟶ homotopyFixedPoints G Y where
  app n := ↾fun a =>
    ⟨a.1.comp ((equivariantHom G P Y).toSSet.map (n.unop.const ⦋0⦌ 0).op x).1, fun c b g e =>
      (congrArg (((equivariantHom G P Y).toSSet.map (n.unop.const ⦋0⦌ 0).op x).1.app c b)
        (a.2 c b g e)).trans
        (((equivariantHom G P Y).toSSet.map (n.unop.const ⦋0⦌ 0).op x).2 c b g (a.1.app c b e))⟩
  naturality n m θ := by
    ext a
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext e
    rfl

/-- The induced map composes, at every simplicial level, with the equivariant map at that
level. -/
theorem homotopyFixedPoints.map_app_val_app (x : (equivariantHom G P Y).toSSet _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) (a : (homotopyFixedPoints G P).obj n) (c : SimplexCategoryᵒᵖ)
    (b : n ⟶ c) (e : (universalSpace G).obj c) :
    ((homotopyFixedPoints.map x).app n a).1.app c b e =
      x.1.app c (c.unop.const ⦋0⦌ 0).op (a.1.app c b e) :=
  rfl

/-- The underlying point of the image of a homotopy fixed point is the image of its underlying
point. -/
theorem homotopyFixedPoints.forget_map_app (x : (equivariantHom G P Y).toSSet _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) (a : (homotopyFixedPoints G P).obj n) :
    (homotopyFixedPoints.forget G Y).app n ((homotopyFixedPoints.map x).app n a) =
      x.1.app n (n.unop.const ⦋0⦌ 0).op ((homotopyFixedPoints.forget G P).app n a) := by
  exact (homotopyFixedPoints.forget_app_apply G Y n _).trans
    ((homotopyFixedPoints.map_app_val_app x n a n (𝟙 n) _).trans
      (congrArg (x.1.app n (n.unop.const ⦋0⦌ 0).op)
        (homotopyFixedPoints.forget_app_apply G P n a).symm))

/-- The restriction of the equivariant maps out of `P` along an equivariant map `v` from `P'` to
`P`: an equivariant map from `P` to `Y`, or a simplex of such maps, is composed with `v`. -/
def equivariantHom.precomp {P' : SSet.{u}} [ModObj G P']
    (v : (equivariantHom G P' P).toSSet _⦋0⦌) :
    (equivariantHom G P Y).toSSet ⟶ (equivariantHom G P' Y).toSSet where
  app n := ↾fun y =>
    ⟨((equivariantHom G P' P).toSSet.map (n.unop.const ⦋0⦌ 0).op v).1.comp y.1, fun c b g e =>
      (congrArg (y.1.app c b)
        (((equivariantHom G P' P).toSSet.map (n.unop.const ⦋0⦌ 0).op v).2 c b g e)).trans
        (y.2 c b g _)⟩
  naturality n m θ := by
    ext y
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext e
    rfl

/-- The restriction of the equivariant maps out of `P` along a homotopy fixed point `u` of `P`:
an equivariant map from `P` to `Y`, or a simplex of such maps, is composed with the equivariant
map `u` from the universal space to `P`. -/
def homotopyFixedPoints.precomp (u : (homotopyFixedPoints G P) _⦋0⦌) :
    (equivariantHom G P Y).toSSet ⟶ homotopyFixedPoints G Y :=
  equivariantHom.precomp u

/-- The image of a vertex `u` of the homotopy fixed points is the composite of `u` with the
equivariant map. -/
theorem homotopyFixedPoints.map_app_zero_val (x : (equivariantHom G P Y).toSSet _⦋0⦌)
    (u : (homotopyFixedPoints G P) _⦋0⦌) :
    ((homotopyFixedPoints.map x).app (op ⦋0⦌) u).1 = u.1.comp x.1 := by
  have hc : ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
    congrArg Quiver.Hom.op (Subsingleton.elim _ _)
  have hx : (equivariantHom G P Y).toSSet.map ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op
      x = x := by
    rw [hc, Functor.map_id_apply]
  change u.1.comp ((equivariantHom G P Y).toSSet.map _ x).1 = u.1.comp x.1
  rw [hx]

/-- The restriction along `u` takes an equivariant map to the image of `u` under the map that
it induces. -/
theorem homotopyFixedPoints.precomp_app_zero (u : (homotopyFixedPoints G P) _⦋0⦌)
    (x : (equivariantHom G P Y).toSSet _⦋0⦌) :
    (homotopyFixedPoints.precomp u).app (op ⦋0⦌) x =
      (homotopyFixedPoints.map x).app (op ⦋0⦌) u := by
  have hc : ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
    congrArg Quiver.Hom.op (Subsingleton.elim _ _)
  have hu : (homotopyFixedPoints G P).map ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op u =
      u := by
    rw [hc, Functor.map_id_apply]
  refine Subtype.ext (Eq.trans ?_ (homotopyFixedPoints.map_app_zero_val x u).symm)
  change ((homotopyFixedPoints G P).map _ u).1.comp x.1 = u.1.comp x.1
  rw [hu]

/-- The restriction along `u` composes, at every simplicial level, the degenerate simplex on `u`
with the equivariant map at that level. -/
theorem homotopyFixedPoints.precomp_app_val_app (u : (homotopyFixedPoints G P) _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) (y : (equivariantHom G P Y).toSSet.obj n) (c : SimplexCategoryᵒᵖ)
    (b : n ⟶ c) (e : (universalSpace G).obj c) :
    ((homotopyFixedPoints.precomp u).app n y).1.app c b e =
      y.1.app c b (u.1.app c ((n.unop.const ⦋0⦌ 0).op ≫ b) e) :=
  rfl

/-- The underlying point of the restriction of an equivariant map along `u` is the value of the
map at the point underlying `u`. -/
theorem homotopyFixedPoints.forget_precomp_app_zero (u : (homotopyFixedPoints G P) _⦋0⦌)
    (x : (equivariantHom G P Y).toSSet _⦋0⦌) :
    (homotopyFixedPoints.forget G Y).app (op ⦋0⦌)
        ((homotopyFixedPoints.precomp u).app (op ⦋0⦌) x) =
      x.1.app (op ⦋0⦌) (𝟙 _) ((homotopyFixedPoints.forget G P).app (op ⦋0⦌) u) := by
  have hc : ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
    congrArg Quiver.Hom.op (Subsingleton.elim _ _)
  rw [homotopyFixedPoints.precomp_app_zero, homotopyFixedPoints.forget_map_app, hc]

/-- Homotopy fixed points of `P` in one path component restrict an equivariant map to homotopy
fixed points in one path component. -/
theorem homotopyFixedPoints.π₀_mk_precomp_app_eq {u u' : (homotopyFixedPoints G P) _⦋0⦌}
    (h : SSet.π₀.mk u = SSet.π₀.mk u') (x : (equivariantHom G P Y).toSSet _⦋0⦌) :
    SSet.π₀.mk ((homotopyFixedPoints.precomp u).app (op ⦋0⦌) x) =
      SSet.π₀.mk ((homotopyFixedPoints.precomp u').app (op ⦋0⦌) x) := by
  have e := congrArg (SSet.mapπ₀ (homotopyFixedPoints.map x)) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  rw [homotopyFixedPoints.precomp_app_zero, homotopyFixedPoints.precomp_app_zero]
  exact e

end Map

end HigherCat
