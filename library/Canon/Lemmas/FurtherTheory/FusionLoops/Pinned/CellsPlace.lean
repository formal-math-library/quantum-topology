import Canon.HigherCat.Adjoints
import Canon.HigherCat.UnderlyingSegal

/-!
# The cells of degree one at the place after the first index

* `onePlace`: a simplex followed by the zero multi-index.
* `onePlaceEach`: the bisimplicial space of a simplicial object with the indices after the second
  at `⦋0⦌`.
* `cellsPlace`: the cells of degree one as levels of the space split in the first direction.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open HigherCat

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

/-- A simplex followed by the zero multi-index. -/
abbrev onePlace (n : ℕ) : SimplexCategory ⥤ (Fin (n + 1) → SimplexCategory) :=
  Prod.sectL SimplexCategory (zeroIndex n) ⋙ consFunctor n

/-- The bisimplicial space of a simplicial object with the indices after the second at `⦋0⦌`. -/
abbrev onePlaceEach (n : ℕ) :
    SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)) ⥤
      SimplicialObject (SimplicialObject SSet.{u}) :=
  (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringLeft _ _ _).obj (onePlace n).op)

end HigherCat.Bridge

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {n : ℕ}

/-- The index of the cells of degree one is a simplex, a simplex and zeros. -/
def cellPlaceHom (a b : SimplexCategory) :
    (consFunctor (n + 1)).obj (a, (onePlace n).obj b) ⟶ (cellIndexFunctor 1 (n + 2)).obj (a, b) :=
  fun i => Fin.cases (𝟙 _) (fun j => Fin.cases (𝟙 _) (fun _ => 𝟙 _) j) i

/-- The index of the cells of degree one, the other way. -/
def cellPlaceInv (a b : SimplexCategory) :
    (cellIndexFunctor 1 (n + 2)).obj (a, b) ⟶ (consFunctor (n + 1)).obj (a, (onePlace n).obj b) :=
  fun i => Fin.cases (𝟙 _) (fun j => Fin.cases (𝟙 _) (fun _ => 𝟙 _) j) i

/-- The two descriptions of the index of the cells of degree one are isomorphic. -/
def cellPlaceIso (a b : SimplexCategory) :
    (consFunctor (n + 1)).obj (a, (onePlace n).obj b) ≅
      (cellIndexFunctor 1 (n + 2)).obj (a, b) where
  hom := cellPlaceHom a b
  inv := cellPlaceInv a b
  hom_inv_id := funext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ j => induction j using Fin.cases <;> rfl
  inv_hom_id := funext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ j => induction j using Fin.cases <;> rfl

/-- The isomorphism of indices is natural. -/
theorem cellPlaceHom_naturality {a a' b b' : SimplexCategory} (α : a' ⟶ a) (β : b' ⟶ b) :
    (consFunctor (n + 1)).map ((α, (onePlace n).map β) :
        ((a', (onePlace n).obj b') : SimplexCategory × (Fin (n + 1) → SimplexCategory)) ⟶
          (a, (onePlace n).obj b)) ≫ cellPlaceHom a b =
      cellPlaceHom a' b' ≫ (cellIndexFunctor 1 (n + 2)).map ((α, β) :
        ((a', b') : SimplexCategory × SimplexCategory) ⟶ (a, b)) := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ j => induction j using Fin.cases <;> rfl

/-- **The cells of degree one** as levels of the space split in the first direction. -/
noncomputable def cellsPlace (G : NUpleSimplicialSpace.{u} (n + 2)) :
    G.cells 1 ≅ (onePlaceEach n).obj ((splitFirst (n + 1)).obj G) :=
  NatIso.ofComponents (fun a => NatIso.ofComponents
    (fun b => G.mapIso (cellPlaceIso (n := n) a.unop b.unop).op) fun {b b'} β => by
      refine (G.map_comp _ _).symm.trans (Eq.trans ?_ (G.map_comp _ _))
      exact congrArg G.map (Quiver.Hom.unop_inj
        (cellPlaceHom_naturality (n := n) (𝟙 a.unop) β.unop).symm))
    fun {a a'} α => NatTrans.ext (funext fun b => by
      refine (G.map_comp _ _).symm.trans (Eq.trans ?_ (G.map_comp _ _))
      refine congrArg G.map (Quiver.Hom.unop_inj ?_)
      refine (cellPlaceHom_naturality (n := n) α.unop (𝟙 b.unop)).symm.trans ?_
      rw [(onePlace n).map_id]
      rfl)

end HigherCat.Bridge

end FurtherTheory.FusionLoops
