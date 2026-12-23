import Canon.HigherCat.UnderlyingSegal
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# The nerve of a category enriched in n-uple simplicial spaces

A category `C` enriched, strictly, in n-uple simplicial spaces has at every multi-index `k` and
every degree `l` an underlying category on the objects of `C`, whose morphisms from `x` to `y` are
the `l`-simplices of the level `k` of the object of morphisms from `x` to `y`.  The nerves of
these categories form an (n+1)-uple simplicial space, the nerve of `C`: its level `(m, k)` is the
space of chains of `m` composable morphisms at the index `k`.

## Main definitions

* `HigherFusion.LevelCat C k l`: the category at the index `k` and the degree `l`.
* `HigherFusion.LevelCat.map`: the functor induced by a map of indices and degrees.
* `HigherFusion.enrichedNerve C`: the nerve.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherFusion

open HigherCat

variable {n : ℕ}

/-- The objects of an enriched category, seen at the index `k` and the degree `l`. -/
def LevelCat (C : Type u) (_ : (Fin n → SimplexCategory)ᵒᵖ) (_ : SimplexCategoryᵒᵖ) : Type u :=
  C

/-- The n-uple simplicial space of morphisms between two objects of an enriched category. -/
abbrev enrichedHom {C : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} n) C] (x y : C) :
    NUpleSimplicialSpace.{u} n :=
  EnrichedCategory.Hom x y

/-- The composition of an enriched category. -/
abbrev enrichedComp {C : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} n) C] (x y z : C) :
    enrichedHom (n := n) x y ⊗ enrichedHom y z ⟶ enrichedHom x z :=
  eComp (NUpleSimplicialSpace.{u} n) x y z

/-- The identities of an enriched category. -/
abbrev enrichedId {C : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} n) C] (x : C) :
    𝟙_ (NUpleSimplicialSpace.{u} n) ⟶ enrichedHom x x :=
  eId (NUpleSimplicialSpace.{u} n) x

namespace LevelCat

variable {C : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]
  {k k' k'' : (Fin n → SimplexCategory)ᵒᵖ} {l l' l'' : SimplexCategoryᵒᵖ}

/-- The category at an index and a degree: the simplices of that degree of the objects of
morphisms at that index, composed by the enriched composition. -/
instance category : Category.{u} (LevelCat C k l) where
  Hom x y := ((EnrichedCategory.Hom (V := NUpleSimplicialSpace.{u} n) (C := C) x y).obj k).obj l
  id x := ((eId (NUpleSimplicialSpace.{u} n) (C := C) x).app k).app l PUnit.unit
  comp {x y z} f g := ((eComp (NUpleSimplicialSpace.{u} n) (C := C) x y z).app k).app l (f, g)
  id_comp {x y} f :=
    congrArg (fun t => (t.app k).app l f) (e_id_comp (NUpleSimplicialSpace.{u} n) (C := C) x y)
  comp_id {x y} f :=
    congrArg (fun t => (t.app k).app l f) (e_comp_id (NUpleSimplicialSpace.{u} n) (C := C) x y)
  assoc {w x y z} f g h :=
    congrArg (fun t => (t.app k).app l (f, (g, h)))
      (e_assoc (NUpleSimplicialSpace.{u} n) (C := C) w x y z)

/-- The functor between the categories at two indices and degrees induced by a map of them; it
is the identity on objects and moves the simplices along the map. -/
def map (φ : k ⟶ k') (ψ : l ⟶ l') : LevelCat C k l ⥤ LevelCat C k' l' where
  obj x := x
  map {x y} f :=
    ((enrichedHom (n := n) (C := C) x y).map φ).app l'
      (((enrichedHom (n := n) (C := C) x y).obj k).map ψ f)
  map_id x :=
    (congrArg (((enrichedHom (n := n) (C := C) x x).map φ).app l')
        (NatTrans.naturality_apply ((enrichedId (n := n) (C := C) x).app k) ψ
          PUnit.unit).symm).trans
      (congrArg (fun t => t.app l' PUnit.unit) ((enrichedId (n := n) (C := C) x).naturality φ)).symm
  map_comp {x y z} f g :=
    (congrArg (((enrichedHom (n := n) (C := C) x z).map φ).app l')
        (NatTrans.naturality_apply ((enrichedComp (n := n) (C := C) x y z).app k) ψ
          ((f, g) : ((enrichedHom (n := n) (C := C) x y ⊗ enrichedHom (n := n) (C := C) y z).obj
            k).obj l)).symm).trans
      (congrArg (fun t => t.app l'
          ((((enrichedHom (n := n) (C := C) x y).obj k).map ψ f,
            ((enrichedHom (n := n) (C := C) y z).obj k).map ψ g) :
            ((enrichedHom (n := n) (C := C) x y ⊗ enrichedHom (n := n) (C := C) y z).obj k).obj l'))
        ((enrichedComp (n := n) (C := C) x y z).naturality φ)).symm

/-- The functor of the identities is the identity. -/
theorem map_id_id : map (C := C) (𝟙 k) (𝟙 l) = 𝟭 (LevelCat C k l) :=
  Functor.hext (fun _ => rfl) fun x y f => by
    refine heq_of_eq ?_
    change ((enrichedHom (n := n) (C := C) x y).map (𝟙 k)).app l
      (((enrichedHom (n := n) (C := C) x y).obj k).map (𝟙 l) f) = f
    simp

/-- The functors of composable maps compose. -/
theorem map_comp_map (φ : k ⟶ k') (φ' : k' ⟶ k'') (ψ : l ⟶ l') (ψ' : l' ⟶ l'') :
    map (C := C) (φ ≫ φ') (ψ ≫ ψ') = map φ ψ ⋙ map φ' ψ' :=
  Functor.hext (fun _ => rfl) fun x y f => by
    refine heq_of_eq ?_
    let H := enrichedHom (n := n) (C := C) x y
    change (H.map (φ ≫ φ')).app l'' ((H.obj k).map (ψ ≫ ψ') f) =
      (H.map φ').app l'' ((H.obj k').map ψ' ((H.map φ).app l' ((H.obj k).map ψ f)))
    rw [← NatTrans.naturality_apply (H.map φ) ψ']
    simp

end LevelCat

variable (C : Type u) [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]

/-- The space of chains of `a` composable morphisms, as an n-uple simplicial space. -/
def enrichedChains (a : ℕ) : NUpleSimplicialSpace.{u} n where
  obj k :=
    { obj := fun l => ComposableArrows (LevelCat C k l) a
      map := fun ψ => ↾fun s => s ⋙ LevelCat.map (𝟙 k) ψ
      map_id := fun l => by
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        exact congrArg (s ⋙ ·) LevelCat.map_id_id
      map_comp := fun ψ ψ' => by
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        exact congrArg (s ⋙ ·) ((congrArg (fun t => LevelCat.map (C := C) t (ψ ≫ ψ'))
          (Category.id_comp (𝟙 k)).symm).trans (LevelCat.map_comp_map _ _ _ _)) }
  map φ :=
    { app := fun l => ↾fun s => s ⋙ LevelCat.map φ (𝟙 l)
      naturality := fun l l' ψ => by
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        refine congrArg (s ⋙ ·) ((LevelCat.map_comp_map _ _ _ _).symm.trans
          (Eq.trans ?_ (LevelCat.map_comp_map _ _ _ _)))
        simp }
  map_id k := by
    ext l s
    exact congrArg (s ⋙ ·) LevelCat.map_id_id
  map_comp φ φ' := by
    ext l s
    exact congrArg (s ⋙ ·) ((congrArg (fun t => LevelCat.map (C := C) (φ ≫ φ') t)
      (Category.id_comp (𝟙 l)).symm).trans (LevelCat.map_comp_map _ _ _ _))

/-- The spaces of chains as a simplicial object: an operator reindexes a chain, composing its
morphisms. -/
def enrichedChainsObject : SimplicialObject (NUpleSimplicialSpace.{u} n) where
  obj a := enrichedChains C a.unop.len
  map θ :=
    { app := fun _ =>
        { app := fun _ => ↾fun s => s.whiskerLeft θ.unop.toOrderHom.monotone.functor
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The nerve of a category enriched in n-uple simplicial spaces, an (n+1)-uple simplicial
space. -/
def enrichedNerve : NUpleSimplicialSpace.{u} (n + 1) :=
  (joinFirst n).obj (enrichedChainsObject C)

end HigherFusion
