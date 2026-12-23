import Canon.HigherCat.NUple

/-!
# Simplicial spaces as 1-uple simplicial spaces

A 1-uple simplicial space is a functor on the category of families of simplices indexed by
`Fin 1`. This file gives the passage from a simplicial space `X`, a simplicial object in
simplicial sets, to the 1-uple simplicial space whose level at the one-entry multi-index `(k)`
is `X_k`, and the two facts that turn the conditions on n-uple simplicial spaces into
conditions on `X`: the only slice is `X` itself, and after freezing the only direction all
degeneracy maps are identities.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.ofSimplicial`: the functor from simplicial spaces to 1-uple
  simplicial spaces.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace NUpleSimplicialSpace

/-- The functor regarding a simplicial space as a 1-uple simplicial space: the level of
`ofSimplicial.obj X` at a multi-index `k` with one entry is the level of `X` at that entry. -/
def ofSimplicial : SimplicialObject SSet.{u} ⥤ NUpleSimplicialSpace.{u} 1 :=
  (Functor.whiskeringLeft _ _ _).obj (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op

/-- The objects of the 1-uple simplicial space of a simplicial space `X` are the vertices of
`X_0`. -/
theorem ofSimplicial_obj_obj (X : SimplicialObject SSet.{u}) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (ofSimplicial.obj X).obj k = X.obj (op (k.unop 0)) :=
  rfl

/-- The components of the map of 1-uple simplicial spaces induced by a map of simplicial
spaces are the components of that map. -/
theorem ofSimplicial_map_app {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (ofSimplicial.map f).app k = f.app (op (k.unop 0)) :=
  rfl

/-- The slice of the 1-uple simplicial space of `X` in its only direction is `X`. -/
theorem ofSimplicial_slice (X : SimplicialObject SSet.{u}) (i : Fin 1)
    (k : Fin 1 → SimplexCategory) : (ofSimplicial.obj X).slice i k = X := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

/-- After freezing the only direction of the 1-uple simplicial space of `X`, every degeneracy
map from the level `(0)` is an identity map. -/
theorem ofSimplicial_freeze_map (X : SimplicialObject SSet.{u})
    (k l : Fin 1 → SimplexCategory) :
    ((freezeFunctor (0 : Fin 1) k).op ⋙ ofSimplicial.obj X).map (toZero l).op = 𝟙 _ :=
  X.map_id _

end NUpleSimplicialSpace

end HigherCat
