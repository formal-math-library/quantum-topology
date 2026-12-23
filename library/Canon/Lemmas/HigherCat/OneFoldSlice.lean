import Canon.Lemmas.HigherCat.OneFold

/-!
# A 1-uple simplicial space is the one of its slice

Every 1-uple simplicial space is isomorphic to the 1-uple simplicial space of a simplicial
space, namely of its slice in its only direction.  So what is known for simplicial spaces
holds for all 1-uple simplicial spaces, after transport along this isomorphism.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.ofSimplicialSliceIso`: the isomorphism from the 1-uple
  simplicial space of the slice of `X` to `X`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace NUpleSimplicialSpace

/-- For multi-indices with one entry, reading off the entry and inserting it at the only place
of a fixed multi-index gives the multi-index back, naturally. -/
def evalSliceIso (k : Fin 1 → SimplexCategory) :
    Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙ sliceFunctor 0 k ≅ 𝟭 _ :=
  NatIso.pi' (Fin.cases (Iso.refl _) fun j => j.elim0)

/-- A 1-uple simplicial space is the 1-uple simplicial space of its slice in its only
direction. -/
def ofSimplicialSliceIso (X : NUpleSimplicialSpace.{u} 1) (k : Fin 1 → SimplexCategory) :
    ofSimplicial.obj (X.slice 0 k) ≅ X :=
  Functor.isoWhiskerRight (NatIso.op (evalSliceIso k)).symm X ≪≫ X.leftUnitor

end NUpleSimplicialSpace

end HigherCat
