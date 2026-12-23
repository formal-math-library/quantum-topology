import Canon.HigherCat.NUple

/-!
# The rows of an (n+1)-uple simplicial space

* `HigherCat.firstRow κ`: the simplicial space in the first index, at the later indices `κ`.
-/

universe u

open CategoryTheory

namespace HigherCat

/-- The row of an (n+1)-uple simplicial space at the later indices `κ`: the simplicial space in the
first index, with the later indices fixed at `κ`. -/
def firstRow {n : ℕ} (κ : Fin n → SimplexCategory) :
    NUpleSimplicialSpace.{u} (n + 1) ⥤ NUpleSimplicialSpace.{u} 1 :=
  (Functor.whiskeringLeft _ _ _).obj
    (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙ Prod.sectL SimplexCategory κ ⋙
      consFunctor n).op

end HigherCat
