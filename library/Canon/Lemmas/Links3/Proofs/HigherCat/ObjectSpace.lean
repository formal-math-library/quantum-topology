import Canon.HigherCat.Core
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedObjects

/-!
# The space of objects of an n-uple simplicial space

The proofs take the space of objects of an (n+1)-uple simplicial space after splitting off the first
index.  This is the official space of objects.

## Main results

* `Published3.Links.ObjectSpace.objectSpace_obj`: the space of objects.
* `Published3.Links.ObjectSpace.objectSpace_map`: the maps between the spaces of objects.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat BraidedDualizability.FramedPart

namespace Published3.Links.ObjectSpace

variable {n : ℕ}

/-- The multi-index `0` followed by `(0, …, 0)` is `(0, …, 0)`. -/
theorem consFunctor_zero : (consFunctor n).obj (⦋0⦌, zeroIndex n) = zeroIndex (n + 1) :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- The space of objects, read after splitting off the first index, is the official one. -/
theorem objectSpace_obj (X : NUpleSimplicialSpace.{u} (n + 1)) : (objectSpace n).obj X = X.core :=
  congrArg (fun K => X.obj (op K)) consFunctor_zero

/-- The map of the spaces of objects is the level `(0, …, 0)` of the map. -/
theorem objectSpace_map {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) :
    (objectSpace n).map f ≫ eqToHom (objectSpace_obj Y) =
      eqToHom (objectSpace_obj X) ≫ f.app (op (zeroIndex (n + 1))) := by
  have h := f.naturality (eqToHom (congrArg op (consFunctor_zero (n := n))))
  rw [eqToHom_map, eqToHom_map] at h
  exact h.symm

end Published3.Links.ObjectSpace
