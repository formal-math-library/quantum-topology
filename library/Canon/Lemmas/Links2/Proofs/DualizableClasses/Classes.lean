/-
The classes of dualizable objects, in the proofs and officially.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Power.Duals
import Canon.Published2.DualizableClasses

/-!
# The classes of dualizable objects

The proofs about framed field theories of dimension one use the path components of the space of
objects that contain a dualizable object.  They are the official classes of dualizable objects.

## Main statements

* `Published2.Links.DualizableClasses.dualizableClasses_eq`: the two sets of components are equal.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.Links.DualizableClasses

/-- **The classes of dualizable objects.**  For every symmetric monoidal Segal space the set of path
components of the proofs is the official set of classes of dualizable objects. -/
theorem dualizableClasses_eq {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (hA : IsSymmetricMonoidal A) :
    CobordismLow.DimensionOne.dualizableClasses hA =
      Published2.DualizableClasses.dualizableClasses hA :=
  Set.ext fun _ => exists_congr fun _ => and_comm

end Published2.Links.DualizableClasses
