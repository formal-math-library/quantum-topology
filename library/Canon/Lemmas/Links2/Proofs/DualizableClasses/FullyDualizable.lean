/-
The classes of fully dualizable objects, in the proofs and officially.
-/
import Canon.CobordismLow.Powers.Proofs.Constants
import Canon.Published2.FullyDualizableClasses

/-!
# The classes of fully dualizable objects

The proofs about powers of higher categories use the path components of the space of objects that
contain a fully dualizable object.  For a symmetric monoidal `(∞, n)`-category they are the official
equivalence classes of fully dualizable objects.

## Main statements

* `Published2.Links.DualizableClasses.fullyDualizableClasses_eq`: the two sets of components are
  equal.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace Published2.Links.DualizableClasses

variable {n : ℕ}

/-- **The classes of fully dualizable objects.**  For every symmetric monoidal complete `n`-fold
Segal space the set of path components of the proofs is the official set of equivalence classes of
fully dualizable objects. -/
theorem fullyDualizableClasses_eq {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hA : IsSymmetricMonoidalComplete A) :
    CobordismLow.Powers.fullyDualizableClasses A = FullyDualizableClasses.classes A hA := by
  have key : ∀ (x : (A.obj (1 : ℕ)).Obj) (v : ⦋0⦌ ⟶ ⦋0⦌),
      (A.obj (1 : ℕ)).core.map v.op x = x := fun x v => by
    rw [Subsingleton.elim v (𝟙 _), op_id]
    exact ConcreteCategory.congr_hom ((A.obj (1 : ℕ)).core.map_id _) x
  ext c
  constructor
  · rintro ⟨x, rfl, hx⟩
    exact ⟨x, fun v => (key x v).symm ▸ hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, rfl, key x (𝟙 _) ▸ hx (𝟙 _)⟩

end Published2.Links.DualizableClasses
