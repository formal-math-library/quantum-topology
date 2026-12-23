import Canon.HigherFusion.GappedBoundary.Fus
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Existence
import Canon.Lemmas.Checks.Proofs.HigherCat.DualizableObjects

/-!
# The objects and morphisms of the fully dualizable part

The fully dualizable part of a symmetric monoidal 3-category consists of the 3-dualizable objects
and has all adjoints.

## Main results

* `HigherFusion.FdPart.nonempty_iff`: exactly the symmetric monoidal 3-categories have such a part.
* `HigherFusion.FdPart.isKDualizableObject_iff`: its objects are the 3-dualizable objects.
* `HigherFusion.FdPart.hasDuals`: its objects have duals and its morphisms have adjoints.
* `HigherFusion.FdPart.existsUnique_iso`: it is unique.
-/

open CategoryTheory HigherCat NUpleSimplicialSpace

namespace HigherFusion.FdPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **Existence.**  The functors that have a fully dualizable part are the symmetric monoidal
3-categories. -/
theorem nonempty_iff : Nonempty (FdPart C) ↔ IsSymmetricMonoidalComplete C :=
  ⟨fun ⟨E⟩ => E.isPart.1, fun h =>
    let ⟨D, ι, hι⟩ := exists_isFullyDualizablePart C h
    ⟨⟨D, ι, hι⟩⟩⟩

/-- **Objects.**  The objects of the fully dualizable part are the 3-dualizable objects. -/
theorem isKDualizableObject_iff (E : FdPart C) (x : (C.obj (1 : ℕ)).Obj) :
    IsKDualizableObject 3 C x ↔ ∃ d, objMap (E.partι.app (1 : ℕ)) d = x :=
  Checks.DualizableObjects.isKDualizableObject_iff_of_isFullyDualizablePart E.isPart x

/-- **Morphisms.**  In the fully dualizable part all objects have duals and all 1-morphisms and
2-morphisms have adjoints. -/
theorem hasDuals (E : FdPart C) : HasDuals E.part :=
  ((isFullyDualizableCategory_iff_complete_and_hasDuals E.part (by decide)).1 E.isPart.2.1.2).2

/-- **Uniqueness.**  Two fully dualizable parts are isomorphic over `C` in exactly one way. -/
theorem existsUnique_iso (E E' : FdPart C) :
    ∃! e : E.part ≅ E'.part, e.hom ≫ E'.partι = E.partι := by
  have := E.isPart.2.1.mono
  have := E'.isPart.2.1.mono
  obtain ⟨a, ha⟩ := E'.isPart.2.2 _ _ E.isPart.2.1
  obtain ⟨b, hb⟩ := E.isPart.2.2 _ _ E'.isPart.2.1
  exact ⟨⟨a, b, (cancel_mono E.partι).1 (by simp [ha, hb]),
    (cancel_mono E'.partι).1 (by simp [ha, hb])⟩, ha,
      fun e he => Iso.ext ((cancel_mono E'.partι).1 (he.trans ha.symm))⟩

end HigherFusion.FdPart
