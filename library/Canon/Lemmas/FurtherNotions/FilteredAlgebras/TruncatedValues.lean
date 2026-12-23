import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.VanishingValues
import Canon.Lemmas.FurtherNotions.FilteredAlgebras.SphereClasses

/-!
# The values of a truncated animated algebra

The homotopy groups of an animated algebra are those of its value at the polynomial algebra on one
variable.  So it is truncated when spheres of higher dimension in this space are constant.

## Main results

* `FurtherNotions.isTruncated_iff_injective_evaluateClass`: truncated algebras by maps from spheres.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.animatedAlgebras

namespace FurtherNotions

variable {k : Type u} [CommRing k]

/-- An animated algebra is truncated exactly when the classes of maps from the higher spheres to
its elements are determined by their base points. -/
theorem isTruncated_iff_injective_evaluateClass {n : ℕ} (v : (animatedAlgebras k) _⦋0⦌) :
    IsTruncated n v ↔ ∀ m, n < m →
      Function.Injective (evaluateClass (basePoint.{u} m) (X := (value v ⟨1⟩).obj)) := by
  refine forall₂_congr fun m _ => (subsingleton_homotopyGroup_iff v m).trans ?_
  rw [← kanObj_simplexValues]
  exact Iff.rfl

/-- The elements of an animated algebra form the value at the polynomial algebra on one
variable. -/
theorem vertexOf_value (w : (animatedAlgebras k) _⦋0⦌) : CoherentNerve.vertexOf (value w ⟨1⟩) =
    (evalAt infinityCategoryOfSpaces.{u} (opVertex ⟨1⟩)).app (op ⦋0⦌) w.1 :=
  (KanNerveConstColimit.eq_vertexOf _).symm.trans (evalAt_app_eq_homOfVertex_app _ _).symm

/-- The classes of maps from the higher spheres to a space that is the value of a truncated algebra
are determined by their base points. -/
theorem injective_evaluateClass_of_isTruncated {n : ℕ} {w : (animatedAlgebras k) _⦋0⦌}
    (hw : IsTruncated n w) {Y : InfinityCat.Kan.{u}} (hY : CoherentNerve.vertexOf Y =
      (evalAt infinityCategoryOfSpaces.{u} (opVertex ⟨1⟩)).app (op ⦋0⦌) w.1) {m : ℕ} (hm : n < m) :
    Function.Injective (evaluateClass (basePoint.{u} m) (X := Y.obj)) := by
  have h := hY.trans (vertexOf_value w).symm
  obtain rfl : Y = value w ⟨1⟩ := congrArg (fun z => z.obj ⟨⟨0⟩⟩) h
  exact (isTruncated_iff_injective_evaluateClass _).1 hw m hm

end FurtherNotions
