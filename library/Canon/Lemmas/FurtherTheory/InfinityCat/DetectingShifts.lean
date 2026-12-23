import Canon.Lemmas.InfinityCat.CompactObjects.ShiftCompact
import Canon.Lemmas.InfinityCat.Stable.DetectsInvertible
import Canon.Lemmas.InfinityCat.Stable.Octahedron
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects

/-!
# The shifts of a generator detect invertible edges

If maps from the shifts of an object of a stable quasicategory detect its zero objects, then a small
set of these shifts detects invertible edges.

## Main results

* `FurtherTheory.exists_detectsInvertible_shifts`: the statement.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  InfinityCat InfinityFoundations

namespace FurtherTheory

/-- **The shifts of a generator detect invertible edges.** -/
theorem exists_detectsInvertible_shifts [Small.{w} (ULift.{u} ℤ)] {C : SSet.{u}}
    (hst : SSet.IsStableCategory C) {z : C _⦋0⦌}
    (hdet : ∀ X : hoFunctor.obj C, (∀ (n : ℤ) (y : C _⦋0⦌), IsShift C n z y →
      Subsingleton ((hoObj y : hoFunctor.obj C) ⟶ X)) → IsZero X) :
    ∃ S : Set (C _⦋0⦌), Small.{w} S ∧ (∀ s ∈ S, ∃ n : ℤ, IsShift C n z s) ∧
      DetectsInvertible S := by
  have := hst.quasicategory
  let _ : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hst
  let _ : Preadditive (hoFunctor.obj C) := hoPreadditive hst
  have := hasZeroObject_hoFunctor hst.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hst n
  let φ := suspensionShiftIso hst
  let _ : Pretriangulated (hoFunctor.obj C) := cofiberPretriangulated hst φ
  let r : ℤ → C _⦋0⦌ := fun n => ((hoObj z : hoFunctor.obj C)⟦n⟧).as.as
  have hr : ∀ n, IsShift C n z (r n) := fun n => (isShift_iff φ hst n z _).2 ⟨Iso.refl _⟩
  refine ⟨Set.range r, small_of_surjective (Set.rangeFactorization_surjective (f := r)), ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨n, hr n⟩
  let E := ((truncation 2).obj C).HomotopyCategory
  let _ : HasShift E ℤ := ‹HasShift (hoFunctor.obj C) ℤ›
  let _ : Preadditive E := ‹Preadditive (hoFunctor.obj C)›
  have : HasZeroObject E := ‹HasZeroObject (hoFunctor.obj C)›
  have : ∀ n : ℤ, (shiftFunctor E n).Additive :=
    ‹∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive›
  let _ : Pretriangulated E := ‹Pretriangulated (hoFunctor.obj C)›
  refine detectsInvertible_of_isZero _ ?_ fun Z hZ => hdet Z fun n y hy => ?_
  · rintro _ ⟨n, rfl⟩
    exact ⟨r (n - 1), ⟨_, rfl⟩, ⟨((shiftFunctorAdd' (hoFunctor.obj C) (n - 1) (1 : ℤ) n
      (by omega)).app (hoObj z)).symm⟩⟩
  · obtain ⟨e⟩ := (isShift_iff φ hst n z y).1 hy
    exact ⟨fun a b => (cancel_epi e.hom).1 ((hZ _ ⟨n, rfl⟩ _).trans (hZ _ ⟨n, rfl⟩ _).symm)⟩

end FurtherTheory
