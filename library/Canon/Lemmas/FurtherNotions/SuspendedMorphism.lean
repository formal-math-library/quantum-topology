import Canon.HigherFusion.GappedBoundary.BoundaryTheory
import Canon.Lemmas.FurtherNotions.SuspendedMorphism.Reading

/-!
# Nonzero 3-morphisms of the double suspension of a category

In the double suspension of a category `C` the 2-morphisms between the two 1-morphisms are the
objects of `C` and the 3-morphisms are its morphisms.  There a 3-morphism is nonzero exactly when
some endomorphism of its source changes it by composition; in a preadditive category this says that
the morphism is not `0`.

## Main results

* `FurtherNotions.SuspendedMorphism.isNonzeroThreeMorphism_iff`: the nonzero 3-morphisms.
* `FurtherNotions.SuspendedMorphism.isNonzeroThreeMorphism_iff_ne_zero`: in a preadditive category the
  nonzero 3-morphisms are the nonzero morphisms.
-/

namespace FurtherNotions.SuspendedMorphism

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat TensorCat.TCPresentation
open CartesianMonoidalCategory MonoidalCategory
open HigherFusion HigherFusion.SuspendedCategory

noncomputable section

section General

variable {Y : NUpleSimplicialSpace.{0} 3} {C : Type} [SmallCategory C] (R : Reading C Y)

/-- The 3-morphism of a morphism is nonzero exactly when some endomorphism of its source changes it
by composition. -/
theorem Reading.isNonzeroThreeMorphism_iff {A B : C} (u : A ⟶ B) :
    IsNonzeroThreeMorphism Y (R.morphism u) ↔ ∃ s : A ⟶ A, s ≫ u ≠ u := by
  constructor
  · rintro ⟨a, b, f, g, θ, θ', v, hv, s, hs⟩
    have e : objMap (SplitBar.cell θ θ') v = R.morphism u :=
      (congrArg (fun φ => objMap φ v)
        (SplitBar.homSpaceMap_comp_homSpaceArrow (doubleArrowMap Y f g) θ θ')).symm.trans
          (R.eq_of_isEquivalentObj _ _ hv)
    have hr := runs_cell R.constantPaths v
    rw [e] at hr
    have hA := injective_map_toZero _ (hr.1.symm.trans (R.runs u).1)
    have hB := injective_map_toZero _ (hr.2.symm.trans (R.runs u).2)
    obtain ⟨k, hk⟩ := R.exists_eq (A := A) (B := A) (objMap (SplitBar.cell θ θ) s)
      (hA ▸ runs_cell R.constantPaths s)
    exact ⟨k, fun h => hs ((R.isCompositeArrow_iff hA hA hB hk e e).2 h)⟩
  · rintro ⟨k, hk⟩
    obtain ⟨a, b, f, g, θ, hA⟩ := R.exists_object A
    obtain ⟨θ', hB⟩ := R.lift_object θ A B hA
    obtain ⟨d, hd⟩ := R.lift_morphism θ A u hA
    obtain ⟨d', hd'⟩ := R.lift_morphism θ A k hA
    obtain ⟨v, hv⟩ := exists_cell_eq (θ := θ) (θ' := θ') R.constantPaths d
      (by rw [hA, hB, hd]; exact R.runs u)
    obtain ⟨s, hs⟩ := exists_cell_eq (θ := θ) (θ' := θ) R.constantPaths d'
      (by rw [hA, hd']; exact R.runs k)
    rw [hd] at hv
    rw [hd'] at hs
    refine ⟨a, b, f, g, θ, θ', v, ?_, s, fun h =>
      hk ((R.isCompositeArrow_iff hA hA hB hs hv hv).1 h)⟩
    rw [← hv]
    exact (congrArg (fun φ => objMap φ v)
      (SplitBar.homSpaceMap_comp_homSpaceArrow (doubleArrowMap Y f g) θ θ')) ▸
        isEquivalentObj_self _ _

end General

section Suspension

variable {C : Type} [SmallCategory C] (o : C)

/-- In the double suspension of a category the 3-morphism of `u` is nonzero exactly when some
endomorphism of the source of `u` changes it by composition. -/
theorem isNonzeroThreeMorphism_iff {A B : C} (u : A ⟶ B) :
    IsNonzeroThreeMorphism (space C o) ((reading o).morphism u) ↔ ∃ s : A ⟶ A, s ≫ u ≠ u :=
  (reading o).isNonzeroThreeMorphism_iff u

/-- Where the 2-morphisms are the objects of a preadditive category and the 3-morphisms its
morphisms, nonzero means different from `0`. -/
theorem isNonzeroThreeMorphism_iff_ne_zero [Preadditive C] {A B : C} (u : A ⟶ B) :
    IsNonzeroThreeMorphism (space C o) ((reading o).morphism u) ↔ u ≠ 0 :=
  (isNonzeroThreeMorphism_iff o u).trans
    ⟨fun ⟨s, hs⟩ h => hs (by rw [h, Limits.comp_zero]),
      fun h => ⟨0, fun e => h (e.symm.trans Limits.zero_comp)⟩⟩

end Suspension

end

end FurtherNotions.SuspendedMorphism
