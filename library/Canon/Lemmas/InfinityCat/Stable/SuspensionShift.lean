import Canon.InfinityFoundations.StableHomotopyCategory
import Canon.Lemmas.InfinityCat.Stable.SectionOfSuspension
import Canon.Lemmas.InfinityCat.Stable.ShiftOfSuspension

/-!
# The shift of a stable ∞-category is suspension

## Main definitions and results

* `InfinityCat.suspensionIsoEquiv`: `S` is suspension as soon as it takes the first corner of
  suspension squares to the last one.
* `InfinityCat.suspensionShiftIso`: the shift given by suspension is suspension.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite
open InfinityFoundations

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- The first corner is an equivalence on homotopy categories. -/
theorem isEquivalence_hoFunctor_suspensionSource (hC : IsStableCategory C) :
    (hoFunctor.map (suspensionSource C)).toFunctor.IsEquivalence :=
  isEquivalence_hoFunctor_map (isEquivalence_suspensionFirstCorner_of_stable hC)

/-- The last corner is an equivalence on homotopy categories. -/
theorem isEquivalence_hoFunctor_suspensionTarget (hC : IsStableCategory C) :
    (hoFunctor.map (suspensionTarget C)).toFunctor.IsEquivalence :=
  isEquivalence_hoFunctor_map (isEquivalence_suspensionLastCorner hC)

/-- In a stable ∞-category, `S` is suspension as soon as it has a natural isomorphism from `S` of the
first corner of suspension squares to the last corner. -/
def suspensionIsoEquiv (hC : IsStableCategory C) (S : hoFunctor.obj C ⥤ hoFunctor.obj C) :
    SuspensionIso C S ≃ ((hoFunctor.map (suspensionSource C)).toFunctor ⋙ S ≅
      (hoFunctor.map (suspensionTarget C)).toFunctor) where
  toFun φ := φ.toIso
  invFun e := ⟨e, exists_section_of_iso_suspension_of_stable hC e⟩

/-- The shift by `1` is suspension. -/
def suspensionShiftIso (hC : IsStableCategory C) :
    letI := suspensionHasShift hC
    SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)) :=
  letI := suspensionHasShift hC
  (suspensionIsoEquiv hC _).symm (suspensionCornerIso hC)

end InfinityCat
