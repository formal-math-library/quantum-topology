import Canon.Lemmas.CategoryTheory.ShiftOfEquivalence
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget

/-!
# The suspension of a stable ∞-category as a shift

The two corners of suspension squares of a stable ∞-category are equivalences, so they define an
autoequivalence of its homotopy category, and this autoequivalence extends to a shift by the
integers.

## Main definitions and results

* `InfinityCat.suspensionEquivalence`: suspension, as an autoequivalence.
* `InfinityCat.suspensionHasShift`: the shift.
* `InfinityCat.suspensionCornerIso`: the shift by `1` takes the first corner of a suspension square to
  the last one.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- Suspension of a stable ∞-category, as an autoequivalence of its homotopy category. -/
def suspensionEquivalence (hC : IsStableCategory C) : hoFunctor.obj C ≌ hoFunctor.obj C :=
  have := isEquivalence_hoFunctor_map (isEquivalence_suspensionFirstCorner_of_stable hC)
  have := isEquivalence_hoFunctor_map (isEquivalence_suspensionLastCorner hC)
  (hoFunctor.map
      ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0))).toFunctor.asEquivalence.symm.trans
    (hoFunctor.map ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1))).toFunctor.asEquivalence

/-- The shift by the integers given by suspension. -/
@[instance_reducible]
def suspensionHasShift (hC : IsStableCategory C) : HasShift (hoFunctor.obj C) ℤ :=
  (suspensionEquivalence hC).hasShiftInt

/-- The shift by `1` takes the first corner of a suspension square to the last one. -/
def suspensionCornerIso (hC : IsStableCategory C) :
    letI := suspensionHasShift hC
    (hoFunctor.map ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0))).toFunctor ⋙
        shiftFunctor (hoFunctor.obj C) (1 : ℤ) ≅
      (hoFunctor.map ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1))).toFunctor :=
  letI := suspensionHasShift hC
  have := isEquivalence_hoFunctor_map (isEquivalence_suspensionFirstCorner_of_stable hC)
  have := isEquivalence_hoFunctor_map (isEquivalence_suspensionLastCorner hC)
  let a := (hoFunctor.map
    ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0))).toFunctor.asEquivalence
  Functor.isoWhiskerLeft _ (suspensionEquivalence hC).hasShiftIntOneIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight a.unitIso.symm _ ≪≫ Functor.leftUnitor _

end InfinityCat
