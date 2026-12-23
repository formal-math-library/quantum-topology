import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestack
import Canon.Lemmas.MainEquivalence.Lines.LineDescent
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassifyingTorsors

/-!
# The points of the stack of lines

The derived stack of lines, the one to which the prestack of lines has a universal map, has the
invertible modules as points over ordinary algebras.

## Main results

* `LanglandsStatement.isEquivalence_toClassicalPoints_lines`
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.DerivedFoundations

noncomputable section

namespace LanglandsStatement

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}

/-- **Over ordinary algebras, the points of the stack of lines are the invertible modules.** -/
theorem isEquivalence_toClassicalPoints_lines {j : (linePrestack k).toPrestack ⟶ Z}
    (hj : IsUniversalMapTo IsDerivedStack j.hom) :
    InfinityCat.IsEquivalence (toClassicalPoints ((linePrestack k).toPrestackUnit ≫ j.hom)) :=
  isEquivalence_of_isUniversalMapTo (E := Over.mk _) (leftFibrations_pointsProjection _)
    (hasClassicalProductDescent_pointsProjection hasProductHoms_linePrestack
      hasProductPoints_linePrestack)
    (hasClassicalEtaleDescent_pointsProjection hasHomDescent_linePrestack
      hasEffectiveDescent_linePrestack) _
    ⟨hj.1, hj.2.1, fun Y hY hY' =>
      ((linePrestack k).isLocalAlong_toPrestackUnit hY).comp (hj.2.2 Y hY hY')⟩
    isPullback_classicalPoints _ (toClassicalPoints_inclusion _)

end LanglandsStatement

end
