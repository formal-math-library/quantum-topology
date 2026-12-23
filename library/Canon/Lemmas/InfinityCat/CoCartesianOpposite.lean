import Canon.Lemmas.ComplementaryLemmas.DualFibration.PlainOpposite
import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Cartesian

/-!
# CoCartesian fibrations are the opposites of Cartesian fibrations

* `InfinityCat.isCoCartesianFibration_iff_op`
-/

universe u

open CategoryTheory SSet

namespace InfinityCat

/-- **A map is a coCartesian fibration exactly when its opposite is a Cartesian fibration.** -/
theorem isCoCartesianFibration_iff_op {X S : SSet.{u}} (p : X ⟶ S) :
    IsCoCartesianFibration p ↔ SSet.IsCartesianFibration (opFunctor.map p) :=
  ⟨ComplementaryLemmas.isCartesianFibration_op, fun h =>
    (ComplementaryLemmas.isCoCartesianFibration_op h).of_isPullback
      (.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.inv.naturality p).symm⟩)⟩

end InfinityCat
