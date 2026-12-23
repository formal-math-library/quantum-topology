/-
The trivial double cover.
-/
import Canon.Manifold.SpinCovering

/-!
# The trivial double cover

The product of a space with two points is a double cover, whose sheets are exchanged by the exchange
of the two points.
-/

namespace FurtherTheory.LagrangianFloer

/-- The projection of the product of a space with two points is a double cover. -/
theorem isDoubleCovering_fst (U : Type*) [TopologicalSpace U] :
    IsDoubleCovering (Prod.fst : U × Bool → U) :=
  ⟨isCoveringMap_fst_of_discreteTopology Bool, Set.ncard_preimage_fst_bool⟩

/-- The exchange of the two sheets of the trivial double cover. -/
theorem sheetSwap_fst {U : Type*} [TopologicalSpace U] (y : U × Bool) :
    (isDoubleCovering_fst U).sheetSwap y = (y.1, !y.2) :=
  Set.eq_of_ne_of_ncard_preimage_eq_two (isDoubleCovering_fst U).2
    ((isDoubleCovering_fst U).otherPoint_ne y) ((isDoubleCovering_fst U).apply_otherPoint y)
    (fun h => by simpa using congrArg Prod.snd h) rfl

end FurtherTheory.LagrangianFloer
