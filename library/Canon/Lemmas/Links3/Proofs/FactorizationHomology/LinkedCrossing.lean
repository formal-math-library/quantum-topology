/-
The linked crossing of the coend algebra.
-/
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.CoendDictionary
import Canon.Other.Proofs.FactorizationHomology.GluingPattern

/-!
# The linked crossing of the coend algebra

`Canon.IsLinkedCrossing F L` says that `L` is an automorphism of `F ⊗ F` with the linked braids as
its restrictions along the legs of the coend.  The official `CoendAlgebra.linkedCrossing` is the
automorphism induced by the linked braids, which exists as soon as tensoring with each object is a
left adjoint.

## Main results

* `Published3.Links.LinkedCrossing.isLinkedCrossing_iff`: the agreement.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.LinkedCrossing

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- **Agreement.**  Where tensoring with each object is a left adjoint, there is one linked crossing
of the coend algebra, the official one. -/
theorem isLinkedCrossing_iff [∀ X : C, (tensorLeft X).IsLeftAdjoint] (F : Canon.CoendAlgebra C)
    (L : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt) :
    Canon.IsLinkedCrossing F L ↔
      L = (FactorizationHomology.Bridge.coendOfOther F).linkedCrossing := by
  refine ⟨(FactorizationHomology.Bridge.coendOfOther F).eq_linkedCrossing L, ?_⟩
  rintro rfl
  exact (FactorizationHomology.Bridge.coendOfOther F).ι_linkedCrossing_hom

end Published3.Links.LinkedCrossing
