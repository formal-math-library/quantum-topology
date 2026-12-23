import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunRepFamily
import Canon.Lemmas.LanglandsStatement.DetLine.GlobalSections

/-!
# The determinant line on the stack of bundles exists

The determinant bundle of the adjoint representation is the determinant of cohomology of a family
of vector bundles times a constant line, hence a line bundle, and its global sections over affine
test schemes form the determinant line.  Only the line bundle is needed here, not the class of the
normalisation.

## Main results

* `LanglandsTheory.exists_detLine`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement

namespace LanglandsTheory

/-- **The determinant line exists.** -/
theorem exists_detLine {k : Type u} [Field k] [IsAlgClosed k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] (C : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve C.hom] :
    ∃ L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))),
      IsDetLine L := by
  refine exists_isDetLine_of_isLineBundle ?_
  have hL : (Scheme.Modules.structureModule C.left).IsVectorBundle :=
    Scheme.Modules.isVectorBundle_of_frames fun _ =>
      ⟨⊤, trivial, 1, _, Scheme.Modules.isFrame_structureModule (X := C.left) ⊤⟩
  have hT : Scheme.Modules.IsLocallyFreeOfRank 1 (Bun.trivialDet C
      (HopfAlgebra.adjointComodule k H) (Scheme.Modules.structureModule C.left)) :=
    (DetCohomology.detBaseChangeData C.hom).isLocallyFree
      ((Scheme.Modules.isVectorBundle_freeModule _ _).tensorObj (hL.pullback _))
  unfold Bun.detAdjoint
  rw [(Bun.isPerfectTwist_curve hL).normalisedDet_eq, Bun.detCohomologyModule_eq _ hL]
  exact ((Bun.repFamily _ hL).isLineBundle_detModule _).tensor
    (StackModule.isLineBundle_const _ (Scheme.Modules.isLocallyFreeOfRank_one_dual hT))

end LanglandsTheory

end
