import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunNormalised
import Canon.Lemmas.LanglandsStatement.DetLine.GlobalSections

/-!
# The determinant line exists

For a smooth projective curve over an algebraically closed field the determinant bundle of the
adjoint representation is a line bundle on the stack of bundles, so its global sections over
affine test schemes form the determinant line.

## Main results

* `ClassicalLanglands.Bun.isLineBundle_detAdjoint`.
* `LanglandsStatement.exists_isDetLine`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] [IsAlgClosed k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]

/-- The determinant bundle `det_G` is a line bundle. -/
theorem isLineBundle_detAdjoint : (detAdjoint H C).IsLineBundle :=
  isLineBundle_normalisedDet _ (Scheme.Modules.isVectorBundle_of_frames fun _ =>
    ⟨⊤, trivial, 1, _, Scheme.Modules.isFrame_structureModule (X := C.left) ⊤⟩)

end ClassicalLanglands.Bun

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]

/-- Some line on the stack of bundles on algebras is the determinant line. -/
theorem exists_isDetLine :
    ∃ L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))),
      IsDetLine L :=
  exists_isDetLine_of_isLineBundle (Bun.isLineBundle_detAdjoint H C)

end LanglandsStatement

end
