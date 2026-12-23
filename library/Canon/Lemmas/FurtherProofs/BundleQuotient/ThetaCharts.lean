/-
Charts of the stack of semistable bundles.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Model
import Canon.Lemmas.ClassicalLanglands.Semistable.Adjoint
import Canon.Lemmas.FurtherNotions.SemistableBundles.CurveExtension
import Canon.Lemmas.FurtherProofs.BundleQuotient.Charts
import Canon.Lemmas.FurtherProofs.BundleQuotient.Setting

/-!
# Charts of the stack of semistable bundles

The universal bundles with a frame of sections and an invertible determinant are charts of the stack
of semistable bundles modulo the group of changes of frames. The ratios of the determinants for two
systems of covectors are functions on them.

## Main definitions

* `BundleQuotient.Setting.DetectsSemistable`: the determinants tell which bundles are semistable.
* `BundleQuotient.Setting.IsThetaAtlas`: charts by universal bundles with a frame.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)

namespace BundleQuotient.Setting

variable {k H L : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing L] [HopfAlgebra k L]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  (D : Setting C.toTwoChartCurve H)

/-- The group is reductive, and a bundle over an algebraically closed field is semistable exactly if
its determinant is invertible for some covectors over the ground field. -/
def DetectsSemistable [CharZero k] : Prop :=
  HopfAlgebra.IsReductive k H ∧ ∀ ⦃K : Type u⦄ [Field K] [IsAlgClosed K] [Algebra k K]
    (T : TwoChartTorsor H C.toTwoChartCurve K) (M : Model T),
    M.E.HasSemistableAdjoint (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left ↔
      ∃ l w, D.IsThetaFrame l T w

/-- The charts are the universal bundles with a frame and an invertible determinant for the
covectors `l i`, with the action of the group of changes of frames and the ratios of the
determinants. -/
structure IsThetaAtlas {ι : Type u} (l : ι → Fin (D.r * D.e) → Fin D.r → k)
    (g : Fin D.a → Fin D.a → L) {P : ObjectProperty (Bun X ((Spec (.of H)).asOver (Spec (.of k))))}
    (A : QuotientCharts L (P.ι ⋙ Bun.toBase) ι) : Prop where
  exists_model (i : ι) : ∃ (U : TwoChartTorsor H C.toTwoChartCurve (A.B i))
    (v : Fin D.a → U.P₀.rows D.c × U.P₁.rows D.c) (M : Model U) (f : M.obj ≅ (A.obj i).obj),
    Bun.toBase.map f.hom ≫ (A.base i).hom = 𝟙 _ ∧ D.IsUniversal (l i) U v ∧
      D.IsFrameAction U v g (A.isAlgebraCoaction i) ∧ ∀ j G₀ G₁, U.IsGram D.σ v G₀ G₁ →
        A.ratio i j * D.theta (l i) (l i) G₀ = D.theta (l j) (l i) G₀

end BundleQuotient.Setting
