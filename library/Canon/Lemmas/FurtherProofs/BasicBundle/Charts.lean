/-
Charts of the stack of bundles on which the bundle is glued by a word.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Agrees
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Model
import Canon.Lemmas.FurtherProofs.BasicBundle.Words
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Charts of words

A word with coefficients in a smooth algebra `R` is a chart of the stack of bundles if the bundle
it glues is a smooth map from `Spec R` to the stack.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.IsVersalAt`: a family with all first-order deformations.
* `HopfAlgebra.CellDatum.WordBundle`: a bundle glued by a word.
* `HopfAlgebra.CellDatum.WordChart`: a chart of words.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R]

/-- A family is **versal** at a rational point if each first-order deformation of the bundle there
is a base change of the family. -/
def IsVersalAt (T : TwoChartTorsor H C R) (z : R →ₐ[k] k) : Prop :=
  ∀ (T₀ : TwoChartTorsor H C k) (h : Hom z T T₀) (T' : TwoChartTorsor H C (TrivSqZeroExt k k))
    (q : Hom (TrivSqZeroExt.fstHom k k k) T' T₀),
    ∃ (f : R →ₐ[k] TrivSqZeroExt k k) (h' : Hom f T T'), (q.comp h').Agrees h

end ClassicalLanglands.BunG.TwoChartTorsor

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum ℂ H ι X Y)
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom] (C : TwoChartCover Z.hom)

/-- A bundle over an affine test scheme that is glued by a word. -/
structure WordBundle where
  /-- The functions on the test scheme. -/
  R : Type
  [commRing : CommRing R]
  [algebra : Algebra ℂ R]
  /-- The word. -/
  w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)
  /-- The family that it glues. -/
  T : TwoChartTorsor H C.toTwoChartCurve R
  isGluedBy : T.IsGluedBy (D.word w)
  /-- The bundle of the family. -/
  M : Model T

/-- A **chart of words** of the stack of bundles: a word over a smooth algebra such that the bundle
it glues is a smooth map to the stack. -/
structure WordChart extends D.WordBundle C where
  smooth : Algebra.Smooth ℂ R
  isSchematicAt : (Bun.toBase : Bun Z _ ⥤ _).IsSchematicAt @Smooth M.obj

variable {D C}

namespace WordBundle

instance (W : D.WordBundle C) : CommRing W.R := W.commRing

instance (W : D.WordBundle C) : Algebra ℂ W.R := W.algebra

end WordBundle

instance (U : D.WordChart C) : Algebra.Smooth ℂ U.R := U.smooth

end HopfAlgebra.CellDatum
