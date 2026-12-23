/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.WordValueUnit
import Canon.Lemmas.FurtherProofs.BundlePicard.WordCocycle

/-!
# Frames of line bundles over the bundles glued by words

## Main definitions

* `HopfAlgebra.CellDatum.WordCocycle.IsFrame`: generators of a line bundle over all bundles glued by
  words, which change by a cocycle of words.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)

namespace HopfAlgebra.CellDatum.WordCocycle

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum ℂ H ι X Y}
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}

/-- The sections `e` are **frames** of the module `M` over the bundles glued by words: they generate,
and maps of glued bundles change them by the units of the cocycle. -/
structure IsFrame (τ : D.WordCocycle C.toTwoChartCurve)
    (M : StackModule (Bun.toBase (C := Z) (G := (Spec (.of H)).asOver (Spec (.of ℂ)))))
    (e : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      Γ(M.obj (gluedBundle C (D.word w)), ⊤)) : Prop where
  isGenerator {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) :
    Scheme.Modules.IsGenerator _ (e w)
  restrict_eq {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] (f : R →ₐ[ℂ] R')
    {w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)} {w' : List (ι × R' ⊗[ℂ] C.toTwoChartCurve.A)}
    {u₀ : Points ℂ H (R' ⊗[ℂ] C.toTwoChartCurve.A₀)} {u₁ : Points ℂ H (R' ⊗[ℂ] C.toTwoChartCurve.A₁)}
    (h : C.toTwoChartCurve.Carries u₀ u₁ (paramMap H C.toTwoChartCurve.A f (D.word w)) (D.word w')) :
    StatementNotions.restrictSection M (gluedMap C f h) (e w) =
      (show Γ((Bun.toBase.obj (gluedBundle C (D.word w'))).left, ⊤) from
        (gluedModel C (D.word w')).function
          (τ.unit (mapWord C.toTwoChartCurve.A f w) w' u₀ u₁).val) • e w'

end HopfAlgebra.CellDatum.WordCocycle
