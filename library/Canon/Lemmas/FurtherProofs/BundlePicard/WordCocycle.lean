/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedBundle
import Canon.Lemmas.FurtherProofs.BasicBundle.WordBaseChange
import Canon.Lemmas.FurtherProofs.BundlePicard.WordCharacter

/-!
# The maps of glued bundles and cocycles of words

A line bundle on the stack of bundles on a curve has frames over the bundles glued by words in the
root elements of the group.  The maps between these bundles compare the frames by units, which form a
cocycle.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.Carries`: points over the charts that carry one transition
  to another.
* `ClassicalLanglands.BunG.gluedMap`: the map of glued bundles that they give.
* `HopfAlgebra.CellDatum.WordCocycle`: units of parameters for all words that glue isomorphic bundles.
* `HopfAlgebra.CellDatum.WordCocycle.HasExponent`: the exponent of a cocycle at a point of the curve.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (C : TwoChartCurve k)
  [CommRing R] [Algebra k R]

/-- The points `u₀` and `u₁` of the group over the charts carry the bundle glued by `g'` to that glued
by `g`. -/
def Carries (u₀ : Points k H (R ⊗[k] C.A₀)) (u₁ : Points k H (R ⊗[k] C.A₁))
    (g g' : Points k H (R ⊗[k] C.A)) : Prop :=
  g * pointsMap k H ((C.res₁ R).restrictScalars k) u₁ =
    pointsMap k H ((C.res₀ R).restrictScalars k) u₀ * g'

end ClassicalLanglands.Picard.TwoChartCurve

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- The map of glued bundles over a map of parameters given by points of the group over the
charts. -/
def gluedMap (f : R →ₐ[k] R') {g : Points k H (R ⊗[k] C.toTwoChartCurve.A)}
    {g' : Points k H (R' ⊗[k] C.toTwoChartCurve.A)}
    {u₀ : Points k H (R' ⊗[k] C.toTwoChartCurve.A₀)} {u₁ : Points k H (R' ⊗[k] C.toTwoChartCurve.A₁)}
    (h : C.toTwoChartCurve.Carries u₀ u₁ (paramMap H C.toTwoChartCurve.A f g) g') :
    gluedBundle C g' ⟶ gluedBundle C g :=
  (gluedModel C g).map (gluedModel C g') ((TwoChartTorsor.isTransition_glue g).exists_hom
    (TwoChartTorsor.isTransition_glue g') f u₀ u₁ h).choose

end ClassicalLanglands.BunG

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  (D : CellDatum ℂ H ι X Y)

/-- The image of a word under a map of parameters. -/
abbrev mapWord (A : Type) [CommRing A] [Algebra ℂ A] {R R' : Type} [CommRing R] [Algebra ℂ R]
    [CommRing R'] [Algebra ℂ R'] (f : R →ₐ[ℂ] R') (w : List (ι × R ⊗[ℂ] A)) :
    List (ι × R' ⊗[ℂ] A) :=
  w.map (Prod.map id (Algebra.TensorProduct.map f (AlgHom.id ℂ A)))

/-- A **cocycle of words**: units of the parameters for any two words and points of the group over the
charts of a curve that carry the bundle glued by the second word to that glued by the first. -/
structure WordCocycle (C : TwoChartCurve ℂ) where
  /-- The unit; it matters only for words and points as above. -/
  unit {R : Type} [CommRing R] [Algebra ℂ R] (w w' : List (ι × R ⊗[ℂ] C.A))
    (u₀ : Points ℂ H (R ⊗[ℂ] C.A₀)) (u₁ : Points ℂ H (R ⊗[ℂ] C.A₁)) : Rˣ
  map_unit {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] (f : R →ₐ[ℂ] R')
    {w w' : List (ι × R ⊗[ℂ] C.A)} {u₀ : Points ℂ H (R ⊗[ℂ] C.A₀)} {u₁ : Points ℂ H (R ⊗[ℂ] C.A₁)}
    (h : C.Carries u₀ u₁ (D.word w) (D.word w')) :
    Units.map (f : R →* R') (unit w w' u₀ u₁) =
      unit (mapWord C.A f w) (mapWord C.A f w') (paramMap H C.A₀ f u₀) (paramMap H C.A₁ f u₁)
  unit_mul_unit {R : Type} [CommRing R] [Algebra ℂ R] {w w' w'' : List (ι × R ⊗[ℂ] C.A)}
    {u₀ v₀ : Points ℂ H (R ⊗[ℂ] C.A₀)} {u₁ v₁ : Points ℂ H (R ⊗[ℂ] C.A₁)}
    (h : C.Carries u₀ u₁ (D.word w) (D.word w')) (h' : C.Carries v₀ v₁ (D.word w') (D.word w'')) :
    unit w w' u₀ u₁ * unit w' w'' v₀ v₁ = unit w w'' (u₀ * v₀) (u₁ * v₁)
  unit_zero {R : Type} [CommRing R] [Algebra ℂ R] {w w' : List (ι × R ⊗[ℂ] C.A)}
    (h : ∀ p ∈ w, p.2 = 0) (h' : ∀ p ∈ w', p.2 = 0) : unit w w' 1 1 = 1

/-- The cocycle has the **exponent** `n` for the root `i` at the point where the second chart has its
expansions: its units at the words whose simple pole cancels are the powers of `1 + α β`. -/
def WordCocycle.HasExponent {D : CellDatum ℂ H ι X Y} {C : TwoChartCurve ℂ} (τ : D.WordCocycle C)
    (E : C.Disc) (i : ι) (n : ℤ) : Prop :=
  ∀ {p z : C.A}, IsDualPair (fun _ : Unit => E.exp) () p z → ∀ (α β : ℂ) (h : 1 + α * β ≠ 0)
    (u₁ : Points ℂ H (ℂ ⊗[ℂ] C.A₁)),
    C.Carries 1 u₁ (D.word (D.poleWord i ((1 : ℂ) ⊗ₜ[ℂ] p) ((1 : ℂ) ⊗ₜ[ℂ] z) α β)) (D.word []) →
      τ.unit (D.poleWord i ((1 : ℂ) ⊗ₜ[ℂ] p) ((1 : ℂ) ⊗ₜ[ℂ] z) α β) [] 1 u₁ = Units.mk0 _ h ^ n

end HopfAlgebra.CellDatum
