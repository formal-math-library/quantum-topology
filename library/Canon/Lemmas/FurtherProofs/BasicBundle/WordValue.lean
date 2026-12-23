/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Charts

/-!
# Values of words as functions on bundles

The vacuum vector moved by a word has a value at each linear form on a vacuum module. On a bundle
that is glued by words near each point these values can fit together to functions on its base.

## Main definitions

* `HopfAlgebra.CellDatum.WordBundle.function W E N χ`: the value as a function on the base.
* `HopfAlgebra.CellDatum.IsWordValue`: functions on a bundle that are locally such values.
* `HopfAlgebra.CellDatum.VacuumModule.IsTheta`: a vacuum whose values at two words of one bundle
  differ by a unit.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum ℂ H ι X Y}
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm}

/-- The value of a linear form at the vector of the word, as a function on the base. -/
def WordBundle.function (W : D.WordBundle C) (E : C.toTwoChartCurve.Disc) {ℓ : ℕ}
    (N : D.VacuumModule hκ hκs ℓ) (χ : Module.Dual ℂ N.V) : Γ(W.M.obj.base.left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of W.R)).inv (N.value E χ W.w)

/-- Functions on the base of a bundle, one for each linear form on a vacuum module, are **values of
words** if near each point a word glues the bundle and they are the values at its vector. -/
def IsWordValue (E : C.toTwoChartCurve.Disc)
    (z : Bun Z ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ))))
    (v : ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), Module.Dual ℂ N.V → Γ(z.base.left, ⊤)) : Prop :=
  ∀ s : z.base.left, ∃ (W : D.WordBundle C) (u : W.M.obj ⟶ z), IsOpenImmersion u.base.left ∧
    s ∈ Set.range u.base.left ∧ ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ) (χ : Module.Dual ℂ N.V),
      u.base.left.appTop (v ℓ N χ) = W.function E N χ

/-- A **theta vacuum**: its values at words that glue isomorphic bundles differ by units. -/
def VacuumModule.IsTheta {ℓ : ℕ} (N : D.VacuumModule hκ hκs ℓ) (E : C.toTwoChartCurve.Disc)
    (ψ : Module.Dual ℂ N.V) : Prop :=
  ψ ∈ N.vacua E ∧ ∀ (R : Type) [CommRing R] [Algebra ℂ R]
    (w w' : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
    C.toTwoChartCurve.GluesSame (D.word w) (D.word w') →
      ∃ u : Rˣ, N.value E ψ w = u * N.value E ψ w'

end HopfAlgebra.CellDatum
