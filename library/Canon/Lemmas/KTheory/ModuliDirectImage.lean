/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.StackLineBundle.DirectImageTensor
import Canon.Lemmas.KTheory.ConformalBlocksDirectImage

/-!
# Line bundles on the moduli space of semistable bundles are direct images

A line bundle on the moduli space of semistable bundles has an inverse image on the stack of
semistable bundles.  It is the direct image of this inverse image.

## Main results

* `KTheory.ConjugationTwisting.isDirectImage_of_isInvertible`
-/

noncomputable section

open AlgebraicGeometry BundleQuotient CategoryTheory ClassicalLanglands HopfAlgebra
open LieAlgebra.IsKilling Limits Polynomial StackModule StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)

/-- A line bundle on a moduli space of semistable bundles is the direct image of its inverse image
on the stack. -/
theorem BundleQuotient.isDirectImage_of_isModuliSpace {H : Type} [CommRing H] [HopfAlgebra ℂ H]
    [Algebra.FinitePresentation ℂ H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (.of ℂ))}
    [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} (hH : IsReductive ℂ H)
    (hline : ∀ T T' : TwoChartTorsor H C.toTwoChartCurve ℂ,
      ∃ F : TwoChartTorsor H C.toTwoChartCurve ℂ[X],
        Nonempty (TwoChartTorsor.Hom (aeval (0 : ℂ)) F T) ∧
          Nonempty (TwoChartTorsor.Hom (aeval (1 : ℂ)) F T'))
    {V : BlockRepresentation ℂ H} (hV : V.IsIrreducible)
    {P : ObjectProperty (Bun X ((Spec (.of H)).asOver (Spec (.of ℂ))))}
    (hP : P = Bun.HasSemistableAdjoint) {M : Cocone (P.ι ⋙ Bun.toBase)} (hM : IsModuliSpace M)
    {N : M.pt.left.Modules} [N.IsQuasicoherent] (hN : N.IsInvertible)
    {L : StackModule (P.ι ⋙ Bun.toBase)} (i : ofQuasicoherent M.ι.app M.w N ≅ L) :
    IsDirectImage i.hom := by
  subst hP
  obtain ⟨K, _, _, ν, ι, _, A, Q, hν, hA, _, rfl⟩ :=
    exists_quotient_of_isModuliSpace hH hline hV hM
  have h : IsDirectImage (M := ⟨Q.pt, Q.q⟩) (𝟙 (Q.pullModule N)) := fun _ _ hσ =>
    Q.existsUnique_pullbackSectionHom hA hν hN hσ
  simpa only [Category.id_comp] using h.comp_iso i

namespace KTheory.ConjugationTwisting

/-- **Line bundles are direct images**: a line bundle on the moduli space of semistable
`G_ℂ`-bundles on a curve is the direct image of its inverse image on the stack of semistable
bundles. -/
theorem isDirectImage_of_isInvertible {n L : Type} [Fintype n] [DecidableEq n] [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
    {φ : L →ₗ[ℂ] Matrix n n ℂ}
    (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
    {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {A : Type} [CommRing A]
    [HopfAlgebra ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι)
    {β : LinearMap.BilinForm ℂ (PointDerivation ℂ A)} {ℒ : StackModule
      (Bun.toBase (C := X) (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))}
    (hℒ : Bun.IsBasicLineBundle X β ℒ)
    {M : Cocone (ObjectProperty.ι (Bun.IsSemistable (C := X) (H := A)) ⋙ Bun.toBase)}
    (hM : IsModuliSpace M) {N : M.pt.left.Modules} [N.IsQuasicoherent] (hN : N.IsInvertible)
    {D : StackModule (ObjectProperty.ι (Bun.IsSemistable (C := X) (H := A)) ⋙ Bun.toBase)}
    (i : ofQuasicoherent M.ι.app M.w N ≅ D) : IsDirectImage i.hom := by
  obtain ⟨_, _, hred, C, hline, -, V, m, hV, -⟩ :=
    exists_isIrreducible_of_isBasicLineBundle hG hι hℒ
  exact isDirectImage_of_isModuliSpace hred hline hV (Bun.isSemistable_eq_hasSemistableAdjoint hred X)
    hM hN i

end KTheory.ConjugationTwisting
