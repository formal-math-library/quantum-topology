/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ModelMaps
import Canon.Lemmas.Bordism.TwoDim.ComplexCurves
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.TopologicalGenus
import Canon.Lemmas.KTheory.ConformalBlocksModuli
import Canon.Lemmas.FurtherNotions.ModuliPicard.Proofs.Projective
import Canon.Lemmas.FurtherProofs.BundleQuotient.Proofs.TorusFamily
import Canon.Lemmas.FurtherProofs.BundleQuotient.ProperModuli
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.ProjectiveModuli

/-!
# The moduli space of semistable bundles is projective

The moduli space of semistable bundles under the complexification of a simply connected simple
compact group is projective, for every smooth projective curve.

## Main results

* `KTheory.ConjugationTwisting.isProjectiveOverComplex_of_isModuliSpace`
-/

noncomputable section

open AlgebraicGeometry BundleQuotient CategoryTheory ClassicalLanglands HopfAlgebra
open LieAlgebra.IsKilling Limits Module Polynomial FurtherProofs FurtherProofs.VerlindeRow
open SatakeTheory.MainEquivalence StackVerlinde.Bridge StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)

namespace KTheory.ConjugationTwisting

variable {n L : Type} [Fintype n] [DecidableEq n] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsSimple ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
  (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
  {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {A : Type} [CommRing A]
  [HopfAlgebra ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι)
  {M : Cocone (ObjectProperty.ι (Bun.IsSemistable (C := X) (H := A)) ⋙ Bun.toBase)}
  (hM : IsModuliSpace M)

include hG hι hM

/-- **The moduli space of semistable bundles is projective.** -/
theorem isProjectiveOverComplex_of_isModuliSpace : IsProjectiveOverComplex M.pt.hom := by
  have := hG.compactSpace
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  obtain ⟨g, hX⟩ := BordismB.exists_isOfType_analyticPoints X
  obtain hg | hg := le_or_gt 2 g
  · exact UnitaryBundles.isProjectiveOverComplex_of_isModuliSpace hι hg hX hM
  have : FiniteDimensional ℂ L := Module.Finite.of_injective φ hG.injective
  have := finiteType_of_isComplexification hι
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType ℂ A›
  obtain ⟨H, _, _, b, r, C, e, he, hint⟩ := exists_isFactorDecomposition_unit G L φ hG
  obtain ⟨_, η, D, hD, -⟩ := CompactFactors.exists_cellDatum_of_base hG (ContinuousMulEquiv.refl G)
    hι b ((Equiv.uniqueSigma fun _ : Unit => Fin r).symm.trans e) hint
  have : LieAlgebra.IsKilling ℂ (PointDerivation ℂ A) := LieAlgebra.isKilling_of_equiv η
  have hred : IsReductive ℂ A := isReductive_of_isKilling
  obtain ⟨V, -, hV, -⟩ := UnitaryBundles.exists_isIrreducible hι
    (ρ := (numberedMatrix G).codRestrict _ numberedMatrix_mem)
    (continuous_numberedMatrix.subtype_mk _)
    (fun _ _ h => numberedMatrix_injective (congrArg Subtype.val h))
  obtain ⟨x, t, ht⟩ := exists_isUniformizerAt X
  obtain ⟨C, d, -⟩ := exists_twoChartCover_disc ht
  have hline := D.exists_family_line d hD
  have hs := Bun.isSemistable_eq_hasSemistableAdjoint hred X
  have : IsProper M.pt.hom := by
    obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
    · exact isProper_of_isModuliSpace_of_rational hred hline hV hs hM (C.exists_add_eq_of_isOfType hX)
    · obtain ⟨y, hy, _, _, W, hW, h⟩ := exists_torusFamily D hred (curveGenus_eq_of_isOfType hX)
      exact isProper_of_isModuliSpace hred hline hV hs hM (hs ▸ hy) hW h
  have := SchemePoints.compactSpace_analyticPoints (X := M.pt)
  exact BundleQuotient.isProjectiveOverComplex_of_isModuliSpace hred hline hV hs hM

end KTheory.ConjugationTwisting

end
