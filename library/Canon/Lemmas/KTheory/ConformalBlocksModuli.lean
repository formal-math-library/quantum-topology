/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.BasicLineBundle.DeterminantRoot
import Canon.Lemmas.KTheory.ConformalBlocks
import Canon.Lemmas.FurtherProofs.BundleQuotient.ModuliSections

/-!
# Conformal blocks on the moduli space of bundles

Sections of a power of the basic line bundle over the semistable bundles on a curve extend to all
bundles.  So the conformal blocks are also the sections of a line bundle on the moduli space of
semistable bundles.

## Main results

* `KTheory.ConjugationTwisting.finrank_moduliSpace_eq_conformalBlockDim`
-/

noncomputable section

open AlgebraicGeometry BundleQuotient CategoryTheory ClassicalLanglands HopfAlgebra
open LieAlgebra.IsKilling Limits Module FurtherProofs FurtherProofs.VerlindeRow
open StackVerlinde.Bridge StatementNotions

namespace KTheory.ConjugationTwisting

variable {n L : Type} [Fintype n] [DecidableEq n] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsSimple ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
  (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
  {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {A : Type} [CommRing A]
  [HopfAlgebra ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι)
  {β : LinearMap.BilinForm ℂ (PointDerivation ℂ A)} {ℒ : StackModule
    (Bun.toBase (C := X) (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))}
  (hℒ : Bun.IsBasicLineBundle X β ℒ)
  {𝓜 : Cocone (ObjectProperty.ι (Bun.IsSemistable (C := X) (H := A)) ⋙ Bun.toBase)}
  (h𝓜 : IsModuliSpace 𝓜) [IsProper 𝓜.pt.hom] {N : 𝓜.pt.left.Modules} (hN : N.IsInvertible)

include hG hι hℒ h𝓜 hN

/-- The sections on the moduli space are those over the stack of all bundles. -/
theorem identifiesSections_moduliSpace (h : ℕ) (i : StackModule.ofScheme 𝓜.ι.app 𝓜.w N ≅
      (ℒ.tensorPow h).pullback (ObjectProperty.ι Bun.IsSemistable)) :
    (ℒ.tensorPow h).IdentifiesSections (ObjectProperty.ι Bun.IsSemistable) 𝓜.ι.app 𝓜.w N i := by
  have := hG.compactSpace
  have : FiniteDimensional ℂ L := Module.Finite.of_injective φ hG.injective
  have := finiteType_of_isComplexification hι
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType ℂ A›
  obtain ⟨H, _, _, b, r, C, e, he, hint⟩ := exists_isFactorDecomposition_unit G L φ hG
  obtain ⟨_, η, D, hD, -⟩ := CompactFactors.exists_cellDatum_of_base hG (ContinuousMulEquiv.refl G)
    hι b ((Equiv.uniqueSigma fun _ : Unit => Fin r).symm.trans e) hint
  have : LieAlgebra.IsKilling ℂ (PointDerivation ℂ A) := LieAlgebra.isKilling_of_equiv η
  have hred : IsReductive ℂ A := isReductive_of_isKilling
  obtain ⟨T, hT⟩ := hℒ.2.1
  obtain ⟨V, m, hm, hV, hVβ⟩ := exists_isIrreducible_of_isSimple
    (ρ := (numberedMatrix G).codRestrict _ numberedMatrix_mem)
    (continuous_numberedMatrix.subtype_mk _)
    (fun _ _ h => numberedMatrix_injective (congrArg Subtype.val h)) hι η
    (FurtherNotions.isLongRootNormalized_comap η (fun _ _ => rfl) hT)
  obtain ⟨x, t, ht⟩ := exists_isUniformizerAt X
  obtain ⟨_, d, -⟩ := exists_twoChartCover_disc ht
  obtain ⟨-, I, y, hy, -⟩ := D.isCoveredByAffineSpaces hred hD d
  have := SchemePoints.compactSpace_analyticPoints (X := 𝓜.pt)
  exact identifiesSections_of_isDeterminantRoot hred (D.exists_family_line d hD) hV hy
    (Supplements.isDeterminantRoot_of_isBasicLineBundle hℒ) hm hVβ
    (Bun.isSemistable_eq_hasSemistableAdjoint hred X) h𝓜 hN h i

/-- **The conformal blocks are the sections over the moduli space** `𝓜` of semistable bundles, which
is projective.  If the inverse image of the line bundle `N` on `𝓜` is `O(h)` on the families of
semistable bundles, then `H⁰(𝓜, N)` has the dimension `conformalBlockDim hG X h`. -/
theorem finrank_moduliSpace_eq_conformalBlockDim {h : ℕ}
    (i : StackModule.ofScheme 𝓜.ι.app 𝓜.w N ≅
      (ℒ.tensorPow h).pullback (ObjectProperty.ι Bun.IsSemistable)) :
    @Module.Finite Γ(Spec (CommRingCat.of ℂ), ⊤) Γ(N, ⊤) _ _
        (Module.compHom Γ(N, ⊤) 𝓜.pt.hom.appTop.hom) ∧
      @finrank Γ(Spec (CommRingCat.of ℂ), ⊤) Γ(N, ⊤) _ _
        (Module.compHom Γ(N, ⊤) 𝓜.pt.hom.appTop.hom) = conformalBlockDim hG X h := by
  let _ := Module.compHom Γ(N, ⊤) 𝓜.pt.hom.appTop.hom
  have := hG.compactSpace
  have : FiniteDimensional ℂ L := Module.Finite.of_injective φ hG.injective
  obtain ⟨g, hg⟩ := StableMappingClass.Moduli.exists_isOfType
    (CurveField.Complex.Surface (RationalFunctions X))
  have hX : Surface.IsOfType (analyticPoints X) g 0 0 := hg.of_homeomorph (surfaceHomeo X)
  obtain ⟨H, _, _, b, r, C, e, he, hint⟩ := exists_isFactorDecomposition_unit G L φ hG
  obtain ⟨h₁, h₂⟩ := (finrank_sections_of_isBasicLineBundle hG he hint hX X ⟨Homeomorph.refl _⟩
    hι).2 β ℒ hℒ h
  have := hN.isQuasicoherent
  obtain ⟨f, hf, -⟩ := (StackModule.identifiesSections_iff_identifiesQuasicoherent.1
    (identifiesSections_moduliSpace hG hι hℒ h𝓜 hN h i)).exists_addEquiv
  let f' : Γ(N, ⊤) ≃ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] (ℒ.tensorPow h).sections :=
    { f with map_smul' := hf }
  exact ⟨.equiv f'.symm, f'.finrank_eq.trans (Nat.cast_injective
    (h₂.trans (conformalBlockDim_eq_number hG he hint hX h).symm))⟩

end KTheory.ConjugationTwisting

end
