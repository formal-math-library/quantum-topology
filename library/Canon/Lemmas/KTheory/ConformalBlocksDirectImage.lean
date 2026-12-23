/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.StackLineBundle.DirectImageSections
import Canon.Lemmas.KTheory.ConformalBlocksModuli
import Canon.Lemmas.FurtherProofs.BundleQuotient.DirectImageExists

/-!
# Conformal blocks as sections of a direct image

The powers `O(h)` of the basic line bundle on the stack of semistable bundles have direct images
on the moduli space, also when they do not come from line bundles there.  The global sections of the
direct image of `O(h)` are the conformal blocks of level `h`.

## Main results

* `KTheory.ConjugationTwisting.exists_isDirectImage`
* `KTheory.ConjugationTwisting.coherent_of_isDirectImage`
* `KTheory.ConjugationTwisting.finrank_directImage_eq_conformalBlockDim`
-/

noncomputable section

open AlgebraicGeometry BundleQuotient CategoryTheory ClassicalLanglands HopfAlgebra
open LieAlgebra.IsKilling Limits Module Polynomial FurtherProofs FurtherProofs.VerlindeRow
open StackVerlinde.Bridge StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)

namespace KTheory.ConjugationTwisting

variable {n L : Type} [Fintype n] [DecidableEq n] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsSimple ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
  (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
  {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {A : Type} [CommRing A]
  [HopfAlgebra ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι)
  {β : LinearMap.BilinForm ℂ (PointDerivation ℂ A)} {ℒ : StackModule
    (Bun.toBase (C := X) (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))}
  (hℒ : Bun.IsBasicLineBundle X β ℒ)

include hG hι hℒ

/-- The complexification of a simply connected simple compact group is a reductive group, any two of
its bundles on a curve lie in a family over the line, and it has an irreducible representation whose
trace form is a multiple of the form of the basic line bundle. -/
theorem exists_isIrreducible_of_isBasicLineBundle : Algebra.FinitePresentation ℂ A ∧
    ConnectedSpace (PrimeSpectrum A) ∧ IsReductive ℂ A ∧ ∃ C : TwoChartCover X.hom,
      (∀ T T' : TwoChartTorsor A C.toTwoChartCurve ℂ,
        ∃ F : TwoChartTorsor A C.toTwoChartCurve ℂ[X],
          Nonempty (TwoChartTorsor.Hom (aeval (0 : ℂ)) F T) ∧
            Nonempty (TwoChartTorsor.Hom (aeval (1 : ℂ)) F T')) ∧
      (∃ (I : Type) (y : I → Bun X ((Spec (.of A)).asOver (Spec (.of ℂ)))),
        IsSmoothCover Bun.toBase y) ∧
      ∃ (V : BlockRepresentation ℂ A) (m : ℕ), V.IsIrreducible ∧ 0 < m ∧
        (FDComod.ofMatrix V.c V.isComatrix).traceForm = m • β := by
  have := hG.compactSpace
  have : FiniteDimensional ℂ L := Module.Finite.of_injective φ hG.injective
  have := finiteType_of_isComplexification hι
  have hfp := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType ℂ A›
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
  exact ⟨hfp, inferInstance, hred, _, D.exists_family_line d hD, ⟨I, y, hy⟩, V, m, hV, hm, hVβ⟩

variable {𝓜 : Cocone (ObjectProperty.ι (Bun.IsSemistable (C := X) (H := A)) ⋙ Bun.toBase)}
  (h𝓜 : IsModuliSpace 𝓜)

include h𝓜

/-- **The powers of the basic line bundle have direct images** on the moduli space. -/
theorem exists_isDirectImage (h : ℕ) : ∃ (N : 𝓜.pt.left.Modules) (_ : N.IsQuasicoherent)
    (c : StackModule.ofQuasicoherent 𝓜.ι.app 𝓜.w N ⟶
      (ℒ.tensorPow h).pullback (ObjectProperty.ι Bun.IsSemistable)),
    StackModule.IsDirectImage c := by
  obtain ⟨_, _, hred, C, hline, -, V, m, hV, -⟩ :=
    exists_isIrreducible_of_isBasicLineBundle hG hι hℒ
  have hL := (Supplements.isDeterminantRoot_of_isBasicLineBundle hℒ).1.tensorPow h
  exact exists_isDirectImage_of_isModuliSpace hred hline hV
    (Bun.isSemistable_eq_hasSemistableAdjoint hred X) h𝓜 (hL.pullback_coherent _)

/-- **The direct images of the powers of the basic line bundle are coherent.** -/
theorem coherent_of_isDirectImage {N : 𝓜.pt.left.Modules} [N.IsQuasicoherent] (h : ℕ)
    {c : StackModule.ofQuasicoherent 𝓜.ι.app 𝓜.w N ⟶
      (ℒ.tensorPow h).pullback (ObjectProperty.ι Bun.IsSemistable)}
    (hc : StackModule.IsDirectImage c) : Scheme.Modules.coherent N := by
  obtain ⟨_, _, hred, C, hline, -, V, m, hV, -⟩ :=
    exists_isIrreducible_of_isBasicLineBundle hG hι hℒ
  have hL := (Supplements.isDeterminantRoot_of_isBasicLineBundle hℒ).1.tensorPow h
  exact coherent_of_isModuliSpace hred hline hV (Bun.isSemistable_eq_hasSemistableAdjoint hred X)
    h𝓜 (hL.pullback_coherent _) hc

variable [IsProper 𝓜.pt.hom]

/-- Sections of the powers of the basic line bundle over the semistable bundles extend uniquely to
all bundles. -/
theorem existsUnique_extension_of_isModuliSpace (h : ℕ)
    {s : ∀ z, Γ(((ℒ.tensorPow h).pullback
      (ObjectProperty.ι (Bun.IsSemistable (C := X) (H := A)))).obj z, ⊤)}
    (hs : s ∈ ((ℒ.tensorPow h).pullback (ObjectProperty.ι Bun.IsSemistable)).sections) :
    ∃! τ, τ ∈ (ℒ.tensorPow h).sections ∧
      ∀ z, τ ((ObjectProperty.ι Bun.IsSemistable).obj z) = s z := by
  obtain ⟨_, _, hred, C, hline, ⟨I, y, hy⟩, V, m, hV, hm, hVβ⟩ :=
    exists_isIrreducible_of_isBasicLineBundle hG hι hℒ
  obtain ⟨T, M, hM⟩ := exists_model_hasSemistableAdjoint A C hred
  have key {P : ObjectProperty (Bun X ((Spec (.of A)).asOver (Spec (.of ℂ))))}
      (hP : P = Bun.HasSemistableAdjoint) {c : Cocone (P.ι ⋙ Bun.toBase)} (hc : IsModuliSpace c)
      [IsProper c.pt.hom] {s : ∀ z, Γ(((ℒ.tensorPow h).pullback P.ι).obj z, ⊤)}
      (hs : s ∈ ((ℒ.tensorPow h).pullback P.ι).sections) :
      ∃! τ, τ ∈ (ℒ.tensorPow h).sections ∧ ∀ z, τ (P.ι.obj z) = s z := by
    subst hP
    exact existsUnique_extension_of_isDeterminantRoot hred hline hV M hM hy
      (Supplements.isDeterminantRoot_of_isBasicLineBundle hℒ) hm hVβ hc h hs
  exact key (Bun.isSemistable_eq_hasSemistableAdjoint hred X) h𝓜 hs

/-- **The conformal blocks are the sections over the moduli space** `𝓜` of semistable bundles, which
is projective, of the direct image of `O(h)`: they have the dimension `conformalBlockDim hG X h`. -/
theorem finrank_directImage_eq_conformalBlockDim {N : 𝓜.pt.left.Modules} [N.IsQuasicoherent] {h : ℕ}
    {c : StackModule.ofQuasicoherent 𝓜.ι.app 𝓜.w N ⟶
      (ℒ.tensorPow h).pullback (ObjectProperty.ι Bun.IsSemistable)}
    (hc : StackModule.IsDirectImage c) :
    letI := Module.compHom Γ(N, ⊤) 𝓜.pt.hom.appTop.hom
    Module.Finite Γ(Spec (CommRingCat.of ℂ), ⊤) Γ(N, ⊤) ∧
      finrank Γ(Spec (CommRingCat.of ℂ), ⊤) Γ(N, ⊤) = conformalBlockDim hG X h := by
  let _ := Module.compHom Γ(N, ⊤) 𝓜.pt.hom.appTop.hom
  have := hG.compactSpace
  have : FiniteDimensional ℂ L := Module.Finite.of_injective φ hG.injective
  obtain ⟨g, hg⟩ := StableMappingClass.Moduli.exists_isOfType
    (CurveField.Complex.Surface (RationalFunctions X))
  have hX : Surface.IsOfType (analyticPoints X) g 0 0 := hg.of_homeomorph (surfaceHomeo X)
  obtain ⟨H, _, _, b, r, C, e, he, hint⟩ := exists_isFactorDecomposition_unit G L φ hG
  obtain ⟨h₁, h₂⟩ := (finrank_sections_of_isBasicLineBundle hG he hint hX X ⟨Homeomorph.refl _⟩
    hι).2 β ℒ hℒ h
  obtain ⟨e₁⟩ := hc.nonempty_linearEquiv
  obtain ⟨e₂⟩ := StackModule.nonempty_linearEquiv_pullback fun _ hs ↦
    existsUnique_extension_of_isModuliSpace hG hι hℒ h𝓜 h hs
  let f := e₁.trans e₂.symm
  exact ⟨.equiv f.symm, f.finrank_eq.trans (Nat.cast_injective
    (h₂.trans (conformalBlockDim_eq_number hG he hint hX h).symm))⟩

end KTheory.ConjugationTwisting

end
