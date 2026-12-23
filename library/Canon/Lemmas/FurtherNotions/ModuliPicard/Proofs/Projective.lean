/-
The moduli space of semistable bundles is projective.
-/
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.Proofs.Sections
import Canon.Lemmas.FurtherProofs.BundleQuotient.Projective

/-!
# The moduli space of semistable bundles is projective

The moduli space of semistable bundles is glued from finitely many quotients. So it is projective if
its complex points are compact.

## Main results

* `BundleQuotient.isProjectiveOverComplex_of_isModuliSpace`
* `ComplementaryLemmas.SemistableModuli.isProjectiveOverComplex`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry BundleQuotient ClassicalLanglands HopfAlgebra
open Polynomial StatementNotions
open AlgebraicGeometry.Scheme (SemistableModuli)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)

/-- **The moduli space of semistable bundles is projective** if its points are compact. -/
theorem BundleQuotient.isProjectiveOverComplex_of_isModuliSpace {H : Type} [CommRing H]
    [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Over (Spec (.of ℂ))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
    (hG : IsReductive ℂ H) (hline : ∀ T T' : TwoChartTorsor H C.toTwoChartCurve ℂ,
      ∃ F : TwoChartTorsor H C.toTwoChartCurve ℂ[X],
        Nonempty (TwoChartTorsor.Hom (aeval (0 : ℂ)) F T) ∧
          Nonempty (TwoChartTorsor.Hom (aeval (1 : ℂ)) F T'))
    {V : BlockRepresentation ℂ H} (hV : V.IsIrreducible)
    {P : ObjectProperty (Bun X ((Spec (.of H)).asOver (Spec (.of ℂ))))}
    (hP : P = Bun.HasSemistableAdjoint) {c : Cocone (P.ι ⋙ Bun.toBase)} (hc : IsModuliSpace c)
    [CompactSpace (analyticPoints c.pt)] : IsProjectiveOverComplex c.pt.hom := by
  subst hP
  have : Algebra.Smooth ℂ H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨T, M, hM⟩ := exists_model_hasSemistableAdjoint H C hG
  obtain ⟨D, rfl, -, hD⟩ := exists_detectsSemistable C hG hV 0
  obtain ⟨l, w, h⟩ := (hD.2 T M).1 hM
  obtain ⟨L, _, _, g, ν, ι, _, l, A, Q, -, hν, -, -, -, hA, -, hfp, hQ, -⟩ :=
    D.exists_quotient hD hμ hline h
  obtain ⟨Q', rfl⟩ := Q.exists_eq_of_isColimit hQ.nonempty_isColimit.some hc.nonempty_isColimit.some
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint H X
  have (j : ι) : Algebra.FiniteType ℂ (A.B j) := have := (hfp j).1; inferInstance
  exact Q'.isProjectiveOverComplex hA hν

namespace ComplementaryLemmas.SemistableModuli

open FurtherNotions.SemistableBundles StackVerlinde.Bridge

/-- **The moduli space of semistable bundles with trivial determinant is projective** if its points
are compact. -/
theorem isProjectiveOverComplex {X : Over (Spec (.of ℂ))} [IsSmoothProjectiveCurve X.hom] {N : ℕ}
    (S : SemistableModuli X N) (hN : N ≠ 0) [CompactSpace (analyticPoints S.space.pt)] :
    IsProjectiveOverComplex S.space.pt.hom := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hG := isReductive n
  have := isDomain_functions n
  have : LieAlgebra.IsKilling ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ (n + 1))) :=
    ComplexAlgebraicGroup.SpecialLinearLie.isKilling
  have : Algebra.FinitePresentation ℂ (SpecialLinearFunctions ℂ (n + 1)) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨ι, Y, _, _, D, hD⟩ := exists_cellDatum_specialLinear n
  obtain ⟨x, t, ht⟩ := exists_isUniformizerAt X
  obtain ⟨C, E, -⟩ := exists_twoChartCover_disc ht
  exact isProjectiveOverComplex_of_isModuliSpace hG
    (D.exists_family_line E hD) (isIrreducible_blocks n)
    (Bun.isSemistable_eq_hasSemistableAdjoint hG X) S.isModuliSpace

end ComplementaryLemmas.SemistableModuli

end
