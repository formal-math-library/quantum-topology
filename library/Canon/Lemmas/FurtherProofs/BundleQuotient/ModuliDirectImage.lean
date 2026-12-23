/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.DirectImageCoherent
import Canon.Lemmas.FurtherProofs.BundleQuotient.ModuliSections

/-!
# Direct images on the moduli space of semistable bundles

Every moduli space of semistable bundles is glued from the quotients of an atlas of the stack, so
the direct images of line bundles to it are coherent.

## Main results

* `BundleQuotient.exists_quotient_of_isModuliSpace`
* `BundleQuotient.coherent_of_isModuliSpace`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands HopfAlgebra Polynomial
open RightComodule StatementNotions
open AlgebraicGeometry.Scheme.Modules (coherent)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)

namespace BundleQuotient

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (.of ℂ))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} (hG : IsReductive ℂ H)
  (hline : ∀ T T' : TwoChartTorsor H C.toTwoChartCurve ℂ,
    ∃ F : TwoChartTorsor H C.toTwoChartCurve ℂ[X],
      Nonempty (TwoChartTorsor.Hom (aeval (0 : ℂ)) F T) ∧
        Nonempty (TwoChartTorsor.Hom (aeval (1 : ℂ)) F T'))
  {V : BlockRepresentation ℂ H} (hV : V.IsIrreducible)

include hG hline hV

/-- **Every moduli space of semistable bundles is a quotient of an atlas** by a linearly reductive
group. -/
theorem exists_quotient_of_isModuliSpace {c : Cocone (ObjectProperty.ι
      (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙ Bun.toBase)} (hc : IsModuliSpace c) :
    ∃ (K : Type) (_ : CommRing K) (_ : HopfAlgebra ℂ K) (ν : K →ₗ[ℂ] ℂ) (ι : Type) (_ : Finite ι)
      (A : QuotientCharts K (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙
        Bun.toBase) ι) (Q : A.Quotient), IsNormalizedIntegral ν ∧ A.IsAtlas ∧
          (∀ i, Algebra.FiniteType ℂ (A.B i)) ∧ (⟨Q.pt, Q.q⟩ : Cocone _) = c := by
  have : Algebra.Smooth ℂ H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨T, M, hM⟩ := exists_model_hasSemistableAdjoint H C hG
  obtain ⟨D, rfl, -, hD⟩ := exists_detectsSemistable C hG hV 0
  obtain ⟨l, w, h⟩ := (hD.2 T M).1 hM
  obtain ⟨K, _, _, g, ν, ι, hι, l, A, Q, -, hν, -, -, hA, hatlas, -, hfp, hQ, -⟩ :=
    D.exists_quotient hD hμ hline h
  obtain ⟨Q', hQ'⟩ :=
    Q.exists_eq_of_isColimit hQ.nonempty_isColimit.some hc.nonempty_isColimit.some
  exact ⟨K, _, _, ν, ι, hι, A, Q', hν, hatlas, fun j ↦ have := (hfp j).1; inferInstance, hQ'⟩

/-- **Direct images of line bundles to the moduli space of semistable bundles are coherent.** -/
theorem coherent_of_isModuliSpace
    {P : ObjectProperty (Bun X ((Spec (.of H)).asOver (Spec (.of ℂ))))}
    (hP : P = Bun.HasSemistableAdjoint) {c : Cocone (P.ι ⋙ Bun.toBase)} (hc : IsModuliSpace c)
    {N : c.pt.left.Modules} [N.IsQuasicoherent] {L : StackModule (P.ι ⋙ Bun.toBase)}
    (hL : L.IsLineBundle) {φ : StackModule.ofQuasicoherent c.ι.app c.w N ⟶ L}
    (hφ : StackModule.IsDirectImage φ) : coherent N := by
  subst hP
  obtain ⟨K, _, _, ν, ι, _, A, Q, hν, hA, _, rfl⟩ :=
    exists_quotient_of_isModuliSpace hG hline hV hc
  exact Q.coherent_of_isLineBundle hA hν hL hφ

end BundleQuotient
