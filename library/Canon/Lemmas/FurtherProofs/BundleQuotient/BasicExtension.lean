/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.FurtherProofs.BundleQuotient.ChartPoints
import Canon.Lemmas.FurtherProofs.BundleQuotient.ExtendedSections
import Canon.Lemmas.FurtherProofs.BundleQuotient.MarkedPoints
import Canon.Lemmas.FurtherProofs.BundleQuotient.ValuativeExtension
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Detects

/-!
# Sections of the powers of a root of determinant bundles

Sections over the semistable families of bundles on a curve come from sections over all families.

## Main results

* `BundleQuotient.exists_detectsSemistable`
* `BundleQuotient.existsUnique_extension_of_isDeterminantRoot`
-/

noncomputable section

universe u

open CategoryTheory Limits CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands Polynomial
open HopfAlgebra RightComodule StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)

namespace BundleQuotient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- An irreducible representation has settings with large twists that detect semistable bundles. -/
theorem exists_detectsSemistable (hG : IsReductive k H) {V : BlockRepresentation k H}
    (hV : V.IsIrreducible) (m₀ : ℤ) : ∃ D : Setting C.toTwoChartCurve H,
      D.toBlockRepresentation = V ∧ m₀ ≤ D.m ∧ D.DetectsSemistable := by
  have := C.infinite_point
  obtain ⟨D, rfl, -, hm, he, hr⟩ := exists_setting C.toTwoChartCurve V Set.infinite_univ
    (max m₀.toNat (Module.finrank k (C.toTwoChartCurve.A ⧸
      LinearMap.range (C.toTwoChartCurve.twistedDifference (-1))) + 1))
    fun _ e ↦ (V.n * e) ^ 3 + V.n * (2 * e)
  exact ⟨D, rfl, by omega, D.detectsSemistable hG hV (by omega) hr⟩

variable {C}

/-- **Sections of the powers of a root of determinant bundles** over the semistable families come
from sections over all families. -/
theorem existsUnique_extension_of_isDeterminantRoot (hG : IsReductive k H)
    (hline : ∀ T T' : TwoChartTorsor H C.toTwoChartCurve k,
      ∃ F : TwoChartTorsor H C.toTwoChartCurve k[X],
        Nonempty (TwoChartTorsor.Hom (aeval (0 : k)) F T) ∧
          Nonempty (TwoChartTorsor.Hom (aeval (1 : k)) F T'))
    {V : BlockRepresentation k H} (hV : V.IsIrreducible)
    {T₀ : TwoChartTorsor H C.toTwoChartCurve k} (M₀ : Model T₀)
    (h₀ : M₀.E.HasSemistableAdjoint (snd X ((Spec (.of k)).asOver (Spec (.of k)))).left)
    {I : Type u} {x : I → Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hx : IsSmoothCover Bun.toBase x) {β : LinearMap.BilinForm k (PointDerivation k H)}
    {L : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}
    (hL : FurtherNotions.IsDeterminantRoot X β L) {m : ℕ} (hm : 0 < m)
    (htr : (FDComod.ofMatrix V.c V.isComatrix).traceForm = m • β)
    {c : Cocone (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙ Bun.toBase)}
    (hc : IsModuliSpace c) [UniversallyClosed c.pt.hom] [QuasiCompact c.pt.hom] (n : ℕ)
    {s : ∀ z, Γ(((L.tensorPow n).pullback
      (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)))).obj z, ⊤)}
    (hs : s ∈ ((L.tensorPow n).pullback (ObjectProperty.ι Bun.HasSemistableAdjoint)).sections) :
    ∃! τ, τ ∈ (L.tensorPow n).sections ∧
      ∀ z, τ ((ObjectProperty.ι Bun.HasSemistableAdjoint).obj z) = s z := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  have hset := exists_detectsSemistable C hG hV
  obtain ⟨D, rfl, -, hD⟩ := hset 0
  obtain ⟨l₀, w₀, hw₀⟩ := (hD.2 T₀ M₀).1 h₀
  exact existsUnique_extension hD hline hw₀ hx (hL.1.tensorPow n) hs
    (extendsOverValuationRings hμ hline hV.det_of hset M₀ h₀ hL hm htr hc n hs)

end BundleQuotient

end
