/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.RationalCurve
import Canon.Lemmas.FurtherProofs.BundleQuotient.AmpleGenerator
import Canon.Lemmas.FurtherProofs.BundleQuotient.DominantFamily

/-!
# Proper moduli spaces of semistable bundles

The moduli space of semistable bundles on a curve is proper if the curve has a family of semistable
bundles over a proper variety that contains all first-order deformations of its general members.  On
a rational curve the trivial bundle is such a family.

## Main results

* `BundleQuotient.isProper_of_isModuliSpace`
* `BundleQuotient.isProper_of_isModuliSpace_of_rational`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands HopfAlgebra Polynomial StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

namespace BundleQuotient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  (hG : IsReductive k H)
  (hline : ∀ T T' : TwoChartTorsor H C.toTwoChartCurve k,
    ∃ F : TwoChartTorsor H C.toTwoChartCurve k[X],
      Nonempty (TwoChartTorsor.Hom (aeval (0 : k)) F T) ∧
        Nonempty (TwoChartTorsor.Hom (aeval (1 : k)) F T'))
  {V : BlockRepresentation k H} (hV : V.IsIrreducible)
  {P : ObjectProperty (Bun X ((Spec (.of H)).asOver (Spec (.of k))))}
  (hP : P = Bun.HasSemistableAdjoint) {c : Cocone (P.ι ⋙ Bun.toBase)} (hc : IsModuliSpace c)

include hG hline hV hP hc

/-- **The moduli space of semistable bundles is proper** if there is a proper family of semistable
bundles to which every bundle over the dual numbers maps whose closed fibre is a general member. -/
theorem isProper_of_isModuliSpace {y : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} (hy : P y)
    [IsIntegral y.base.left] [IsProper y.base.hom] {W : y.base.left.Opens}
    (hW : (W : Set y.base.left).Nonempty)
    (h : ∀ {w z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
      (_ : w.base ≅ (Spec (.of k)).asOver (Spec (.of k)))
      (_ : z.base ≅ (Spec (.of (TrivSqZeroExt k k))).asOver (Spec (.of k))) (v : w ⟶ y),
      Set.range v.base.left ⊆ W → (w ⟶ z) → Nonempty (z ⟶ y)) : IsProper c.pt.hom := by
  subst hP
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨T, M, hM⟩ := exists_model_hasSemistableAdjoint H C hG
  obtain ⟨D, rfl, -, hD⟩ := exists_detectsSemistable C hG hV 0
  obtain ⟨l, w, h₀⟩ := (hD.2 T M).1 hM
  obtain ⟨K, _, _, g, ν, ι, _, l, A, Q, -, hν, _, _, -, hA, -, hB, hQ, -, -, -, _, -⟩ :=
    D.exists_quotient hD hμ hline h₀
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint H X
  have (i : ι) : IsDomain (A.B i) := (hB i).2.1
  have (i : ι) : Algebra.Smooth k (A.B i) := (hB i).2.2
  have (i : ι) : Algebra.FiniteType k (A.B i) := have := (hB i).1; inferInstance
  let π := ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙ Bun.toBase
  let y' : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H)) := ⟨y, hy⟩
  have : IsIntegral (π.obj y').left := ‹IsIntegral y.base.left›
  have : IsProper (π.obj y').hom := ‹IsProper y.base.hom›
  have := Q.isDominant_q_app hA (y := y') (W := W) hW fun e e' v hv l ↦
    (h e e' v.hom hv l.hom).map ObjectProperty.homMk
  have := Q.isProper_of_isDominant hA hν (y := y')
  let i : c.pt ≅ Q.pt :=
    hc.nonempty_isColimit.some.coconePointUniqueUpToIso hQ.nonempty_isColimit.some
  have : IsIso i.hom.left := ((Over.forget _).mapIso i).isIso_hom
  rw [← Over.w i.hom]
  infer_instance

/-- **On a rational curve the moduli space of semistable bundles is proper.** -/
theorem isProper_of_isModuliSpace_of_rational
    (hC : ∀ a, ∃ a₀ a₁, C.toTwoChartCurve.i₀ a₀ + C.toTwoChartCurve.i₁ a₁ = a) :
    IsProper c.pt.hom := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  let y := Bun.trivialPoint X ((Spec (.of H)).asOver (Spec (.of k)))
  have : IsIntegral y.base.left := inferInstanceAs (IsIntegral (Spec (.of k)))
  have : IsProper y.base.hom := inferInstanceAs (IsProper (𝟙 (Spec (.of k))))
  exact isProper_of_isModuliSpace hG hline hV hP hc (y := y)
    (hP ▸ Bun.hasSemistableAdjoint_trivialPoint hG X) (W := ⊤) ⟨IsLocalRing.closedPoint k, trivial⟩
    fun e e' v _ l ↦ Bun.nonempty_hom_trivialPoint hμ hC e e' v l

end BundleQuotient
