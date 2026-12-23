/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.DeterminantRoot
import Canon.Lemmas.FurtherProofs.BundleQuotient.Extension
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameDual
import Canon.Lemmas.FurtherProofs.BundleQuotient.InverseBasis
import Canon.Lemmas.FurtherProofs.BundleQuotient.LargeTwists
import Canon.Lemmas.FurtherProofs.BundleQuotient.Moduli
import Canon.Lemmas.FurtherProofs.BundleQuotient.TwistFormula
import Canon.Lemmas.FurtherProofs.BundleQuotient.TwistModule
import Canon.Lemmas.FurtherProofs.BundleQuotient.ValuativeSections

/-!
# Sections of roots of determinant bundles over valuation rings

Over the semistable families of bundles on a curve, take a section of a power of a root of
determinant bundles. If the moduli space is proper, the section extends over valuation rings from
the generic member.

## Main results

* `BundleQuotient.extendsOverValuationRings`
-/

noncomputable section

universe u

open CategoryTheory Limits CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands Polynomial
open RightComodule StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)

namespace BundleQuotient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **Sections of the powers of a root of determinant bundles extend over valuation rings.** -/
theorem extendsOverValuationRings {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (hline : ∀ T T' : TwoChartTorsor H C.toTwoChartCurve k,
      ∃ F : TwoChartTorsor H C.toTwoChartCurve k[X],
        Nonempty (TwoChartTorsor.Hom (aeval (0 : k)) F T) ∧
          Nonempty (TwoChartTorsor.Hom (aeval (1 : k)) F T'))
    {V : BlockRepresentation k H} (hV : (Matrix.of V.c).det = 1)
    (hset : ∀ m₀ : ℤ, ∃ D : Setting C.toTwoChartCurve H, D.toBlockRepresentation = V ∧ m₀ ≤ D.m ∧
      D.DetectsSemistable)
    {T₀ : TwoChartTorsor H C.toTwoChartCurve k} (M₀ : Model T₀)
    (h₀ : M₀.E.HasSemistableAdjoint (snd X ((Spec (.of k)).asOver (Spec (.of k)))).left)
    {β : LinearMap.BilinForm k (HopfAlgebra.PointDerivation k H)}
    {L : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}
    (hL : FurtherNotions.IsDeterminantRoot X β L) {m : ℕ} (hm : 0 < m)
    (htr : (FDComod.ofMatrix V.c V.isComatrix).traceForm = m • β)
    {c : Cocone (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙ Bun.toBase)}
    (hc : IsModuliSpace c) [UniversallyClosed c.pt.hom] [QuasiCompact c.pt.hom] (n : ℕ)
    {s : ∀ z, Γ(((L.tensorPow n).pullback
      (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)))).obj z, ⊤)}
    (hs : s ∈ ((L.tensorPow n).pullback (ObjectProperty.ι Bun.HasSemistableAdjoint)).sections) :
    ExtendsOverValuationRings C s := by
  intro O K _ _ _ _ _ _ _ _ _ T M T' M' h hM'
  -- with enough poles the family has a frame
  obtain ⟨m₀, hm₀⟩ := exists_forall_isFrame hV T
  obtain ⟨D, rfl, hDm, hD⟩ := hset m₀
  obtain ⟨hT, v, hv⟩ := hm₀ D rfl hDm
  obtain ⟨l₀, w₀, hw₀⟩ := (hD.2 T₀ M₀).1 h₀
  obtain ⟨L', _, _, g, ν, ι, _, l, A, Q, -, -, -, -, hA, hA', -, -, hQ, -⟩ :=
    D.exists_quotient hD hμ hline hw₀
  -- the quotient is the given moduli space, so it is proper
  let e : c.pt ≅ Q.pt :=
    hc.nonempty_isColimit.some.coconePointUniqueUpToIso hQ.nonempty_isColimit.some
  have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
  have : UniversallyClosed Q.pt.hom := Over.w e.inv ▸ inferInstance
  have : QuasiCompact Q.pt.hom := Over.w e.inv ▸ inferInstance
  obtain ⟨b, hb, hb'⟩ := D.exists_basis_ofMatrix hV
  obtain ⟨N', t₀, t₁, hN', h₀, h₁, ht⟩ := exists_twistModule C D.m
  have hG := hL.1.tensorPow m
  obtain ⟨F⟩ := Setting.nonempty_frameGenerators b hb h₀ h₁ ht hG
    (nonempty_iso_detCohomologyModule hN' _ b hb' hG (hL.2 _ m htr))
  have hi : Nonempty ((L.tensorPow n).tensorPow (2 * D.r * m) ≅
      ((L.tensorPow m).tensorPow (2 * D.r)).tensorPow n) := by
    refine (((hL.1.tensorPow n).tensorPow _).class_eq_iff ((hG.tensorPow _).tensorPow n)).1 ?_
    rw [(hL.1.tensorPow n).class_tensorPow, (hG.tensorPow _).class_tensorPow, hG.class_tensorPow,
      hL.1.class_tensorPow, hL.1.class_tensorPow, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  exact hA.exists_restrictSection_eq hD hA' (Q := Q) hG F (hL.1.tensorPow n)
    (Nat.mul_pos (Nat.mul_pos two_pos D.r_pos) hm) hi M
    (TwoChartTorsor.surjective_cech_mono hT (sub_le_self _ zero_le_one)) hv M' h hM' hs

end BundleQuotient

end
