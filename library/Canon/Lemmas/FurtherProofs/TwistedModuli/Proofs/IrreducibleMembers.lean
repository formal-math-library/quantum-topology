/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.ModuliClasses

/-!
# Bundles in an irreducible class

The orbit of an irreducible flat bundle in a chart of the moduli space is the whole fibre over its
class.  So every semistable bundle in this class is isomorphic to the flat bundle.

## Main results

* `TwistedModuli.isFlatAt_of_app_eq`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands StatementNotions FlatConnection
open BundleQuotient LowDimensionalTopology.TwistedHodge QuantumRep.SUn Goldman UnitaryBundles RightComodule
open FurtherProofs.CompactFactors FurtherProofs.LaszloSection
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)
open CurveField.Complex StackVerlinde.Bridge
open HopfAlgebra (IsComplexification)
open scoped Manifold ContDiff MatrixGroups

namespace TwistedModuli

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve} {d : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {A : Type} [CommRing A] [HopfAlgebra ℂ A] [Algebra.FinitePresentation ℂ A]
  {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}

include E in
/-- **A semistable bundle in the class of an irreducible flat bundle** is isomorphic to it. -/
theorem isFlatAt_of_app_eq (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d)
    {y : Surface (RationalFunctions X)}
    (hy : ∀ x : Surface (RationalFunctions X), (closedPoint x : X.left) ∈ C.U₀ ↔ x ≠ y)
    (hι : IsComplexification ι) {n : ℕ} {w : G →* Matrix.specialUnitaryGroup (Fin n) ℂ}
    (hw : Continuous w) (hw' : Function.Injective w)
    {ss : ObjectProperty (Bun X ((Spec (.of A)).asOver (Spec (.of ℂ))))}
    (hss : ss = Bun.IsSemistable) {c : Cocone (ss.ι ⋙ Bun.toBase)} (hc : IsModuliSpace c)
    {φ : RelatorGroup g →* G} (hφ : φ ∈ centralLocus (RelatorGroup g) G)
    {T T' : TwoChartTorsor A C.toTwoChartCurve ℂ} {M : Model T} {M' : Model T'}
    (hT' : U.IsFlatAt ι φ T' (AlgHom.id ℂ ℂ)) {hM : ss M.obj} {hM' : ss M'.obj}
    (hMM' : (c.ι.app ⟨M.obj, hM⟩).left = (c.ι.app ⟨M'.obj, hM'⟩).left) :
    U.IsFlatAt ι φ T (AlgHom.id ℂ ℂ) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by simpa using ENat.LEInfty.out (m := 3))
  obtain ⟨_, hred⟩ := isReductive_of_isComplexification E hι
  rw [Bun.isSemistable_eq_hasSemistableAdjoint hred X] at hss
  subst hss
  have : Algebra.Smooth ℂ A := hred.1
  obtain ⟨μ, hμ⟩ := hι.exists_isNormalizedIntegral
  obtain ⟨D, ρ, f, hD, hsharp, hV, hρ, hρc, hρ', hf, hf'⟩ :=
    exists_setting_of_injective (E := E) hg hh hU hι hw hw'
  -- the moduli space as a quotient
  have hline := exists_family_line_of_isComplexification E hι hy
  obtain ⟨T₀, hT₀⟩ := UnitaryBundles.exists_isFlatAt U hg hh hι 1
  obtain ⟨l₀, w₀, h₀⟩ := hT₀.exists_isThetaFrame hg hh hU hι hD
  obtain ⟨L, _, _, γ, ν, J, _, l, 𝒜, Q, hγ, hν, _, _, h𝒜, hA, hl, hcharts, hmod, _, _, hcomp, -⟩ :=
    D.exists_quotient hD hμ hline h₀
  have hfin (i) : Algebra.FiniteType ℂ (𝒜.B i) := by
    have := (hcharts i).1
    infer_instance
  have hi : Function.Injective ι := fun k k' hk => hρ' (Subtype.ext (Matrix.ext fun i j => by
    rw [hρ, hρ, hk]))
  obtain ⟨u, hu⟩ : ∃ u : Q.pt ≅ c.pt, ∀ z, Q.q.app z ≫ u.hom = c.ι.app z :=
    ⟨hmod.nonempty_isColimit.some.coconePointUniqueUpToIso hc.nonempty_isColimit.some,
      hmod.nonempty_isColimit.some.comp_coconePointUniqueUpToIso_hom hc.nonempty_isColimit.some⟩
  have h₁ : (Q.q.app ⟨M.obj, hM⟩).left = (Q.q.app ⟨M'.obj, hM'⟩).left :=
    (cancel_mono u.hom.left).1 ((congrArg Over.Hom.left (hu _)).trans
      (hMM'.trans (congrArg Over.Hom.left (hu _)).symm))
  -- the chart of the flat bundle
  obtain ⟨i, x, hx⟩ := exists_isMember hg hh hU hι hD hA φ
  obtain ⟨_, f', hf'⟩ := hx.exists_liesOver hT' M'
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint A X
  let z : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := A)) := ⟨M.obj, hM⟩
  have : Subsingleton ((ObjectProperty.ι Bun.HasSemistableAdjoint ⋙ Bun.toBase).obj z).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have h₂ : (Q.q.app z).left = (Q.point i x).1 :=
    h₁.trans (congrArg Over.Hom.left ((Q.q_app hf').trans (Category.id_comp _)))
  obtain ⟨f₁⟩ := Q.nonempty_hom_chart hA (z := z) (s := (⊥ : PrimeSpectrum ℂ)) (i := i) (by
    rw [h₂]
    exact ⟨(algHomEquivSpec (x.comp (𝒜.invariants i).val)).left (⊥ : PrimeSpectrum ℂ), rfl⟩)
  obtain ⟨x', hx'⟩ := QuotientCharts.exists_liesOver (A := 𝒜) (z := z) (Iso.refl _) f₁
  have h₃ : Q.point i x' = Q.point i x := Subtype.ext (Eq.trans
    (congrArg Over.Hom.left ((Q.q_app hx').trans (Category.id_comp _))).symm h₂)
  -- both orbits are closed
  obtain ⟨T₁, v, N, f₂, hf₂, hT₁, hv, -⟩ := h𝒜.exists_model i
  have h₄ := (Cover.isMember_iff hf₂).1 hx
  have h₅ := h₄.isClosedOrbit hg hh hU hsharp hι hρ hT₁ hγ hv
  obtain ⟨b, hb, hbx, h₆⟩ := ShortProofs.GoodLocus.exists_invariant_forall_closedOrbit
    (𝒜.isAlgebraCoaction i) h₅ (h₄.hasTrivialStabilizer hg hh hι hi
      (WittenVolume.finite_center (E := E)) hV hT₁ hv hφ) hν
  obtain ⟨s, hs⟩ := (𝒜.isAlgebraCoaction i).exists_translate_eq hν h₅
    (h₆ x' (by rwa [Q.point_eq_iff.1 h₃ b hb])).1 fun b hb => (Q.point_eq_iff.1 h₃ b hb).symm
  obtain ⟨ψ⟩ := Setting.nonempty_hom_of_liesOver N f₂ hf₂ M (z := z) (𝟙 _) rfl hx'
  have h₇ := (Cover.isFlatAt_comp_iff ψ (AlgHom.id ℂ ℂ)).1 (by
    rw [AlgHom.id_comp]
    exact (h₄.isFlatAt_iff hT₁ hγ hv).2 ⟨s, hs.symm⟩)
  exact h₇

end TwistedModuli
