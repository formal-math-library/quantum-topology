/-
Maps of stacks of bundles that keep flat bundles.
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.SemistableImages
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.ModuliClasses

/-!
# Maps of stacks that keep flat bundles

Every semistable bundle degenerates to a flat one.  So a map of stacks of bundles keeps semistable
bundles if the images of the flat bundles are semistable.

## Main results

* `TwistedModuli.hasSemistableAdjoint_of_isFlatAt`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands FlatConnection MonoidalCategory
open BundleQuotient LowDimensionalTopology.TwistedHodge QuantumRep.SUn UnitaryBundles RightComodule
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
/-- **A map of stacks keeps semistable bundles** if the images of flat bundles are semistable. -/
theorem hasSemistableAdjoint_of_isFlatAt (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hU : U.IsPointed d) {y : Surface (RationalFunctions X)}
    (hy : ∀ x : Surface (RationalFunctions X), (closedPoint x : X.left) ∈ C.U₀ ↔ x ≠ y)
    (hι : IsComplexification ι) {n : ℕ} {w : G →* Matrix.specialUnitaryGroup (Fin n) ℂ}
    (hw : Continuous w) (hw' : Function.Injective w)
    {A' : Type} [CommRing A'] [HopfAlgebra ℂ A'] [Algebra.FinitePresentation ℂ A']
    {D' : Setting C.toTwoChartCurve A'} (hD' : D'.DetectsSemistable)
    {F : ∀ a : Bun X ((Spec (.of A)).asOver (Spec (.of ℂ))),
      SchemeTorsor ((Spec (.of A')).asOver (Spec (.of ℂ))) (X ⊗ a.base)}
    (hF : ∀ {a b : Bun X ((Spec (.of A)).asOver (Spec (.of ℂ)))} (f : a ⟶ b),
      ∃ f' : Bun.image F a ⟶ Bun.image F b, f'.base = f.base)
    (hflat : ∀ (ρ : RelatorGroup g →* G) (T : TwoChartTorsor A C.toTwoChartCurve ℂ) (M : Model T),
      U.IsFlatAt ι ρ T (AlgHom.id ℂ ℂ) → (Bun.image F M.obj).HasSemistableAdjoint)
    {a : Bun X ((Spec (.of A)).asOver (Spec (.of ℂ)))} (ha : a.HasSemistableAdjoint) :
    (Bun.image F a).HasSemistableAdjoint := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by simpa using ENat.LEInfty.out (m := 3))
  obtain ⟨_, hred⟩ := isReductive_of_isComplexification E hι
  have : Algebra.Smooth ℂ A := hred.1
  obtain ⟨μ, hμ⟩ := hι.exists_isNormalizedIntegral
  obtain ⟨D, ρ, -, hD, hsharp, hV, hρ, -, hρ', -⟩ :=
    exists_setting_of_injective (E := E) hg hh hU hι hw hw'
  -- the moduli space as a quotient
  have hline := exists_family_line_of_isComplexification E hι hy
  obtain ⟨T₀, hT₀⟩ := UnitaryBundles.exists_isFlatAt U hg hh hι 1
  obtain ⟨l₀, w₀, h₀⟩ := hT₀.exists_isThetaFrame hg hh hU hι hD
  obtain ⟨L, _, _, γ, ν, J, _, l, 𝒜, Q, hγ, hν, _, _, h𝒜, hA, -, hB, -, _, -⟩ :=
    D.exists_quotient hD hμ hline h₀
  have hB (i) : Algebra.FiniteType ℂ (𝒜.B i) := have := (hB i).1; inferInstance
  refine hasSemistableAdjoint_of_isOrbitLimit hD' hA hF (fun i x => ?_) ha
  -- the flat bundle at a point of the moduli space
  obtain ⟨i', x', φ, hx', hpt⟩ := exists_isMember_point_eq (E := E) hg hh hU hsharp hred hι hρ hρ'
    hV hD hγ hν h𝒜 hA Q hline (Q.point i x)
  obtain ⟨u, hu⟩ := hx'.exists_isMember hA Q hpt.symm
  obtain ⟨z, hxz, huz⟩ := (𝒜.isAlgebraCoaction i).exists_isOrbitLimit hν
    (Q.point_eq_iff.1 (hpt.symm.trans (hx'.point_eq Q hu)))
  obtain ⟨T, v, N, f, hf, hT, hv, -⟩ := h𝒜.exists_model i
  have hu' := (Cover.isMember_iff hf).1 hu
  have hz : U.IsMember ι φ z := by
    refine (Cover.isMember_iff hf).2 ((hu'.isFlatAt_iff hT hγ hv).2 ?_)
    obtain ⟨s, hs⟩ := hu'.isClosedOrbit hg hh hU hsharp hι hρ hT hγ hv z fun b hb => by
      have h₁ := huz (1 ⊗ₜ b) ((Algebra.TensorProduct.lid ℂ L).map_eq_zero_iff.1 (by
        rw [IsAlgebraCoaction.orbitMap_tmul, ← Algebra.TensorProduct.one_def, one_mul]
        exact hb))
      rwa [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at h₁
    exact ⟨s.hom, hs.trans ((𝒜.isAlgebraCoaction i).translate_eq u s.hom).symm⟩
  obtain ⟨T₁, hT₁⟩ := hz.exists_isFlatAt
  obtain ⟨N₁⟩ := BunG.nonempty_model T₁
  obtain ⟨hN₁, e, he⟩ := hz.exists_liesOver hT₁ N₁
  exact ⟨z, hxz, ⟨N₁.obj, hN₁⟩, _, e, he, hflat φ T₁ N₁ hT₁⟩

end TwistedModuli
