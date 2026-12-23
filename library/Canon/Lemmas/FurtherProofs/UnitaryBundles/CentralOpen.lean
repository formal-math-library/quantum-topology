/-
Irreducible flat bundles form a Zariski open part of the moduli space.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.PointLimits
import Canon.Lemmas.FurtherProofs.UnitaryBundles.ClosedOrbit
import Canon.Lemmas.FurtherProofs.UnitaryBundles.MemberCharts
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Stabilizer

/-!
# Irreducible flat bundles form a Zariski open set

The orbit of a flat bundle in a chart of the moduli space is closed, and if the centraliser of its
representation is the centre, the stabiliser acts trivially.  Some invariant function is not zero
at such a point and vanishes at all points without these properties.

## Main results

* `UnitaryBundles.exists_opens_centralLocus`
-/

noncomputable section

open BundleQuotient QuantumRep.SUn StatementNotions.SchemePoints
open FlatConnection Goldman RightComodule LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open CategoryTheory AlgebraicGeometry ClassicalLanglands LaszloTheta
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)
open HopfAlgebra (IsComplexification)
open ShortProofs.GoodLocus (HasTrivialStabilizer exists_invariant_forall_closedOrbit)
open scoped MatrixGroups

namespace UnitaryBundles

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  [Algebra.FinitePresentation ℂ A] {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} {D : Setting C.toTwoChartCurve A}
  {L J : Type} [CommRing L] [HopfAlgebra ℂ L] [IsDomain L] [Algebra.FiniteType ℂ L]
  {l : J → Fin (D.r * D.e) → Fin D.r → ℂ} {γ : Fin D.a → Fin D.a → L}
  {𝒜 : QuotientCharts L (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := A)) ⋙
    Bun.toBase) J} [∀ i, Algebra.FiniteType ℂ (𝒜.B i)]
  {d : ℕ} {V : G →* Matrix.specialUnitaryGroup (Fin D.n) ℂ} {μ : L →ₗ[ℂ] ℂ}

/-- **The flat bundles of representations whose centraliser is the centre form a Zariski open part
of the moduli space.** -/
theorem exists_opens_centralLocus (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d)
    (hn : IsSharpDegree (mirrorMarking h) D.n (D.m * d).toNat) (hι : IsComplexification ι)
    (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j)) (hV' : Function.Injective V)
    (hc : Finite (Subgroup.center G)) (hirr : D.toBlockRepresentation.IsIrreducible)
    (hγ : IsBlockLinear ℂ D.frameBlock γ) (hμ : IsNormalizedIntegral μ)
    (h𝒜 : D.IsThetaAtlas l γ 𝒜) (hA : 𝒜.IsAtlas) (Q : 𝒜.Quotient) :
    ∃ W : Q.pt.left.Opens, ∀ (ρ : RelatorGroup g →* G) (i : J) (x : 𝒜.B i →ₐ[ℂ] ℂ),
      U.IsMember ι ρ x → (Q.point i x ∈ pointsIn W ↔ ρ ∈ centralLocus (RelatorGroup g) G) := by
  have hi : Function.Injective ι := fun k k' hk ↦ hV' <| Subtype.ext <| Matrix.ext fun i j ↦ by
    rw [hV, hV, hk]
  have hb {i : J} (f : 𝒜.invariants i) (x : 𝒜.B i →ₐ[ℂ] ℂ) :
      Q.point i x ∈ pointsIn (Q.pt.left.basicOpen (Q.chartFunctions i f)) ↔ x f ≠ 0 := by
    rw [mem_pointsIn_basicOpen (Q.isAffineOpen_chartOpen i) _ _ (Q.point_mem_pointsIn i x),
      Q.evalHom_point]
  -- the invariants that vanish where the stabiliser acts, in the charts with a central point
  let S (i : J) : Set (𝒜.invariants i) := {f |
    (∀ y : 𝒜.B i →ₐ[ℂ] ℂ, y f ≠ 0 → HasTrivialStabilizer (𝒜.isAlgebraCoaction i) y) ∧
      ∃ ρ ∈ centralLocus (RelatorGroup g) G, ∃ x : 𝒜.B i →ₐ[ℂ] ℂ, U.IsMember ι ρ x}
  refine ⟨⨆ (i) (f : S i), Q.pt.left.basicOpen (Q.chartFunctions i f), fun ρ i x hx => ?_⟩
  simp only [pointsIn_iSup, Set.mem_iUnion]
  constructor
  · rintro ⟨j, ⟨f, hf, ρ', hρ', x', hx'⟩, h⟩
    have h1 : ∃ y, Q.point j y = Q.point i x := (Q.exists_point_eq_iff hμ).2 <| by
      obtain ⟨z, -, hz⟩ := mem_pointsIn_iff.1 (pointsIn_mono (Q.pt.left.basicOpen_le _) h)
      exact ⟨z, hz⟩
    obtain ⟨y, hy⟩ := h1
    obtain ⟨y', hy'⟩ := hx.exists_isMember hA Q hy
    obtain ⟨T, v, M, u, hu, hT, hv, -⟩ := h𝒜.exists_model j
    have h2 : y' f ≠ 0 := (hb f y').1 (hx.point_eq Q hy' ▸ h)
    have h3 := (Cover.isMember_iff hu).1 hx'
    have h4 := (Cover.isMember_iff hu).1 hy'
    exact h3.mem_centralLocus hg hh hι hi hc hirr hT hγ hv hρ' h4 (hf _ h2)
  · intro hρ
    obtain ⟨T, v, M, u, hu, hT, hv, -⟩ := h𝒜.exists_model i
    have h1 := (Cover.isMember_iff hu).1 hx
    have h2 := h1.isClosedOrbit hg hh hU hn hι hV hT hγ hv
    have h3 := h1.hasTrivialStabilizer hg hh hι hi hc hirr hT hv hρ
    obtain ⟨f, hf, hfx, h4⟩ := exists_invariant_forall_closedOrbit (𝒜.isAlgebraCoaction i) h2 h3 hμ
    exact ⟨i, ⟨⟨f, hf⟩, fun y hy => (h4 y hy).2, ρ, hρ, x, hx⟩, (hb ⟨f, hf⟩ x).2 hfx⟩

end UnitaryBundles
