/-
Flat bundles with the same point in the moduli space.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.PointLimits
import Canon.Lemmas.FurtherProofs.UnitaryBundles.ClosedOrbit
import Canon.Lemmas.FurtherProofs.UnitaryBundles.FlatOrbits
import Canon.Lemmas.FurtherProofs.UnitaryBundles.MemberCharts
import Canon.Lemmas.FurtherProofs.UnitaryBundles.RationalLine

/-!
# Flat bundles with one point

Flat bundles with the same point in the moduli space have conjugate representations.

## Main results

* `UnitaryBundles.Cover.IsMember.exists_conj_eq`
-/

noncomputable section

open BundleQuotient QuantumRep.SUn UpperHalfPlane BundleQuotient.Setting
open FlatConnection RightComodule LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open CategoryTheory AlgebraicGeometry ClassicalLanglands ThetaMetric LaszloTheta
open ClassicalLanglands.BunG (TwoChartTorsor nonempty_model)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open HopfAlgebra (IsComplexification)
open scoped MatrixGroups

namespace UnitaryBundles

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {G : Type} [Group G]
  [TopologicalSpace G] [T2Space G] [CompactSpace G] [IsTopologicalGroup G]
  {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  [Algebra.FinitePresentation ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}
  {D : Setting C.toTwoChartCurve A} {L J : Type} [CommRing L] [HopfAlgebra ℂ L] [IsDomain L]
  [Algebra.FiniteType ℂ L] {μ : L →ₗ[ℂ] ℂ} {l : J → Fin (D.r * D.e) → Fin D.r → ℂ}
  {γ : Fin D.a → Fin D.a → L} {ρ ρ' : RelatorGroup g →* G}
  {𝒜 : QuotientCharts L (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := A)) ⋙
    Bun.toBase) J}
  [∀ i, Algebra.FiniteType ℂ (𝒜.B i)] {d : ℕ} {V : G →* Matrix.specialUnitaryGroup (Fin D.n) ℂ}

/-- **Flat bundles with one point have conjugate representations.** -/
theorem Cover.IsMember.exists_conj_eq (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d)
    (hn : IsSharpDegree (mirrorMarking h) D.n (D.m * d).toNat) (hι : IsComplexification ι)
    (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j)) (hV' : Function.Injective V)
    (hγ : IsBlockLinear ℂ D.frameBlock γ) (hμ : IsNormalizedIntegral μ)
    (h𝒜 : D.IsThetaAtlas l γ 𝒜) (hA : 𝒜.IsAtlas) (Q : 𝒜.Quotient)
    {i j : J} {x : 𝒜.B i →ₐ[ℂ] ℂ} {y : 𝒜.B j →ₐ[ℂ] ℂ} (hx : U.IsMember ι ρ x)
    (hy : U.IsMember ι ρ' y) (h : Q.point i x = Q.point j y) :
    ∃ k : G, (MulAut.conj k).toMonoidHom.comp ρ = ρ' := by
  obtain ⟨y', hy'⟩ := hx.exists_isMember hA Q h.symm
  obtain ⟨T, v, M, f, hf, hT, hv, -⟩ := h𝒜.exists_model j
  have h1 : ∀ b ∈ (𝒜.coaction j).invariants, y' b = y b :=
    Q.point_eq_iff.1 ((hy'.point_eq Q hx).trans h)
  have h2 := (Cover.isMember_iff hf).1 hy'
  have h3 := (Cover.isMember_iff hf).1 hy
  obtain ⟨s, hs⟩ := (𝒜.isAlgebraCoaction j).exists_translate_eq hμ
    (h2.isClosedOrbit hg hh hU hn hι hV hT hγ hv)
    (h3.isClosedOrbit hg hh hU hn hι hV hT hγ hv) h1
  have h4 : U.IsFlatAt ι ρ T y := (h2.isFlatAt_iff hT hγ hv).2 ⟨s, hs.symm⟩
  obtain ⟨T₀, ⟨φ⟩⟩ := T.exists_hom y
  have hi : Function.Injective ι := fun a b hab => hV' (Subtype.ext (Matrix.ext fun i j => by
    rw [hV, hV, hab]))
  exact Cover.IsFlatAt.exists_conj_eq hg hh hι hi
    ((Cover.isFlatAt_comp_iff φ (AlgHom.id ℂ ℂ)).1 (by simpa using h4))
    ((Cover.isFlatAt_comp_iff φ (AlgHom.id ℂ ℂ)).1 (by simpa using h3))

end UnitaryBundles
