/-
Flat bundles in the atlas of the moduli space.
-/
import Canon.Lemmas.FurtherProofs.ThetaMetric.Basic
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Family
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Members
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Semistable
import Canon.Lemmas.FurtherProofs.UnitaryBundles.ThetaValues

/-!
# Flat bundles in the atlas of the moduli space

Every flat bundle is a member of some chart.  The determinant of the equations on its sections tells
which charts these are, and the ratios of the charts are the ratios of these determinants.

## Main results

* `UnitaryBundles.exists_isMember`: every flat bundle has a point in some chart.
* `UnitaryBundles.exists_isMember_iff`: the flat bundles in a given chart.
* `UnitaryBundles.Cover.IsMember.apply_ratio`: the ratios of the charts.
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

/-- The multipliers of the flat bundle of a unitary representation. -/
theorem value_rep_eq {A : Type} [CommRing A] [HopfAlgebra ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}
    {n : ℕ} {c : Fin n → Fin n → A} {V : G →* Matrix.specialUnitaryGroup (Fin n) ℂ}
    (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (c i j)) {e : RelatorGroup g ≃* SurfaceGroup g}
    (he : ∀ x, e (PresentedGroup.of x) = pairGenerator g x) (ρ : RelatorGroup g →* G) :
    (rep V e ρ).value = multipliers ι c ρ := by
  funext x
  ext i j
  have h1 : (rep V e ρ).value x = (V (ρ (PresentedGroup.of x))).1 := by
    rw [← e.symm_apply_apply (PresentedGroup.of x), he]
    rfl
  rw [h1, hV]
  rfl

/-- Every representation has a flat bundle. -/
theorem exists_isFlatAt [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    {C : TwoChartCurve ℂ} (U : Cover (mirrorHom h) C) {A : Type} [CommRing A]
    [HopfAlgebra ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hι : IsComplexification ι) (ρ : RelatorGroup g →* G) :
    ∃ T : TwoChartTorsor A C ℂ, U.IsFlatAt ι ρ T (AlgHom.id ℂ ℂ) := by
  obtain ⟨T, hT⟩ := exists_family hg hh U hι ρ
  obtain ⟨s, hs, h⟩ := hT.exists_isFlatAt
  obtain ⟨T₀, ⟨φ⟩⟩ := T.exists_hom (evalAt ι ρ ρ)
  exact ⟨T₀, (Cover.isFlatAt_comp_iff φ (AlgHom.id ℂ ℂ)).1 (by simpa using h ρ hs)⟩

variable {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  [Algebra.FinitePresentation ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}
  {D : Setting C.toTwoChartCurve A} {L J : Type} [CommRing L] [HopfAlgebra ℂ L]
  {l : J → Fin (D.r * D.e) → Fin D.r → ℂ} {γ : Fin D.a → Fin D.a → L} {ρ ρ' : RelatorGroup g →* G}
  {𝒜 : QuotientCharts L (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := A)) ⋙
    Bun.toBase) J}
  {d : ℕ} {V : G →* Matrix.specialUnitaryGroup (Fin D.n) ℂ} {e : RelatorGroup g ≃* SurfaceGroup g}
  {xs : Fin (D.r * D.e) → ℍ}

/-- The ratios of the determinants. -/
theorem Cover.IsMember.apply_ratio (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d)
    (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (he : ∀ x, e (PresentedGroup.of x) = pairGenerator g x)
    (hx : ∀ i, ∃ hz : xs i ∉ U.D₀, U.v₀ ⟨xs i, hz⟩ = D.x i) (h𝒜 : D.IsThetaAtlas l γ 𝒜)
    {i j : J} {x : 𝒜.B i →ₐ[ℂ] ℂ} (hρ : U.IsMember ι ρ x)
    {B : Module.End ℂ (Fin (D.r * D.e) → Fin D.n → ℂ)}
    (hB : B ∘ₗ sectionEquations (mirrorMarking h) (rep V e ρ).value (D.m * d).toNat xs (l i) =
      sectionEquations (mirrorMarking h) (rep V e ρ).value (D.m * d).toNat xs (l j)) :
    x (𝒜.ratio i j) = B.det := by
  obtain ⟨T, v, M, f, hf, hT, -, hr⟩ := h𝒜.exists_model i
  obtain ⟨T₀, ⟨φ⟩⟩ := T.exists_hom x
  have h₀ := (Cover.isFlatAt_comp_iff φ (AlgHom.id ℂ ℂ)).1
    (by simpa using (Cover.isMember_iff hf).1 hρ)
  have hw := hT.isThetaFrame.map φ
  obtain ⟨G₀, G₁, hG⟩ := T₀.exists_isGram D.isSelfPairing (φ.mapPair ∘ v)
  rw [value_rep_eq hV he] at hB
  exact (hw.isUnit_theta _ _ hG).mul_right_cancel
    ((map_ratio (hr j) φ hG).trans (h₀.theta_eq_det_mul hg hh hU hx hw hG hB))

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

/-- Every flat bundle has a point in some chart. -/
theorem exists_isMember (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d)
    (hι : IsComplexification ι) (hD : D.DetectsSemistable) (hA : 𝒜.IsAtlas)
    (ρ : RelatorGroup g →* G) : ∃ (i : J) (x : 𝒜.B i →ₐ[ℂ] ℂ), U.IsMember ι ρ x := by
  obtain ⟨T₀, h₀⟩ := exists_isFlatAt U hg hh hι ρ
  obtain ⟨l, w, hw⟩ := h₀.exists_isThetaFrame hg hh hU hι hD
  obtain ⟨N⟩ := nonempty_model T₀
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint A X
  let z : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := A)) :=
    ⟨N.obj, hasSemistableAdjoint_of_isThetaFrame hD N hw⟩
  have : Subsingleton ((ObjectProperty.ι Bun.HasSemistableAdjoint ⋙ Bun.toBase).obj z).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  obtain ⟨i, z', k, f, hk, hs⟩ := hA.exists_hom z (⊥ : PrimeSpectrum ℂ)
  obtain ⟨m⟩ := QuotientCharts.nonempty_hom_of_subsingleton k hs
  obtain ⟨x, hx⟩ := QuotientCharts.exists_liesOver (A := 𝒜) (z := z) (Iso.refl _) (m ≫ f)
  exact ⟨i, x, isMember_of_liesOver h₀ N (z := z) (𝟙 N.obj) rfl hx⟩

/-- The flat bundles in a given chart. -/
theorem exists_isMember_iff (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d)
    (hι : IsComplexification ι) (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (he : ∀ x, e (PresentedGroup.of x) = pairGenerator g x)
    (hx : ∀ i, ∃ hz : xs i ∉ U.D₀, U.v₀ ⟨xs i, hz⟩ = D.x i)
    (h𝒜 : D.IsThetaAtlas l γ 𝒜) (ρ : RelatorGroup g →* G) (i : J) :
    (∃ x : 𝒜.B i →ₐ[ℂ] ℂ, U.IsMember ι ρ x) ↔ (sectionEquations (mirrorMarking h)
      (rep V e ρ).value (D.m * d).toNat xs (l i)).ker = ⊥ := by
  obtain ⟨T, v, M, f, hf, hT, -, -⟩ := h𝒜.exists_model i
  rw [value_rep_eq hV he]
  simp only [Cover.isMember_iff hf]
  constructor
  · rintro ⟨x, hρ⟩
    obtain ⟨T₀, ⟨φ⟩⟩ := T.exists_hom x
    have h₀ := (Cover.isFlatAt_comp_iff φ (AlgHom.id ℂ ℂ)).1 (by simpa using hρ)
    exact (h₀.exists_isThetaFrame_iff hg hh hU hx).1 ⟨_, hT.isThetaFrame.map φ⟩
  · intro hρ
    obtain ⟨T₀, h₀⟩ := exists_isFlatAt U hg hh hι ρ
    obtain ⟨w, hw⟩ := (h₀.exists_isThetaFrame_iff hg hh hU hx).2 hρ
    obtain ⟨b, φ, -⟩ := (hT.existsUnique ℂ T₀ w hw).exists
    exact ⟨b, by simpa using (Cover.isFlatAt_comp_iff φ (AlgHom.id ℂ ℂ)).2 h₀⟩

end UnitaryBundles
