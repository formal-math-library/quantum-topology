import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.FurtherProofs.BundleQuotient.PointLimits
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Members
import Canon.Lemmas.FurtherProofs.UnitaryBundles.SmoothLift

/-!
# Flat bundles depend continuously on the representation

The points of a smooth family of flat bundles, and their points in the moduli space, are continuous
functions of the representation.

## Main results

* `UnitaryBundles.Cover.IsFlatNear.tendsto`: the points of a family.
* `UnitaryBundles.Cover.IsMember.tendsto`: the points of the moduli space.
-/

noncomputable section

open TensorProduct Filter Topology BundleQuotient QuantumRep.SUn UpperHalfPlane
open FlatConnection Goldman RightComodule LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open CategoryTheory AlgebraicGeometry ClassicalLanglands CharacterVariety StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open HopfAlgebra (IsComplexification)
open scoped MatrixGroups

namespace UnitaryBundles

/-- Smooth functions of coordinates are continuous. -/
theorem IsSmoothIn.tendsto {X Y V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : X → V}
    {x₀ : X} {f : X → ℂ} (h : IsSmoothIn c x₀ f) {F : Filter Y} {u : Y → X}
    (hc : Tendsto (fun y ↦ c (u y)) F (𝓝 (c x₀))) :
    Tendsto (fun y ↦ f (u y)) F (𝓝 (f x₀)) := by
  obtain ⟨φ, hφ, e⟩ := h
  have h₀ : f x₀ = φ (c x₀) := (eventually_comap.1 e).self_of_nhds x₀ rfl
  rw [h₀]
  exact (hφ.continuousAt.tendsto.comp hc).congr'
    (((tendsto_comap_iff.2 hc).eventually e).mono fun y hy ↦ hy.symm)

section

variable {Γ : Type} [Group Γ] {A : Type} [CommRing A] [HopfAlgebra ℂ A] {K : Type} [Group K]
  [TopologicalSpace K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ₀ : Γ →* K}

/-- The coefficients of a representation are continuous. -/
theorem tendsto_coefficients (hι : IsComplexification ι) (s : Finset (Γ × A)) :
    Tendsto (coefficients ι s) (@nhds _ (Goldman.homTopology Γ K) ρ₀)
      (𝓝 (coefficients ι s ρ₀)) := by
  let _ := Goldman.homTopology Γ K
  refine tendsto_pi_nhds.2 fun x ↦ ?_
  have h : IsRepresentativeFunction fun k ↦ (ι k).ofConv x.1.2 :=
    hι.range_eq.le ⟨x.1.2, rfl⟩
  exact ((h.1.comp (continuous_apply x.1.1)).comp continuous_induced_dom).tendsto ρ₀

/-- The points of a smooth family of flat bundles depend continuously on the representation. -/
theorem Cover.IsFlatNear.tendsto {j : Γ →* SL(2, ℝ)} {C : TwoChartCurve ℂ} {U : Cover j C}
    {R : Type} [CommRing R] [Algebra ℂ R] {T : TwoChartTorsor A C R} {χ : (Γ →* K) → R →ₐ[ℂ] ℂ}
    (hι : IsComplexification ι) (h : U.IsFlatNear ι ρ₀ T χ) (f : R) :
    Tendsto (fun ρ ↦ χ ρ f) (@nhds _ (Goldman.homTopology Γ K) ρ₀) (𝓝 (χ ρ₀ f)) := by
  let _ := Goldman.homTopology Γ K
  obtain ⟨σ₀, _, _, ⟨s, t, ht⟩, hs, h⟩ := h
  obtain ⟨S, -, ⟨z, hz⟩, hS⟩ := U.isChart₁.exists_finite
  have hz₀ : z ∉ U.D₀ := fun h₀ ↦ Set.disjoint_left.1 U.disjoint h₀ ((hS z).2 ⟨1, by simpa⟩)
  have h₁ : ∀ᶠ ρ in 𝓝 ρ₀, s ρ ≠ 0 := (ht.tendsto (tendsto_coefficients hι t)).eventually_ne hs
  let F := σ₀ (algebraMap (R ⊗[ℂ] C.A₀) T.P₀ (f ⊗ₜ 1))
  have h₂ (ρ : Γ →* K) (hρ : s ρ ≠ 0) : F.1 (ρ, ⟨z, hz₀⟩) = χ ρ f :=
    ((h ρ hρ).1.apply_algebraMap ⟨z, hz₀⟩ (f ⊗ₜ 1)).trans (by simp)
  obtain ⟨t', ht'⟩ := F.2.1 ⟨z, hz₀⟩
  rw [← h₂ ρ₀ hs]
  refine Tendsto.congr' (h₁.mono h₂) (ht'.tendsto (u := fun ρ ↦ (ρ, ⟨z, hz₀⟩)) ?_)
  exact (tendsto_coefficients hι t').prodMk_nhds tendsto_const_nhds

end

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  [Algebra.FinitePresentation ℂ A] {G : Type} [Group G] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}
  {D : Setting C.toTwoChartCurve A} {L J : Type} [CommRing L] [HopfAlgebra ℂ L]
  {l : J → Fin (D.r * D.e) → Fin D.r → ℂ} {γ : Fin D.a → Fin D.a → L} {ρ : RelatorGroup g →* G}
  {𝒜 : QuotientCharts L (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := A)) ⋙
    Bun.toBase) J}
  [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

/-- The points of the flat bundles depend continuously on the representation. -/
theorem Cover.IsMember.tendsto (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hι : IsComplexification ι) (h𝒜 : D.IsThetaAtlas l γ 𝒜)
    (Q : 𝒜.Quotient) {F : (RelatorGroup g →* G) → analyticPoints Q.pt}
    (hF : ∀ ρ i (x : 𝒜.B i →ₐ[ℂ] ℂ), U.IsMember ι ρ x → F ρ = Q.point i x) {i : J}
    {x : 𝒜.B i →ₐ[ℂ] ℂ} (hx : U.IsMember ι ρ x) :
    Tendsto F (@nhds _ (Goldman.homTopology (RelatorGroup g) G) ρ) (𝓝 (F ρ)) := by
  let _ := Goldman.homTopology (RelatorGroup g) G
  obtain ⟨T, v, M, f, hf, hT, -⟩ := h𝒜.exists_model i
  obtain ⟨b, rfl, hb⟩ := exists_isFlatNear hg hh hι hT ((Cover.isMember_iff hf).1 hx)
  obtain ⟨⟨s, t, ht⟩, hs, hb'⟩ := hb.exists_isFlatAt
  have h₁ : ∀ᶠ ρ' in 𝓝 ρ, s ρ' ≠ 0 := (ht.tendsto (tendsto_coefficients hι t)).eventually_ne hs
  have h₂ (ρ' : RelatorGroup g →* G) (h : s ρ' ≠ 0) : Q.point i (b ρ') = F ρ' :=
    (hF _ _ _ ((Cover.isMember_iff hf).2 (hb' ρ' h))).symm
  rw [← h₂ ρ hs]
  exact (Q.tendsto_point.2 fun a _ ↦ hb.tendsto hι a).congr' (h₁.mono h₂)

end UnitaryBundles

end
