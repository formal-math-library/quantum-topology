/-
Combining bundles with a fixed flat bundle.
-/
import Canon.Lemmas.FurtherProofs.CompactFactors.TensorComplexification
import Canon.Lemmas.FurtherProofs.TwistedModuli.FixedFactor
import Canon.Lemmas.FurtherProofs.TwistedModuli.FlatMaps
import Canon.Lemmas.FurtherProofs.TwistedModuli.InducedModels
import Canon.Lemmas.FurtherProofs.UnitaryBundles.MemberCharts
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Unique
import Canon.Lemmas.StatementNotions.InducedBundle.BunIso

/-!
# Combining bundles with a fixed flat bundle

Let `f` be a homomorphism from the product of two compact groups to a third one.  With the flat
bundle of a representation `κ` in the second group every bundle of the first group gives one of the
third, and the flat bundle of `ρ` gives the flat bundle of `f (ρ, κ)`.

## Main results

* `TwistedModuli.exists_hom_of_isFlatAt`: bundles induced from flat bundles.
* `TwistedModuli.exists_family_of_isFlatAt`: bundles combined with a fixed flat bundle.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands StatementNotions FlatConnection LowDimensionalTopology.TwistedHodge UnitaryBundles
open QuantumRep.SUn FurtherProofs.LaszloSection
open ClassicalLanglands.BunG (TwoChartTorsor Model nonempty_model)
open ClassicalLanglands.Picard (TwoChartCover)
open HopfAlgebra (IsComplexification)
open FurtherProofs.CompactFactors (exists_bialgHom exists_isComplexification_prod)
open scoped MatrixGroups TensorProduct

namespace TwistedModuli

/-- The spectrum of the base field is terminal. -/
theorem nonempty_isTerminal (k : Type*) [Field k] :
    Nonempty (IsTerminal ((Spec (.of k)).asOver (Spec (.of k)))) := by
  have h : (Spec (.of k)).asOver (Spec (.of k)) = Over.mk (𝟙 (Spec (.of k))) :=
    congrArg Over.mk (Spec.map_id (.of k))
  rw [h]
  exact ⟨Over.mkIdTerminal⟩

section

variable {G K : Type} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} {κ : K →* WithConv (B →ₐ[ℂ] ℂ)}

/-- The projections of a product of groups on the complexifications: their pair is an isomorphism
of schemes. -/
theorem exists_isIso_lift (hι : IsComplexification ι) (hκ : IsComplexification κ) :
    ∃ (ν : G × K →* WithConv (A ⊗[ℂ] B →ₐ[ℂ] ℂ)) (p : A →ₐc[ℂ] A ⊗[ℂ] B)
      (q : B →ₐc[ℂ] A ⊗[ℂ] B), IsComplexification ν ∧
      (∀ x a, (ν x).ofConv (p a) = (ι x.1).ofConv a) ∧
      (∀ x b, (ν x).ofConv (q b) = (κ x.2).ofConv b) ∧
      IsIso (lift (algHomEquivSpec (p : A →ₐ[ℂ] A ⊗[ℂ] B))
        (algHomEquivSpec (q : B →ₐ[ℂ] A ⊗[ℂ] B))) := by
  obtain ⟨ν, hν, h₁, h₂⟩ := exists_isComplexification_prod hι hκ
  obtain ⟨p, hp⟩ := exists_bialgHom hν hι (q := MonoidHom.fst G K) continuous_fst
  obtain ⟨q, hq⟩ := exists_bialgHom hν hκ (q := MonoidHom.snd G K) continuous_snd
  refine ⟨ν, p, q, hν, hp, hq, ?_⟩
  have e₁ : (p : A →ₐ[ℂ] A ⊗[ℂ] B) = Algebra.TensorProduct.includeLeft :=
    AlgHom.ext fun a => hν.injective (funext fun x => (hp x a).trans (h₁ x a).symm)
  have e₂ : (q : B →ₐ[ℂ] A ⊗[ℂ] B) = Algebra.TensorProduct.includeRight :=
    AlgHom.ext fun b => hν.injective (funext fun x => (hq x b).trans (h₂ x b).symm)
  rw [e₁, e₂]
  exact (specTensorIso A B).isIso_hom

end

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver
  HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve}

section

variable {K K' : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [Group K'] {A A' : Type} [CommRing A] [HopfAlgebra ℂ A] [Algebra.FinitePresentation ℂ A]
  [CommRing A'] [HopfAlgebra ℂ A'] [Algebra.FinitePresentation ℂ A']
  {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ι' : K' →* WithConv (A' →ₐ[ℂ] ℂ)} {θ : K' →* K}
  {π : A →ₐc[ℂ] A'}

/-- **The flat bundle of a representation induces that of its composite** with a homomorphism. -/
theorem exists_hom_of_isFlatAt (hι : IsComplexification ι)
    (hπ : ∀ k x, (ι' k).ofConv (π x) = (ι (θ k)).ofConv x) {ρ : RelatorGroup g →* K'}
    {V : TwoChartTorsor A' C.toTwoChartCurve ℂ} (hV : U.IsFlatAt ι' ρ V (AlgHom.id ℂ ℂ))
    (W : Model V) {T : TwoChartTorsor A C.toTwoChartCurve ℂ}
    (hT : U.IsFlatAt ι (θ.comp ρ) T (AlgHom.id ℂ ℂ)) (M : Model T) :
    Nonempty ((inducedBundle X (algHomEquivSpec (π : A →ₐ[ℂ] A'))).obj W.obj ⟶ M.obj) := by
  obtain ⟨n, c, σ, hc, hσ, -, htop⟩ := HopfAlgebra.exists_isSelfPairing_det_eq_one ℂ A
  obtain ⟨μ, hμ⟩ := hι.exists_isNormalizedIntegral
  obtain ⟨T₁, ⟨r⟩⟩ := LanglandsSpectral.exists_familyAlong π hσ hc hμ htop V
  obtain ⟨M₁⟩ := nonempty_model T₁
  obtain ⟨f, -⟩ := M₁.exists_hom_of_familyAlong W r
  obtain ⟨φ⟩ := hT.nonempty_hom (hV.of_familyAlong hπ r)
  exact ⟨f ≫ M.map M₁ φ⟩

end

variable {K₁ K₂ K₃ : Type} [Group K₁] [TopologicalSpace K₁] [IsTopologicalGroup K₁]
  [CompactSpace K₁] [Group K₂] [TopologicalSpace K₂] [IsTopologicalGroup K₂] [CompactSpace K₂]
  [Group K₃] [TopologicalSpace K₃] [IsTopologicalGroup K₃] [CompactSpace K₃]
  {A₁ A₂ A₃ : Type} [CommRing A₁] [HopfAlgebra ℂ A₁] [Algebra.FinitePresentation ℂ A₁]
  [CommRing A₂] [HopfAlgebra ℂ A₂] [Algebra.FinitePresentation ℂ A₂]
  [CommRing A₃] [HopfAlgebra ℂ A₃] [Algebra.FinitePresentation ℂ A₃]
  {ι₁ : K₁ →* WithConv (A₁ →ₐ[ℂ] ℂ)} {ι₂ : K₂ →* WithConv (A₂ →ₐ[ℂ] ℂ)}
  {ι₃ : K₃ →* WithConv (A₃ →ₐ[ℂ] ℂ)}

/-- **Bundles combined with a fixed flat bundle**, that of `κ`: the flat bundle of `ρ` gives that of
`f (ρ, κ)`. -/
theorem exists_family_of_isFlatAt (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (h₁ : IsComplexification ι₁) (h₂ : IsComplexification ι₂) (h₃ : IsComplexification ι₃)
    {f : K₁ × K₂ →* K₃} (hf : Continuous f) (κ : RelatorGroup g →* K₂) :
    ∃ F : ∀ a : Bun X ((Spec (.of A₁)).asOver (Spec (.of ℂ))),
        SchemeTorsor ((Spec (.of A₃)).asOver (Spec (.of ℂ))) (X ⊗ a.base),
      (∀ {a b : Bun X ((Spec (.of A₁)).asOver (Spec (.of ℂ)))} (u : a ⟶ b),
        ∃ v : Bun.image F a ⟶ Bun.image F b, v.base = u.base) ∧
      ∀ {ρ : RelatorGroup g →* K₁} {T : TwoChartTorsor A₁ C.toTwoChartCurve ℂ} (M : Model T)
        {T' : TwoChartTorsor A₃ C.toTwoChartCurve ℂ} (M' : Model T'),
        U.IsFlatAt ι₁ ρ T (AlgHom.id ℂ ℂ) →
          U.IsFlatAt ι₃ (f.comp (ρ.prod κ)) T' (AlgHom.id ℂ ℂ) →
            Nonempty (M'.obj ≅ Bun.image F M.obj) := by
  have : Algebra.FinitePresentation ℂ (A₁ ⊗[ℂ] A₂) := .trans ℂ A₁ _
  obtain ⟨ν, p, q, hν, hp, hq, _⟩ := exists_isIso_lift h₁ h₂
  obtain ⟨φ, hφ⟩ := exists_bialgHom hν h₃ hf
  obtain ⟨hk⟩ := nonempty_isTerminal ℂ
  obtain ⟨Q₀, hQ₀⟩ := exists_isFlatAt U hg hh h₂ κ
  obtain ⟨Q⟩ := nonempty_model Q₀
  obtain ⟨F, hF, hF'⟩ := Bun.exists_family_of_factor (C := X)
    (algHomEquivSpec (p : A₁ →ₐ[ℂ] A₁ ⊗[ℂ] A₂)) (algHomEquivSpec (q : A₂ →ₐ[ℂ] A₁ ⊗[ℂ] A₂))
    (algHomEquivSpec (φ : A₃ →ₐ[ℂ] A₁ ⊗[ℂ] A₂)) (Q := Q.obj) hk
  refine ⟨F, hF, fun {ρ T} M {T'} M' hT hT' => ?_⟩
  obtain ⟨V, hV⟩ := exists_isFlatAt U hg hh hν (ρ.prod κ)
  obtain ⟨W⟩ := nonempty_model V
  obtain ⟨m⟩ := exists_hom_of_isFlatAt h₁ (θ := MonoidHom.fst K₁ K₂) hp hV W hT M
  obtain ⟨n⟩ := exists_hom_of_isFlatAt h₂ (θ := MonoidHom.snd K₁ K₂) hq hV W hQ₀ Q
  obtain ⟨u, -⟩ := hF' m n
  obtain ⟨v⟩ := exists_hom_of_isFlatAt h₃ hφ hV W hT' M'
  have := isIso_of_isIso_base u (isIso_of_isTerminal hk hk u.base)
  have := isIso_of_isIso_base v (isIso_of_isTerminal hk hk v.base)
  exact ⟨(asIso v).symm ≪≫ asIso u⟩

end TwistedModuli
