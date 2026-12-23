import Canon.Lemmas.GeometricCanonicalBasis.AdicAbelian
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.ZeroLocus
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.ZeroSection
import Canon.Lemmas.GeometricCanonicalBasis.LowerShriekBundle

/-!
# Integration along a linear form

Let `f` be a linear form on a bundle of affine spaces over `H`, let `Z` be its zero locus and let
`K` be the direct image with compact support of the constant sheaf along the morphism to the affine
line over `H` given by `f`. Then `K` is the direct image of a shift of the constant sheaf of `Z`
along the zero section, up to complexes that are inverse images from `H`.

## Main results

* `exists_triangle_linearForm`: the exact triangle.
* `exists_triangle_linearForm_comp`: its direct image along a good morphism.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k] [NeZero (ℓ : k)]

variable {Q H Z : Scheme.{u}} {w : Q ⟶ H} {f : Γ(Q, ⊤)} {γ : Z ⟶ H} {m : ℕ}

/-- The integral along a linear form is concentrated on the zero locus of the linear form in the
zero section, up to a complex that is an inverse image from the base. -/
theorem exists_triangle_linearForm (hf : IsLinearForm w f γ m) [IsClosedImmersion γ]
    [IrreducibleSpace H] [IrreducibleSpace Z] [h : IsOfFiniteType k H]
    {K : AdicComplex ℓ (AffineLine H)} (hK : IsConstantImage ℓ k (affinePoint w f) K) :
    ∃ (N : AdicComplex ℓ H) (T : Triangle (AdicComplex ℓ (AffineLine H))) (_ : T ∈ distTriang _),
      N.IsConstructible ∧
      Nonempty (T.obj₁ ≅ (AdicComplex.pullback ℓ (AffineLine H ↘ H)).obj N) ∧
      Nonempty (T.obj₂ ≅ K) ∧
      Nonempty (T.obj₃ ≅ (AdicComplex.pushforward ℓ (lineZero Z ≫ AffineSpace.map _ γ)).obj
        ((AdicComplex.constant ℓ Z)⟦(-2 * m : ℤ)⟧)) := by
  obtain ⟨h, _, _⟩ := h.exists_locallyOfFiniteType
  have := isNoetherian_of_finiteType h
  have : IsOfFiniteType k Z := ⟨γ ≫ h, inferInstance, inferInstance⟩
  obtain ⟨U, hU⟩ := exists_isCompl_range_ι γ
  have h₁ := AffineSpace.isPullback_map (n := PUnit.{u + 1}) γ
  have h₂ := AffineSpace.isPullback_map (n := PUnit.{u + 1}) U.ι
  have hc : IsCompl (Set.range (AffineSpace.map PUnit.{u + 1} γ))
      (Set.range (AffineSpace.map PUnit.{u + 1} U.ι)) := isCompl_of_isPullback h₁.flip h₂.flip hU
  have : IsClosedImmersion (AffineSpace.map PUnit.{u + 1} γ) :=
    MorphismProperty.of_isPullback h₁.flip ‹_›
  have : IsOpenImmersion (AffineSpace.map PUnit.{u + 1} U.ι) :=
    MorphismProperty.of_isPullback h₂.flip inferInstance
  have : QuasiCompact (AffineSpace.map PUnit.{u + 1} U.ι) :=
    MorphismProperty.of_isPullback h₂.flip inferInstance
  obtain ⟨δ, hT⟩ := AdicComplex.exists_triangle_extendByZero hc K
  refine ⟨(AdicComplex.extendByZero ℓ U.ι).obj
    ((AdicComplex.constant ℓ _)⟦(-2 * (m - 1 : ℕ) : ℤ)⟧), _, hT, ?_, ?_, ⟨.refl _⟩, ?_⟩
  · exact isConstructible_extendByZero _ (isConstructible_shift isConstructible_constant _)
  · have sq := IsPullback.of_hasPullback (affinePoint w f) (AffineSpace.map PUnit.{u + 1} U.ι)
    have ha : IsAffineBundle (pullback.snd (affinePoint w f) (AffineSpace.map PUnit.{u + 1} U.ι))
        (m - 1) := fun y => by
      refine .of_isPullback sq (hf.isAffineBundleAt _ fun hy => ?_)
      refine Set.disjoint_left.1 hU.disjoint hy ⟨(AffineLine U ↘ U.toScheme) y, ?_⟩
      exact congrArg (fun g : _ ⟶ H => g y) (AffineSpace.map_over U.ι).symm
    have := (AffineSpace.map PUnit.{u + 1} U.ι).isOpenEmbedding.preirreducibleSpace
    have hK' := hK.pullback sq
    have := hK'.choose
    obtain ⟨e⟩ := hK'.nonempty_iso ha.isConstantImage
    have := AdicComplex.isIso_extendByZeroBaseChange h₂.flip
      ((AdicComplex.constant ℓ U.toScheme)⟦(-2 * (m - 1 : ℕ) : ℤ)⟧)
    refine ⟨(AdicComplex.extendByZero ℓ _).mapIso (e ≪≫ ?_) ≪≫
      asIso ((AdicComplex.extendByZeroBaseChange h₂.flip.w).app _)⟩
    exact ((shiftFunctor _ _).mapIso (AdicComplex.pullbackConstantIso ℓ _).symm) ≪≫
      ((AdicComplex.pullback ℓ (AffineLine U ↘ U.toScheme)).commShiftIso _).symm.app _
  · have sq := IsPullback.of_hasPullback w γ
    have ha := hf.isAffineBundle.of_isPullback sq
    have h0 : affinePoint (pullback.snd w γ) 0 = pullback.snd w γ ≫ lineZero Z := by
      rw [comp_affinePoint, map_zero, Category.comp_id]
    have hK' := hK.pullback (hf.isPullback_zero sq)
    rw [h0] at hK'
    have := hK'.choose
    have := IsCompactifiable.of_comp (ℓ := ℓ) (k := k) (pullback.snd w γ) (lineZero Z)
    obtain ⟨e⟩ := hK'.nonempty_iso (ha.isConstantImage.comp_of_isGood
      (.of_isClosedImmersion (lineZero Z)) ((AffineLine Z ↘ Z) ≫ γ ≫ h))
    exact ⟨(AdicComplex.pushforward ℓ _).mapIso e ≪≫ (AdicComplex.pushforwardComp' rfl).app _⟩

/-- The direct image of the triangle of `exists_triangle_linearForm` along a good morphism. -/
theorem exists_triangle_linearForm_comp (hf : IsLinearForm w f γ m) [IsClosedImmersion γ]
    [IrreducibleSpace H] [IrreducibleSpace Z] {X : Scheme.{u}} {ρ : H ⟶ X} (hρ : IsGood ℓ k ρ)
    [hX : IsOfFiniteType k X] {K : AdicComplex ℓ (AffineLine X)}
    (hK : IsConstantImage ℓ k (affinePoint w f ≫ AffineSpace.map _ ρ) K) :
    ∃ (N : AdicComplex ℓ X) (T : Triangle (AdicComplex ℓ (AffineLine X))) (_ : T ∈ distTriang _),
      N.IsConstructible ∧
      Nonempty (T.obj₁ ≅ (AdicComplex.pullback ℓ (AffineLine X ↘ X)).obj N) ∧
      Nonempty (T.obj₂ ≅ K) ∧
      Nonempty (T.obj₃ ≅ (AdicComplex.pushforward ℓ (lineZero X)).obj
        (((AdicComplex.pushforward ℓ (γ ≫ ρ)).obj (AdicComplex.constant ℓ Z))⟦(-2 * m : ℤ)⟧)) := by
  obtain ⟨x, _, _⟩ := hX.exists_locallyOfFiniteType
  have := hρ.isProper
  have := hK.choose
  have : IsOfFiniteType k H := ⟨ρ ≫ x, inferInstance, inferInstance⟩
  have sq := AffineSpace.isPullback_map (n := PUnit.{u + 1}) ρ
  have hρ' := MorphismProperty.of_isPullback (P := @IsGood ℓ _ k _) sq.flip hρ
  have : LocallyOfFiniteType (AffineSpace.map PUnit.{u + 1} ρ) :=
    MorphismProperty.of_isPullback sq.flip inferInstance
  have : QuasiCompact (AffineSpace.map PUnit.{u + 1} ρ) :=
    MorphismProperty.of_isPullback sq.flip inferInstance
  have := IsCompactifiable.of_comp (ℓ := ℓ) (k := k) (affinePoint w f)
    (AffineSpace.map PUnit.{u + 1} ρ)
  have hK₀ : IsConstantImage ℓ k (affinePoint w f) _ := ⟨this, ⟨Iso.refl _⟩⟩
  obtain ⟨e⟩ := (hK₀.comp_of_isGood hρ' ((AffineLine X ↘ X) ≫ x)).nonempty_iso hK
  obtain ⟨N, T, hT, hN, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_triangle_linearForm hf hK₀
  have := hρ.isIso_baseChange (.id_horiz ρ) sq.flip x hN
  refine ⟨_, _, (AdicComplex.pushforward ℓ (AffineSpace.map _ ρ)).map_distinguished _ hT,
    hρ.isConstructible_pushforward (.id_horiz ρ) x hN, ⟨(AdicComplex.pushforward ℓ _).mapIso e₁ ≪≫
      (asIso ((AdicComplex.baseChange sq.flip.w).app N)).symm⟩,
        ⟨(AdicComplex.pushforward ℓ _).mapIso e₂ ≪≫ e⟩, ⟨(AdicComplex.pushforward ℓ _).mapIso e₃ ≪≫
          (AdicComplex.pushforwardSquareIso ?_).app _ ≪≫ (AdicComplex.pushforward ℓ _).mapIso
            (((AdicComplex.pushforward ℓ (γ ≫ ρ)).commShiftIso _).app _)⟩⟩
  rw [affinePoint_map, affinePoint_map, comp_affinePoint, map_zero, Category.id_comp,
    Category.comp_id]

end ComparisonTheorems.GeometricCanonicalBasis
