import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Inversion
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Iteration
import Canon.Lemmas.GeometricCanonicalBasis.LowerShriekConstant

/-!
# The Fourier transform in several variables

The Fourier transforms in single coordinates of an affine space compose to a transform in several
coordinates. We collect the properties of these compositions.

## Main definitions

* `ConstructibleComplex.IsTransform`: the properties of a composition of Fourier transforms.

## Main results

* `ConstructibleComplex.exists_isTransform`: the transform in several coordinates.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis.ConstructibleComplex

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k] [NeZero (ℓ : k)]

section Transform

variable {X : Scheme.{u}} [IsOfFiniteType k X] [NoetherianSpace (AffineLine X)]

variable (k) in
/-- The properties of a composition of `n` Fourier transforms. -/
structure IsTransform (n : ℕ)
    (G : ConstructibleComplex ℓ (AffineLine X) ⥤ ConstructibleComplex ℓ (AffineLine X)) : Prop where
  exists_commShift : ∃ _ : G.CommShift ℤ, G.IsTriangulated
  linear : G.Linear (PadicAlgCl ℓ)
  zeroIntegral_obj {K : ConstructibleComplex ℓ (AffineLine X)} :
    zeroIntegral ℓ k X K → zeroIntegral ℓ k X (G.obj K)
  essImage_obj (N : ConstructibleComplex ℓ X) :
    (lineUpper ℓ k X).essImage (G.obj ((lineUpper ℓ k X).obj N))
  bijective_map {K K' : ConstructibleComplex ℓ (AffineLine X)} : zeroIntegral ℓ k X K →
    zeroIntegral ℓ k X K' → Function.Bijective (G.map : (K ⟶ K') → _)
  isStoutIn_iff {K : ConstructibleComplex ℓ (AffineLine X)} : zeroIntegral ℓ k X K →
    (IsStoutIn (zeroIntegral ℓ k X) (supportLE ℓ _) ((G.obj K)⟦(n : ℤ)⟧) ↔
      IsStoutIn (zeroIntegral ℓ k X) (supportLE ℓ _) K)

/-- The identity is the composition of no transforms. -/
theorem isTransform_id : IsTransform (ℓ := ℓ) (X := X) k 0 (𝟭 _) where
  exists_commShift := ⟨inferInstance, inferInstance⟩
  linear := inferInstance
  zeroIntegral_obj := id
  essImage_obj N := Functor.obj_mem_essImage _ N
  bijective_map _ _ := Function.bijective_id
  isStoutIn_iff _ := ⟨.of_iso ((shiftFunctorZero _ ℤ).app _),
    .of_iso ((shiftFunctorZero _ ℤ).symm.app _)⟩

/-- Compositions of transforms. -/
theorem IsTransform.comp [NoetherianSpace X] {m n : ℕ}
    {F G : ConstructibleComplex ℓ (AffineLine X) ⥤ ConstructibleComplex ℓ (AffineLine X)}
    (hF : IsTransform k m F) (hG : IsTransform k n G) : IsTransform k (n + m) (F ⋙ G) := by
  obtain ⟨_, _⟩ := hF.exists_commShift
  obtain ⟨_, _⟩ := hG.exists_commShift
  have := hF.linear
  have := hG.linear
  refine ⟨⟨inferInstance, inferInstance⟩, inferInstance,
    fun hK ↦ hG.zeroIntegral_obj (hF.zeroIntegral_obj hK), fun N ↦ ?_, fun hK hK' ↦
      (hG.bijective_map (hF.zeroIntegral_obj hK) (hF.zeroIntegral_obj hK')).comp
        (hF.bijective_map hK hK'), fun {K} hK ↦ ?_⟩
  · obtain ⟨N', ⟨e⟩⟩ := hF.essImage_obj N
    exact (lineUpper ℓ k X).essImage.prop_of_iso (G.mapIso e) (hG.essImage_obj N')
  · let e : ((F ⋙ G).obj K)⟦((n + m : ℕ) : ℤ)⟧ ≅ (G.obj ((F.obj K)⟦(m : ℤ)⟧))⟦(n : ℤ)⟧ :=
      (shiftFunctorAdd' _ (m : ℤ) n (n + m : ℕ) (by push_cast; ring)).app _ ≪≫
        (shiftFunctor _ (n : ℤ)).mapIso ((G.commShiftIso (m : ℤ)).symm.app (F.obj K))
    rw [← hF.isStoutIn_iff hK, ← hG.isStoutIn_iff
      ((zeroIntegral ℓ k X).le_shift _ _ (hF.zeroIntegral_obj hK))]
    exact ⟨.of_iso e, .of_iso e.symm⟩

end Transform

section

variable {J : Type u} [Finite J] [DecidableEq J] {S T : Scheme.{u}} [IsOfFiniteType k S]

omit [Finite J] [IsOfFiniteType k S] in
/-- The twists are morphisms over the base. -/
theorem twist_over (j : J) (c : ℤ) : twist (S := S) j c ≫
    AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S) ≫ AffineLine 𝔸(J; S) ↘ 𝔸(J; S) ≫
      𝔸(J; S) ↘ S = AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S) ≫
        AffineLine 𝔸(J; S) ↘ 𝔸(J; S) ≫ 𝔸(J; S) ↘ S := by
  simp only [twist, AffineSpace.homOfVector_over_assoc, replaceCoord, AffineSpace.homOfVector_over,
    Category.assoc]

/-- The transform of the direct image with compact support of the constant sheaf along `g` is the
direct image with compact support of the constant sheaf along the twist of `g`. -/
theorem isConstantImage_fourier {c d : ℤ} (h : c + d = 0) (j : J) {g : T ⟶ AffineLine 𝔸(J; S)}
    {K : ConstructibleComplex ℓ (AffineLine 𝔸(J; S))} (hK : IsConstantImage ℓ k g K.obj)
    [IsCompactifiable ℓ k (g ≫ AffineLine 𝔸(J; S) ↘ 𝔸(J; S) ≫ 𝔸(J; S) ↘ S)] :
    IsConstantImage ℓ k (AffineSpace.map _ g ≫ twist j c ≫
        AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S))
      ((fourier ℓ k j d).obj K).obj ∧
    IsCompactifiable ℓ k ((AffineSpace.map PUnit.{u + 1} g ≫ twist j c ≫
      AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) ≫
        AffineLine 𝔸(J; S) ↘ 𝔸(J; S) ≫ 𝔸(J; S) ↘ S) := by
  obtain rfl : c = -d := by omega
  have h₀ : IsCompactifiable ℓ k ((AffineSpace.map PUnit.{u + 1} g ≫ twist j (-d) ≫
      AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) ≫
        AffineLine 𝔸(J; S) ↘ 𝔸(J; S) ≫ 𝔸(J; S) ↘ S) := by
    rw [Category.assoc, Category.assoc, twist_over, AffineSpace.map_over_assoc]
    infer_instance
  refine ⟨?_, h₀⟩
  have := IsCompactifiable.of_comp (ℓ := ℓ) (k := k) (AffineSpace.map PUnit.{u + 1} g ≫
    twist j (-d) ≫ AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S))
      (AffineLine 𝔸(J; S) ↘ 𝔸(J; S) ≫ 𝔸(J; S) ↘ S)
  obtain ⟨_, ⟨e⟩⟩ := hK
  let F := fourier ℓ k (S := S) j d
  let e' : (lowerShriek ℓ k g).obj (constructibleConstant T) ≅ K :=
    ObjectProperty.isoMk _ e
  exact ⟨this, ⟨(AdicComplex.lowerShriek ℓ k _).mapIso (AdicComplex.pullbackConstantIso ℓ _).symm ≪≫
    (ObjectProperty.ι _).mapIso ((lowerShriekFourierIso ℓ k j d g).symm.app
      (constructibleConstant T) ≪≫ F.mapIso e')⟩⟩

/-- The Fourier transform in one coordinate. -/
theorem isTransform_fourier [NoetherianSpace 𝔸(J; S)] [NoetherianSpace (AffineLine 𝔸(J; S))]
    [NoetherianSpace (AffineLine (AffineLine 𝔸(J; S)))] (j : J) {c : ℤ} (hc : IsUnit c) :
    IsTransform k 1 (fourier ℓ k (S := S) j c) where
  exists_commShift := ⟨inferInstance, inferInstance⟩
  linear := inferInstance
  zeroIntegral_obj := isZero_lowerShriek_fourier ℓ k j c
  essImage_obj N := ⟨_, ⟨((lineUpperFourierIso ℓ k j c).app N).symm⟩⟩
  bijective_map := bijective_map_fourier ℓ k j hc
  isStoutIn_iff := isStoutIn_fourier_iff ℓ k j hc

/-- The transform in the coordinates `ι q` takes the direct image with compact support of the
constant sheaf along a morphism to the one along the twist of this morphism. -/
theorem exists_isTransform [NoetherianSpace 𝔸(J; S)] [NoetherianSpace (AffineLine 𝔸(J; S))]
    [NoetherianSpace (AffineLine (AffineLine 𝔸(J; S)))] (P : Type u) [Fintype P] {ι : P → J}
    (hι : ι.Injective) : ∃ G : ConstructibleComplex ℓ (AffineLine 𝔸(J; S)) ⥤
        ConstructibleComplex ℓ (AffineLine 𝔸(J; S)), IsTransform k (Fintype.card P) G ∧
      ∀ {T T' : Scheme.{u}} (g : T ⟶ AffineLine 𝔸(J; S)) (p : T' ⟶ T) (ξ : P → Γ(T', ⊤)),
        IsIso (AffineSpace.homOfVector p ξ) →
        IsCompactifiable ℓ k (g ≫ AffineLine 𝔸(J; S) ↘ 𝔸(J; S) ≫ 𝔸(J; S) ↘ S) →
        ∀ K, IsConstantImage ℓ k g K.obj →
          IsConstantImage ℓ k (twistPoint ι 1 (p ≫ g) ξ) (G.obj K).obj := by
  obtain ⟨G, hG, h⟩ := exists_functor_twistPoint (c := 1)
    (R := fun {T} (g : T ⟶ AffineLine 𝔸(J; S)) (K : ConstructibleComplex ℓ _) ↦
      IsConstantImage ℓ k g K.obj ∧
        IsCompactifiable ℓ k (g ≫ AffineLine 𝔸(J; S) ↘ 𝔸(J; S) ≫ 𝔸(J; S) ↘ S))
    (by
      rintro T T' e _ g K ⟨hK, hg⟩
      refine ⟨hK.isIso_comp e, ?_⟩
      rw [Category.assoc]
      infer_instance)
    (F := fun j ↦ fourier ℓ k j (-1)) (by
      rintro T j g K ⟨hK, hg⟩
      exact isConstantImage_fourier (add_neg_cancel 1) j hK)
    isTransform_id (fun n j G hG ↦ (isTransform_fourier j isUnit_one.neg).comp hG) P hι
  exact ⟨G, hG, fun g p ξ hp hg K hK ↦ (h g p ξ hp K ⟨hK, hg⟩).1⟩

end

end ComparisonTheorems.GeometricCanonicalBasis.ConstructibleComplex
