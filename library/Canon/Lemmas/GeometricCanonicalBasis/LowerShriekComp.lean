import Canon.Lemmas.GeometricCanonicalBasis.ExtendByZeroComp
import Canon.Lemmas.GeometricCanonicalBasis.LowerShriek

/-!
# Compositions of direct images with compact support

We show that the direct image with compact support along a composition is the composition of the
direct images with compact support.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {X Y P Q S : Scheme.{u}}

/-- Let `X` be an open subscheme of a scheme that is good over `S`. Then every morphism over `S`
from `X` to a scheme of finite type over `S` is a good morphism on an open subscheme. -/
theorem exists_isOpenImmersion_isGood {j : X ⟶ P} {p : P ⟶ S} {f : X ⟶ Q} {q : Q ⟶ S}
    [IsOpenImmersion j] (w : j ≫ p = f ≫ q) (hp : IsGood ℓ k p) [IsNoetherian S]
    [LocallyOfFiniteType q] [QuasiCompact q] :
    ∃ (T : Scheme.{u}) (c : X ⟶ T) (t : T ⟶ Q), IsOpenImmersion c ∧ IsGood ℓ k t ∧ c ≫ t = f := by
  have := hp.isProper
  have := isNoetherian_of_finiteType p
  have := isNoetherian_of_finiteType (pullback.fst p q)
  let c := pullback.lift j f w
  have h : c ≫ pullback.fst p q = j := pullback.lift_fst _ _ _
  have : IsImmersion (c ≫ pullback.fst p q) := h ▸ inferInstance
  have : IsImmersion c := .of_comp c (pullback.fst p q)
  have : TopologicalSpace.NoetherianSpace X := j.isEmbedding.isInducing.noetherianSpace
  have : QuasiCompact c := quasiCompact_of_noetherianSpace_source c
  refine ⟨c.image, c.toImage, c.imageι ≫ pullback.snd p q, inferInstance, ?_, ?_⟩
  · exact MorphismProperty.comp_mem (@IsGood ℓ _ k _) _ _ (.of_isClosedImmersion _)
      (MorphismProperty.of_isPullback (P := @IsGood ℓ _ k _) (IsPullback.of_hasPullback p q) hp)
  · rw [Scheme.Hom.toImage_imageι_assoc, pullback.lift_snd]

/-- A morphism `f` is compactifiable if a composition `f ≫ g` is. -/
theorem IsCompactifiable.of_comp (f : X ⟶ Y) (g : Y ⟶ S) [LocallyOfFiniteType g] [QuasiCompact g]
    [h : IsCompactifiable ℓ k (f ≫ g)] : IsCompactifiable ℓ k f := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  obtain ⟨P, j, p, _, _, hp, w⟩ := h.nonempty_compactification.some
  have := isNoetherian_of_finiteType s
  have := isNoetherian_of_finiteType g
  obtain ⟨T, c, t, _, ht, hc⟩ := exists_isOpenImmersion_isGood w hp
  have := ht.isProper
  have := isNoetherian_of_finiteType t
  exact ⟨⟨⟨T, c, t, ‹_›, inferInstance, ht, hc⟩⟩, g ≫ s, inferInstance, inferInstance⟩

section

variable {T T' : Scheme.{u}} {c : X ⟶ T} {c' : X ⟶ T'} {i : T' ⟶ T} {t' : T' ⟶ Y} {t : T ⟶ Q}
  {j : Y ⟶ Q} {q : Q ⟶ S} {r : T ⟶ S} [IsOpenImmersion j] [QuasiCompact j] [IsOpenImmersion i]
  [QuasiCompact i] [IsOpenImmersion c] [QuasiCompact c] [IsOpenImmersion c'] [QuasiCompact c']
  (sq : IsPullback i t' t j) (h : c' ≫ i = c) (h' : t ≫ q = r)

/-- The map from the composition of two direct images of extensions by zero to the direct image of
an extension by zero. -/
noncomputable def AdicComplex.extendByZeroPushforwardComp :
    (extendByZero ℓ c' ⋙ pushforward ℓ t') ⋙ extendByZero ℓ j ⋙ pushforward ℓ q ⟶
      extendByZero ℓ c ⋙ pushforward ℓ r :=
  Functor.whiskerLeft (extendByZero ℓ c') (Functor.whiskerRight (exchange sq) (pushforward ℓ q)) ≫
    Functor.whiskerRight (extendByZeroComp' h).hom (pushforward ℓ t ⋙ pushforward ℓ q) ≫
      Functor.whiskerLeft (extendByZero ℓ c) (pushforwardComp' h').hom

/-- The map `extendByZeroPushforwardComp` is an isomorphism on constructible complexes if `t` is
good. -/
theorem AdicComplex.isIso_extendByZeroPushforwardComp (ht : IsGood ℓ k t) (s : Q ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] {K : AdicComplex ℓ X} (hK : K.IsConstructible) :
    IsIso ((extendByZeroPushforwardComp sq h h').app K) := by
  have := isIso_exchange sq ht s (isConstructible_extendByZero c' hK)
  rw [extendByZeroPushforwardComp, NatTrans.comp_app, NatTrans.comp_app]
  exact IsIso.comp_isIso' (inferInstanceAs (IsIso ((pushforward ℓ q).map ((exchange sq).app _))))
    inferInstance

end

/-- Compactifications of `f`, `g` and `f ≫ g` that fit together show that the direct images with
compact support compose. -/
theorem nonempty_restrictConstructible_iso {f : X ⟶ Y} {g : Y ⟶ S} [IsCompactifiable ℓ k f]
    [IsCompactifiable ℓ k g] [h : IsCompactifiable ℓ k (f ≫ g)] (a : Compactification ℓ k f)
    (b : Compactification ℓ k g) (c : Compactification ℓ k (f ≫ g)) {i : a.scheme ⟶ c.scheme}
    {t : c.scheme ⟶ b.scheme} [IsOpenImmersion i] [QuasiCompact i] (sq : IsPullback i a.π t b.ι)
    (h₁ : a.ι ≫ i = c.ι) (h₂ : t ≫ b.π = c.π) (ht : IsGood ℓ k t) :
    Nonempty (restrictConstructible (a.lowerShriek ⋙ b.lowerShriek) ≅
      restrictConstructible c.lowerShriek) := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  have := b.isGood.isProper
  exact ⟨restrictConstructibleIso (AdicComplex.extendByZeroPushforwardComp sq h₁ h₂) fun K hK ↦
    AdicComplex.isIso_extendByZeroPushforwardComp sq h₁ h₂ ht (b.π ≫ s) hK⟩

/-- For each compactification of `g` there are compactifications of `f` and `f ≫ g` whose direct
images with compact support compose. -/
theorem exists_nonempty_restrictConstructible_iso {f : X ⟶ Y} {g : Y ⟶ S} [IsCompactifiable ℓ k f]
    [IsCompactifiable ℓ k g] [h : IsCompactifiable ℓ k (f ≫ g)] (b : Compactification ℓ k g) :
    ∃ (a : Compactification ℓ k f) (c : Compactification ℓ k (f ≫ g)),
      Nonempty (restrictConstructible (a.lowerShriek ⋙ b.lowerShriek) ≅
        restrictConstructible c.lowerShriek) := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  obtain ⟨P, a, p, _, _, hp, w⟩ := h.nonempty_compactification.some
  have := isNoetherian_of_finiteType s
  have := b.isGood.isProper
  have := isNoetherian_of_finiteType b.π
  obtain ⟨T, c, t, _, ht, hc⟩ := exists_isOpenImmersion_isGood (f := f ≫ b.ι) (q := b.π)
    (by rw [w, Category.assoc, b.ι_π]) hp
  have := ht.isProper
  have := isNoetherian_of_finiteType t
  have sq := IsPullback.of_hasPullback t b.ι
  have := isNoetherian_of_finiteType (pullback.fst t b.ι)
  have h₁ : pullback.lift c f hc ≫ pullback.fst t b.ι = c := pullback.lift_fst _ _ _
  have : IsOpenImmersion (pullback.lift c f hc ≫ pullback.fst t b.ι) := by rwa [h₁]
  have : IsOpenImmersion (pullback.lift c f hc) := .of_comp _ (pullback.fst t b.ι)
  exact ⟨⟨_, pullback.lift c f hc, pullback.snd t b.ι, ‹_›, inferInstance,
      MorphismProperty.of_isPullback (P := @IsGood ℓ _ k _) sq ht, pullback.lift_snd _ _ _⟩,
    ⟨T, c, t ≫ b.π, ‹_›, inferInstance, MorphismProperty.comp_mem (@IsGood ℓ _ k _) _ _ ht b.isGood,
      by rw [reassoc_of% hc, b.ι_π]⟩, nonempty_restrictConstructible_iso _ _ _ sq h₁ rfl ht⟩

/-- The direct image with compact support along a composition is the composition of the direct
images with compact support. -/
theorem nonempty_lowerShriek_comp_iso (f : X ⟶ Y) (g : Y ⟶ S) [IsCompactifiable ℓ k f]
    [hg : IsCompactifiable ℓ k g] [IsCompactifiable ℓ k (f ≫ g)] :
    Nonempty (restrictConstructible (AdicComplex.lowerShriek ℓ k (f ≫ g)) ≅
      restrictConstructible (AdicComplex.lowerShriek ℓ k f) ⋙
        restrictConstructible (AdicComplex.lowerShriek ℓ k g)) := by
  obtain ⟨b⟩ := hg.nonempty_compactification
  obtain ⟨a, c, ⟨e⟩⟩ := exists_nonempty_restrictConstructible_iso (f := f) b
  obtain ⟨e₁⟩ := a.nonempty_lowerShriek_iso
  obtain ⟨e₂⟩ := b.nonempty_lowerShriek_iso
  obtain ⟨e₃⟩ := c.nonempty_lowerShriek_iso
  exact ⟨e₃ ≪≫ e.symm ≪≫ restrictConstructibleComp _ _ ≪≫ (NatIso.hcomp e₁ e₂).symm⟩

end ComparisonTheorems.GeometricCanonicalBasis
