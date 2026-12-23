import Canon.Lemmas.GeometricCanonicalBasis.Duality.DirectSum
import Canon.Lemmas.GeometricCanonicalBasis.LowerShriek
import Canon.Lemmas.GeometricCanonicalBasis.TraceAdjunction
import Canon.Lemmas.GeometricCanonicalBasis.ZeroSectionComplement

/-!
# Duality for direct images with compact support

Let `p : P ⟶ S` be a good morphism with a trace: a shift of every complex `N` is a direct summand of
the direct image of its inverse image, and the projections give bijections between the morphisms
`K ⟶ p^* N` and the morphisms from `p_* K` to the shift of `N`. We show that the direct image with
compact support along the restriction `f` of `p` to an open subscheme is left adjoint to a shift of
the inverse image along `f`, on constructible complexes.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {X P S : Scheme.{u}}

/-- If the direct image along a good morphism `p : P ⟶ S` is left adjoint to a twist of the inverse
image, then so is the direct image with compact support along the restriction of `p` to an open
subscheme. -/
theorem nonempty_lowerShriek_adjunction {j : X ⟶ P} {p : P ⟶ S} {f : X ⟶ S} [IsOpenImmersion j]
    [QuasiCompact j] (w : j ≫ p = f) (hp : IsGood ℓ k p) [IsCompactifiable ℓ k f]
    [KeepsConstructible (AdicComplex.pushforward ℓ p)]
    {T : ConstructibleComplex ℓ S ⥤ ConstructibleComplex ℓ S}
    (adj : restrictConstructible (AdicComplex.pushforward ℓ p) ⊣
      T ⋙ restrictConstructible (AdicComplex.pullback ℓ p)) :
    Nonempty (restrictConstructible (AdicComplex.lowerShriek ℓ k f) ⊣
      T ⋙ restrictConstructible (AdicComplex.pullback ℓ f)) := by
  obtain ⟨e⟩ := Compactification.nonempty_lowerShriek_iso (f := f) ⟨P, j, p, ‹_›, ‹_›, hp, w⟩
  let e' : restrictConstructible (AdicComplex.pullback ℓ f) ≅
      restrictConstructible (AdicComplex.pullback ℓ p ⋙ AdicComplex.pullback ℓ j) :=
    restrictConstructibleIso (AdicComplex.pullbackComp' w).hom fun _ _ ↦ inferInstance
  exact ⟨(((restrictConstructibleAdjunction (AdicComplex.extendByZeroAdjunction ℓ j)).comp
    adj).ofNatIsoLeft e.symm).ofNatIsoRight (Functor.isoWhiskerLeft T e'.symm)⟩

/-- The trace of a good morphism gives an adjunction. -/
theorem nonempty_pushforward_adjunction {p : P ⟶ S}
    [KeepsConstructible (AdicComplex.pushforward ℓ p)] [TopologicalSpace.NoetherianSpace S] (n : ℤ)
    (ξ : shiftFunctor (AdicComplex ℓ S) (-n) ⟶
      AdicComplex.pullback ℓ p ⋙ AdicComplex.pushforward ℓ p)
    (h : ∀ N : ConstructibleComplex ℓ S, IsDirectSum
      ((AdicComplex.pullbackPushforwardAdjunction ℓ p).unit.app N.obj) (ξ.app N.obj))
    (h' : ∀ (K : ConstructibleComplex ℓ P) (N : ConstructibleComplex ℓ S),
      Function.Bijective fun a : K.obj ⟶ (AdicComplex.pullback ℓ p).obj N.obj ↦
        (AdicComplex.pushforward ℓ p).map a ≫ directSumSnd
          ((AdicComplex.pullbackPushforwardAdjunction ℓ p).unit.app N.obj) (ξ.app N.obj)) :
    Nonempty (restrictConstructible (AdicComplex.pushforward ℓ p) ⊣
      shiftFunctor (ConstructibleComplex ℓ S) n ⋙
        restrictConstructible (AdicComplex.pullback ℓ p)) := by
  let T := shiftEquiv' (ConstructibleComplex ℓ S) (-n) n (neg_add_cancel n)
  let ι := ObjectProperty.ι (AdicComplex.IsConstructible (ℓ := ℓ) (X := S))
  let s (N : ConstructibleComplex ℓ S) := directSumSnd
    ((AdicComplex.pullbackPushforwardAdjunction ℓ p).unit.app N.obj) (ξ.app N.obj)
  let τ : restrictConstructible (AdicComplex.pullback ℓ p) ⋙
      restrictConstructible (AdicComplex.pushforward ℓ p) ⟶ T.functor :=
    { app N := ObjectProperty.homMk (s N ≫ (ι.commShiftIso (-n)).inv.app N)
      naturality N N' f := ObjectProperty.hom_ext _ (by
        have h₁ := comp_directSumSnd_eq _ _
          ((AdicComplex.pullbackPushforwardAdjunction ℓ p).unit.app N'.obj) (ξ.app N'.obj)
          ((AdicComplex.pullbackPushforwardAdjunction ℓ p).unit.naturality f.hom).symm
          (ξ.naturality f.hom).symm
        have h₂ := (ι.commShiftIso (-n)).inv.naturality f
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
          ((Category.assoc _ _ _).trans ((congrArg (s N ≫ ·) h₂).trans
            (Category.assoc _ _ _).symm)))) }
  refine ⟨adjunctionOfTrace T τ fun K N ↦ ?_⟩
  rw [← Function.Bijective.of_comp_iff' (ObjectProperty.fullyFaithfulι _).homEquiv.bijective]
  have h₀ : Function.Bijective
      fun a : K ⟶ (restrictConstructible (AdicComplex.pullback ℓ p)).obj N ↦ a.hom :=
    (ObjectProperty.fullyFaithfulι _).homEquiv.bijective
  have h₁ := (((ι.commShiftIso (-n)).symm.app N).homToEquiv.bijective.comp (h' K N)).comp h₀
  refine (congrArg Function.Bijective (funext fun a ↦ ?_)).mpr h₁
  exact (Category.assoc ((AdicComplex.pushforward ℓ p).map a.hom) (s N)
    ((ι.commShiftIso (-n)).inv.app N)).symm

section FullyFaithful

variable {f : X ⟶ S} (h : ∀ K : ConstructibleComplex ℓ S,
  IsIso ((AdicComplex.pullbackPushforwardAdjunction ℓ f).unit.app K.obj))

include h

/-- The inverse image is fully faithful on constructible complexes if they do not change under
inverse and direct image. -/
theorem nonempty_fullyFaithful_pullback :
    Nonempty (restrictConstructible (AdicComplex.pullback ℓ f)).FullyFaithful := by
  refine (Functor.FullyFaithful.nonempty_iff_map_bijective _).2 fun K L ↦ ?_
  have := h L
  rw [← Function.Bijective.of_comp_iff' (ObjectProperty.fullyFaithfulι _).homEquiv.bijective]
  have h₁ : Function.Bijective ((AdicComplex.pullback ℓ f).map : (K.obj ⟶ L.obj) → _) :=
    isFullyFaithfulAt_of_isIso_unit K.obj
  exact h₁.comp ((ObjectProperty.fullyFaithfulι _).homEquiv (X := K) (Y := L)).bijective

/-- If moreover a shift of the inverse image is right adjoint to the direct image with compact
support, then the composition of both is a shift. -/
theorem nonempty_pullback_lowerShriek_iso [IsCompactifiable ℓ k f]
    [TopologicalSpace.NoetherianSpace S] (n : ℤ)
    (adj : restrictConstructible (AdicComplex.lowerShriek ℓ k f) ⊣
      shiftFunctor (ConstructibleComplex ℓ S) n ⋙
        restrictConstructible (AdicComplex.pullback ℓ f)) :
    Nonempty (restrictConstructible (AdicComplex.pullback ℓ f) ⋙
      restrictConstructible (AdicComplex.lowerShriek ℓ k f) ≅ shiftFunctor _ (-n)) := by
  obtain ⟨h'⟩ := nonempty_fullyFaithful_pullback h
  have := h'.full
  have := h'.faithful
  have : IsIso adj.counit := inferInstance
  exact ⟨(Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight
    (shiftFunctorCompIsoId _ (-n) n (neg_add_cancel n)).symm _ ≪≫
      Functor.isoWhiskerLeft (shiftFunctor _ (-n)) (asIso adj.counit) ≪≫ Functor.rightUnitor _⟩

end FullyFaithful

end ComparisonTheorems.GeometricCanonicalBasis
