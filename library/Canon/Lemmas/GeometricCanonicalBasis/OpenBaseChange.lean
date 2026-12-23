import Canon.Lemmas.GeometricCanonicalBasis.Recollement.BaseChange

/-!
# Base change to open subschemes

The derived direct image commutes with the restriction to quasi-compact open subschemes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y U V : Scheme.{u}} {j' : V ⟶ Y} {f' : V ⟶ U} {f : Y ⟶ X}
  {j : U ⟶ X} [IsOpenImmersion j] [QuasiCompact j] (sq : IsPullback j' f' f j)

namespace AdicComplex

include sq

/-- If a complex vanishes over an open subscheme, then so does its direct image. -/
theorem isZero_pullback_pushforward_of_isPullback {K : AdicComplex ℓ Y}
    (hK : IsZero ((pullback ℓ j').obj K)) :
    IsZero ((pullback ℓ j).obj ((pushforward ℓ f).obj K)) := by
  obtain ⟨Z, i, _, h⟩ := exists_isCompl_range j
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip ‹_›
  have : QuasiCompact j' := MorphismProperty.of_isPullback sq.flip ‹_›
  have sq' := IsPullback.of_hasPullback f i
  have := (isRecollement (isCompl_of_isPullback sq'.flip sq.flip h)).isIso_unit_app hK
  exact ((isRecollement h).isZero_obj _).of_iso ((pullback ℓ j).mapIso ((pushforward ℓ f).mapIso
    (asIso ((pullbackPushforwardAdjunction ℓ (Limits.pullback.fst f i)).unit.app K)) ≪≫
      (pushforwardSquareIso sq'.w).app _))

/-- The direct image commutes with the restriction to a quasi-compact open subscheme. -/
theorem isIso_baseChange_of_isOpenImmersion (K : AdicComplex ℓ Y) :
    IsIso ((baseChange sq.w).app K) := by
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip ‹_›
  have : QuasiCompact j' := MorphismProperty.of_isPullback sq.flip ‹_›
  let adj := pullbackPushforwardAdjunction ℓ j
  have : IsIso ((pullback ℓ j).map ((pushforward ℓ f).map
      ((pullbackPushforwardAdjunction ℓ j').unit.app K))) := by
    obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle₁
      ((pullbackPushforwardAdjunction ℓ j').unit.app K)
    exact (Triangle.isZero₁_iff_isIso₂ _
      ((pushforward ℓ f ⋙ pullback ℓ j).map_distinguished _ hT)).1
        (isZero_pullback_pushforward_of_isPullback sq (isZero_fibre _ hT))
  have h := congrArg (pullback ℓ j).map (unit_app_comp_map_mate_app
    (pullbackPushforwardAdjunction ℓ j') adj (pushforwardSquareIso sq.w).hom K)
  rw [← baseChange_eq, Functor.map_comp, Functor.map_comp] at h
  have : IsIso ((pullback ℓ j).map (adj.unit.app ((pushforward ℓ f).obj K)) ≫
      (pullback ℓ j).map ((pushforward ℓ j).map ((baseChange sq.w).app K))) := by
    rw [h]
    infer_instance
  have : IsIso ((pullback ℓ j).map ((pushforward ℓ j).map ((baseChange sq.w).app K))) :=
    IsIso.of_isIso_comp_left ((pullback ℓ j).map (adj.unit.app ((pushforward ℓ f).obj K))) _
  rw [← isIso_comp_left_iff (adj.counit.app ((pullback ℓ j).obj ((pushforward ℓ f).obj K)))]
  exact (congrArg IsIso (adj.counit.naturality ((baseChange sq.w).app K))).mp
    (IsIso.comp_isIso' ‹_› inferInstance)

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
