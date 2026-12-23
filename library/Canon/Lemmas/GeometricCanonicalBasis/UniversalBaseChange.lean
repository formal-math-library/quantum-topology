import Canon.Lemmas.GeometricCanonicalBasis.BaseChangeShift
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Conservative
import Canon.Lemmas.GeometricCanonicalBasis.Generation.IsoLocus
import Canon.Lemmas.GeometricCanonicalBasis.GoodMorphism

/-!
# Complexes whose direct image commutes with every base change

Let `f : Y ⟶ X` be a morphism of schemes. We consider the complexes on `Y` whose derived direct
image along `f` commutes with every base change, and the complexes whose inverse images have this
property for all integral morphisms. The first property can be checked after an integral surjective
base change.

## Main definitions

* `AdicComplex.CommutesWithBaseChange f`: the complexes whose direct image along `f` commutes with
  every base change.
* `AdicComplex.CommutesWithIntegral`: the complexes whose inverse images have direct images along
  integral morphisms that commute with every base change.

## Main results

* `AdicComplex.commutesWithBaseChange_of_isIntegralHom`: descent along integral surjective
  morphisms.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard commShiftRightDerivedFunctorPlus

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z X' Y' : Scheme.{u}}

namespace AdicComplex

/-! ### Degrees -/

instance (f : Y ⟶ X) (K : AdicComplex ℓ Y) (n : ℤ) [K.IsGE n] :
    ((pushforward ℓ f).obj K).IsGE n :=
  isGE_rightDerivedFunctorPlus_obj _ K n

instance (f : Y ⟶ X) (K : AdicComplex ℓ X) (n : ℤ) [K.IsGE n] :
    ((pullback ℓ f).obj K).IsGE n :=
  have := isGE_rightDerivedFunctorPlus_obj (AdicSheaf.pullback ℓ f) K n
  DerivedCategory.Plus.TStructure.t.isGE_of_iso ((pullbackIso ℓ f).symm.app K) n

/-- The inverse image along a surjective quasi-compact morphism detects the degrees of complexes. -/
theorem isGE_pullback_iff (f : Y ⟶ X) [QuasiCompact f] [Surjective f] (K : AdicComplex ℓ X)
    (n : ℤ) : ((pullback ℓ f).obj K).IsGE n ↔ K.IsGE n := by
  refine ⟨fun h ↦ (plus_isGE_iff K n).2 fun i hi ↦ isZero_of_isZero_pullback ℓ (f := f) ?_,
    fun _ ↦ inferInstance⟩
  exact ((plus_isGE_iff _ n).1 h i hi).of_iso ((pullbackHomologyIso ℓ f i).app K).symm

/-! ### One morphism -/

/-- The direct image of `K` along `f` commutes with every base change. -/
structure CommutesWithBaseChange (f : Y ⟶ X) (K : AdicComplex ℓ Y) : Prop where
  isIso {X' Y' : Scheme.{u}} {g' : Y' ⟶ Y} {f' : Y' ⟶ X'} {g : X' ⟶ X} (sq : IsPullback g' f' f g) :
    IsIso ((baseChange (ℓ := ℓ) sq.w).app K)

instance (f : Y ⟶ X) :
    ObjectProperty.IsStableUnderRetracts (CommutesWithBaseChange (ℓ := ℓ) f) where
  of_retract r hK :=
    ⟨fun sq ↦ ObjectProperty.prop_of_retract (isoLocus (baseChange sq.w)) r (hK.isIso sq)⟩

instance (f : Y ⟶ X) : ObjectProperty.IsTriangulated (CommutesWithBaseChange (ℓ := ℓ) f) where
  exists_zero := ⟨_, isZero_zero _, ⟨fun sq ↦ (isoLocus (baseChange sq.w)).prop_zero⟩⟩
  isStableUnderShiftBy n :=
    ⟨fun _ hK ↦ ⟨fun sq ↦ (isoLocus (baseChange sq.w)).le_shift n _ (hK.isIso sq)⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ ⟨fun sq ↦
    (isoLocus (baseChange sq.w)).ext_of_isTriangulatedClosed₂ T hT (h₁.isIso sq) (h₃.isIso sq)⟩

open DerivedCategory.Plus.TStructure in
/-- A complex approximated in every degree by complexes whose direct images commute with base change
has the same property. -/
theorem isClosedUnderApproximation_commutesWithBaseChange (f : Y ⟶ X) :
    IsClosedUnderApproximation t (CommutesWithBaseChange (ℓ := ℓ) f) := fun K hK ↦
  ⟨fun {X' Y' g' f' g} sq ↦ by
    refine isClosedUnderApproximation_isoLocus (t := t) (baseChange sq.w) (a := 0) (fun L n _ ↦ ?_)
      (fun L n _ ↦ ?_) K fun n ↦ ?_
    · rw [sub_zero]
      have : L.IsGE n := ‹_›
      exact inferInstanceAs (((pullback ℓ g).obj ((pushforward ℓ f).obj L)).IsGE n)
    · rw [sub_zero]
      have : L.IsGE n := ‹_›
      exact inferInstanceAs (((pushforward ℓ f').obj ((pullback ℓ _).obj L)).IsGE n)
    · obtain ⟨F, G, a, b, c, hT, hG, hF⟩ := hK n
      exact ⟨F, G, a, b, c, hT, hG.isIso sq, hF⟩⟩

namespace CommutesWithBaseChange

variable {g' : Y' ⟶ Y} {f' : Y' ⟶ X'} {f : Y ⟶ X} {g : X' ⟶ X} {K : AdicComplex ℓ Y}

/-- The inverse image of a complex under a base change. -/
theorem pullback (hK : CommutesWithBaseChange f K) (sq : IsPullback g' f' f g) :
    CommutesWithBaseChange f' ((pullback ℓ g').obj K) where
  isIso {_ _ _ _ h} sq' := by
    have h₁ := hK.isIso sq
    have h₂ := hK.isIso (sq'.paste_horiz sq)
    have h₃ : IsIso ((pullbackComp' (rfl : h ≫ g = _)).hom.app ((pushforward ℓ f).obj K) ≫
        (AdicComplex.pullback ℓ h).map ((baseChange sq.w).app K) ≫
          (baseChange sq'.w).app ((AdicComplex.pullback ℓ g').obj K)) := by
      rw [← baseChange_trans rfl rfl sq.w sq'.w (sq'.paste_horiz sq).w K]
      infer_instance
    rwa [isIso_comp_left_iff, isIso_comp_left_iff] at h₃

/-- Let the direct image of `K` along `f` commute with base change. Then the direct image of `K`
along `f ≫ p` commutes with base change if and only if the direct image of `f_* K` along `p`
does. -/
theorem comp_iff (hK : CommutesWithBaseChange f K) (p : X ⟶ Z) :
    CommutesWithBaseChange (f ≫ p) K ↔ CommutesWithBaseChange p ((pushforward ℓ f).obj K) := by
  refine ⟨fun h ↦ ⟨fun {_ _ a _ _} sq ↦ ?_⟩, fun h ↦ ⟨fun sq ↦ ?_⟩⟩
  · have sq' := IsPullback.of_hasPullback f a
    have := hK.isIso sq'
    exact (isIso_baseChange_comp_iff rfl rfl sq'.w sq.w (sq'.paste_vert sq).w K).1
      (h.isIso (sq'.paste_vert sq))
  · obtain ⟨P, a, p', q', rfl, sq₁, sq₂⟩ := exists_isPullback_comp sq
    have := hK.isIso sq₂
    exact (isIso_baseChange_comp_iff rfl rfl sq₂.w sq₁.w sq.w K).2 (h.isIso sq₁)

end CommutesWithBaseChange

/-! ### All integral morphisms -/

/-- The direct images of the inverse images of `K` along integral morphisms of schemes over `B`
commute with every base change. -/
structure CommutesWithIntegral (B : Scheme.{u}) (K : AdicComplex ℓ X) : Prop where
  commutesWithBaseChange {Y Z : Scheme.{u}} (c : Y ⟶ X) (a : Y ⟶ Z) (z : Z ⟶ B) [IsIntegralHom a] :
    CommutesWithBaseChange a ((pullback ℓ c).obj K)

variable {B : Scheme.{u}}

instance : ObjectProperty.IsStableUnderRetracts (CommutesWithIntegral (ℓ := ℓ) (X := X) B) where
  of_retract r hK := ⟨fun c a z _ ↦ ObjectProperty.prop_of_retract (CommutesWithBaseChange a)
    (r.map (pullback ℓ c)) (hK.commutesWithBaseChange c a z)⟩

instance : ObjectProperty.IsTriangulated (CommutesWithIntegral (ℓ := ℓ) (X := X) B) where
  exists_zero := ⟨_, isZero_zero _, ⟨fun c a _ _ ↦ ObjectProperty.prop_zero
    (ObjectProperty.inverseImage (CommutesWithBaseChange a) (pullback ℓ c))⟩⟩
  isStableUnderShiftBy n := ⟨fun _ hK ↦ ⟨fun c a z _ ↦ ObjectProperty.le_shift
    (ObjectProperty.inverseImage (CommutesWithBaseChange a) (pullback ℓ c)) n _
      (hK.commutesWithBaseChange c a z)⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ ⟨fun c a z _ ↦
    ObjectProperty.ext_of_isTriangulatedClosed₂
      (ObjectProperty.inverseImage (CommutesWithBaseChange a) (pullback ℓ c)) T hT
        (h₁.commutesWithBaseChange c a z) (h₃.commutesWithBaseChange c a z)⟩

open DerivedCategory.Plus.TStructure in
/-- A complex approximated in every degree by complexes whose direct images along integral morphisms
commute with base change has the same property. -/
theorem isClosedUnderApproximation_commutesWithIntegral :
    IsClosedUnderApproximation t (CommutesWithIntegral (ℓ := ℓ) (X := X) B) := fun K hK ↦
  ⟨fun c a z _ ↦ (isClosedUnderApproximation_commutesWithBaseChange a).inverseImage (t' := t)
    (pullback ℓ c) (fun L n (_ : L.IsGE n) ↦ (inferInstance : ((pullback ℓ c).obj L).IsGE n)) K
      fun n ↦ by
        obtain ⟨F, G, a', b, d, hT, hG, hF⟩ := hK n
        exact ⟨F, G, a', b, d, hT, hG.commutesWithBaseChange c a z, hF⟩⟩

namespace CommutesWithIntegral

variable {K : AdicComplex ℓ X}

/-- The inverse image of a complex along an arbitrary morphism. -/
theorem pullback (hK : CommutesWithIntegral B K) (f : Y ⟶ X) :
    CommutesWithIntegral B ((pullback ℓ f).obj K) where
  commutesWithBaseChange c a z _ := ObjectProperty.prop_of_iso (CommutesWithBaseChange a)
    ((pullbackComp' (rfl : c ≫ f = _)).app K) (hK.commutesWithBaseChange (c ≫ f) a z)

/-- The direct image along an integral morphism commutes with base change. -/
theorem self (hK : CommutesWithIntegral B K) (f : X ⟶ Y) (y : Y ⟶ B) [IsIntegralHom f] :
    CommutesWithBaseChange f K :=
  ObjectProperty.prop_of_iso (CommutesWithBaseChange f) ((pullbackId ℓ).app K)
    (hK.commutesWithBaseChange (𝟙 X) f y)

/-- The direct image of a complex along an integral morphism. -/
theorem pushforward (hK : CommutesWithIntegral B K) (f : X ⟶ Y) (y : Y ⟶ B) [IsIntegralHom f] :
    CommutesWithIntegral B ((pushforward ℓ f).obj K) where
  commutesWithBaseChange c a z _ := by
    have sq := IsPullback.of_hasPullback f c
    have := (hK.self f y).isIso sq
    have : IsIntegralHom (Limits.pullback.snd f c) := MorphismProperty.of_isPullback sq ‹_›
    let e : (AdicComplex.pullback ℓ c).obj ((AdicComplex.pushforward ℓ f).obj K) ≅
        (AdicComplex.pushforward ℓ (Limits.pullback.snd f c)).obj
          ((AdicComplex.pullback ℓ (Limits.pullback.fst f c)).obj K) :=
      asIso ((baseChange sq.w).app K)
    exact ObjectProperty.prop_of_iso (CommutesWithBaseChange a) e.symm
      (((hK.commutesWithBaseChange _ _ (a ≫ z)).comp_iff a).1 (hK.commutesWithBaseChange _ _ z))

end CommutesWithIntegral

/-! ### Descent -/

section Descent

variable {S V P P' : Scheme.{u}} {h' : P' ⟶ P} {f' : P' ⟶ V} {f : P ⟶ S} {h : V ⟶ S} (s : S ⟶ B)
  (sq : IsPullback h' f' f h)

/-- The complexes on the source of a base change `f'` whose direct images along `f'` and along
integral morphisms commute with base change. -/
abbrev descentProperty (B : Scheme.{u}) (f' : P' ⟶ V) : ObjectProperty (AdicComplex ℓ P') :=
  CommutesWithIntegral B ⊓ (ObjectProperty.inverseImage (CommutesWithIntegral B)
    (pushforward ℓ f') ⊓ CommutesWithBaseChange f')

include s sq in
/-- The direct image along `f` commutes with base change on direct images along `h'`. -/
theorem commutesWithBaseChange_of_descentProperty [IsIntegralHom h] {N : AdicComplex ℓ P'}
    (hN : descentProperty B f' N) : CommutesWithBaseChange f ((pushforward ℓ h').obj N) := by
  have : IsIntegralHom h' := MorphismProperty.of_isPullback sq.flip ‹_›
  obtain ⟨h₁, h₂, h₃⟩ := hN
  rw [← (h₁.self h' (f ≫ s)).comp_iff, sq.w, h₃.comp_iff]
  exact CommutesWithIntegral.self h₂ h s

include s sq in
/-- The inverse image along `h'` of the direct image along `h'` keeps the property needed for
descent. -/
theorem descentProperty_pullback [IsIntegralHom h] {N : AdicComplex ℓ P'}
    (hN : descentProperty B f' N) :
    descentProperty B f' ((pullback ℓ h').obj ((pushforward ℓ h').obj N)) := by
  have : IsIntegralHom h' := MorphismProperty.of_isPullback sq.flip ‹_›
  have h₁ := commutesWithBaseChange_of_descentProperty s sq hN
  have := h₁.isIso sq
  let e : (pullback ℓ h).obj ((pushforward ℓ f).obj ((pushforward ℓ h').obj N)) ≅
      (pushforward ℓ f').obj ((pullback ℓ h').obj ((pushforward ℓ h').obj N)) :=
    asIso ((baseChange sq.w).app _)
  let e' : (pushforward ℓ f).obj ((pushforward ℓ h').obj N) ≅
      (pushforward ℓ h).obj ((pushforward ℓ f').obj N) := (pushforwardSquareIso sq.w).app N
  refine ⟨(hN.1.pushforward h' (f ≫ s)).pullback h', ?_, h₁.pullback sq⟩
  exact ObjectProperty.prop_of_iso (CommutesWithIntegral B)
    ((pullback ℓ h).mapIso e'.symm ≪≫ e)
      ((CommutesWithIntegral.pushforward hN.2.1 h s).pullback h)

include s sq in
/-- Let `h` be an integral surjective morphism. The direct image along `f` commutes with every base
change if the direct image along the base change of `f` along `h` does. -/
theorem commutesWithBaseChange_of_isIntegralHom [IsIntegralHom h] [Surjective h]
    {K : AdicComplex ℓ P} (hK : CommutesWithIntegral B K)
    (hf : CommutesWithBaseChange f' ((pullback ℓ h').obj K))
    (hf' : CommutesWithIntegral B ((pushforward ℓ f').obj ((pullback ℓ h').obj K))) :
    CommutesWithBaseChange f K := by
  have : IsIntegralHom h' := MorphismProperty.of_isPullback sq.flip ‹_›
  have : Surjective h' := MorphismProperty.of_isPullback sq.flip ‹_›
  obtain ⟨n, hn⟩ := K.property
  exact (isClosedUnderApproximation_commutesWithBaseChange f).prop_of_adjunction
    (t' := DerivedCategory.Plus.TStructure.t)
    (pullbackPushforwardAdjunction ℓ h') (fun L n ↦ isGE_pullback_iff h' L n)
    (fun L n (_ : L.IsGE n) ↦ (inferInstance : ((pushforward ℓ h').obj L).IsGE n))
    (Q := descentProperty B f')
    (fun N hN ↦ descentProperty_pullback s sq hN)
    (fun N hN ↦ commutesWithBaseChange_of_descentProperty s sq hN)
    ((DerivedCategory.Plus.isGE_ι_obj_iff K n).1 hn) ⟨hK.pullback h', hf', hf⟩

end Descent

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
