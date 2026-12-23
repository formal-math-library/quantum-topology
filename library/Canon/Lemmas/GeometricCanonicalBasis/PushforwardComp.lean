import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedPlus
import Canon.FurtherNotions.GeometricCanonicalBasis.AdicSheaf

/-!
# Direct images along compositions of morphisms of schemes

The direct image of sheaves of `ℚ̄_ℓ`-modules along a composition is the composition of the direct
images. The derived direct image is a triangulated functor, and the derived direct image along
`g ≫ f` is the composition of the derived direct images if the direct image along `g` preserves
injective objects.
-/

universe w v v₁ u₁ u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

/-- The direct image of sheaves of modules along a functor that is isomorphic to the identity is the
identity. -/
noncomputable def pushforwardIsoId {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {F : C ⥤ C} [F.IsContinuous J J] (e : F ≅ 𝟭 C)
    (φ : R ⟶ (F.sheafPushforwardContinuous RingCat.{w} J J).obj R)
    (h : ∀ U, R.obj.map (e.hom.app U).op = φ.hom.app (op U)) :
    SheafOfModules.pushforward.{v} φ ≅ 𝟭 (SheafOfModules.{v} R) :=
  (SheafOfModules.pushforwardCongr₂ (F := F) (G := 𝟭 C) (𝟙 R) e (ψ := φ) (by
    ext U : 3
    exact (Category.id_comp _).trans (h U.unop))).symm ≪≫ SheafOfModules.pushforwardId R

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y Z : Scheme.{u}}

section Sheaf

set_option backward.isDefEq.respectTransparency false in
/-- The base change along the identity is the identity. -/
noncomputable def proEtBaseChangeId : proEtBaseChange (𝟙 X) ≅ 𝟭 X.ProEt :=
  NatIso.ofComponents (fun U ↦ MorphismProperty.Over.isoMk (asIso (pullback.fst U.hom (𝟙 X)))
    (by simp [pullback.condition]; rfl)) fun {U V} g ↦
      MorphismProperty.Over.Hom.ext (isPullback_proEtBaseChangeFst (𝟙 X) g).w

set_option backward.isDefEq.respectTransparency false in
/-- The base change along a composition is the composition of the base changes. -/
noncomputable def proEtBaseChangeComp (g : Z ⟶ Y) (f : Y ⟶ X) :
    proEtBaseChange (g ≫ f) ≅ proEtBaseChange f ⋙ proEtBaseChange g :=
  MorphismProperty.Over.pullbackComp g f

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `proEtBaseChangeComp` is compatible with the projections. -/
theorem proEtBaseChangeComp_hom_app_left_fst_fst (g : Z ⟶ Y) (f : Y ⟶ X) (U : X.ProEt) :
    ((proEtBaseChangeComp g f).hom.app U).left ≫ proEtBaseChangeFst g ((proEtBaseChange f).obj U) ≫
      proEtBaseChangeFst f U = proEtBaseChangeFst (g ≫ f) U :=
  MorphismProperty.Over.pullbackComp_left_fst_fst g f U

/-- The direct image along the identity is the identity. -/
noncomputable def AdicSheaf.pushforwardId : AdicSheaf.pushforward ℓ (𝟙 X) ≅ 𝟭 (AdicSheaf ℓ X) :=
  pushforwardIsoId proEtBaseChangeId _ fun _ ↦ rfl

/-- The direct image along a composition is the composition of the direct images. -/
noncomputable def AdicSheaf.pushforwardComp (g : Z ⟶ Y) (f : Y ⟶ X) :
    AdicSheaf.pushforward ℓ g ⋙ AdicSheaf.pushforward ℓ f ≅ AdicSheaf.pushforward ℓ (g ≫ f) :=
  letI := CategoryTheory.Functor.isContinuous_comp (proEtBaseChange f) (proEtBaseChange g)
    (Scheme.ProEt.topology X) (Scheme.ProEt.topology Y) (Scheme.ProEt.topology Z)
  SheafOfModules.pushforwardComp (coefficientMap ℓ f) (coefficientMap ℓ g) ≪≫
    SheafOfModules.pushforwardCongr₂ _ (proEtBaseChangeComp g f) (by
      ext U s
      refine ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ ?_))
      exact congrArg s.down.1 (congrArg (fun h ↦ h.base.hom x)
        (proEtBaseChangeComp_hom_app_left_fst_fst g f U.unop)))

/-- The inverse image along a composition is the composition of the inverse images. -/
noncomputable def AdicSheaf.pullbackComp (g : Z ⟶ Y) (f : Y ⟶ X) :
    AdicSheaf.pullback ℓ f ⋙ AdicSheaf.pullback ℓ g ≅ AdicSheaf.pullback ℓ (g ≫ f) :=
  (((AdicSheaf.pullbackPushforwardAdjunction ℓ f).comp
    (AdicSheaf.pullbackPushforwardAdjunction ℓ g)).ofNatIsoRight
      (AdicSheaf.pushforwardComp ℓ g f)).leftAdjointUniq
        (AdicSheaf.pullbackPushforwardAdjunction ℓ (g ≫ f))

end Sheaf

section Complex

/-- The derived direct image commutes with shifts. -/
noncomputable instance (f : Y ⟶ X) : (AdicComplex.pushforward ℓ f).CommShift ℤ :=
  commShiftRightDerivedFunctorPlus (AdicSheaf.pushforward ℓ f)

/-- The derived direct image is triangulated. -/
instance (f : Y ⟶ X) : (AdicComplex.pushforward ℓ f).IsTriangulated :=
  isTriangulated_rightDerivedFunctorPlus (AdicSheaf.pushforward ℓ f)

/-- The derived direct image along the identity is the identity. -/
noncomputable def AdicComplex.pushforwardId :
    AdicComplex.pushforward ℓ (𝟙 X) ≅ 𝟭 (AdicComplex ℓ X) :=
  rightDerivedFunctorPlusCongr (AdicSheaf.pushforwardId ℓ) ≪≫ rightDerivedFunctorPlusId _

/-- The derived direct image along a composition is the composition of the derived direct images if
the first direct image preserves injective objects. -/
noncomputable def AdicComplex.pushforwardComp (g : Z ⟶ Y) (f : Y ⟶ X)
    [(AdicSheaf.pushforward ℓ g).PreservesInjectiveObjects] :
    AdicComplex.pushforward ℓ g ⋙ AdicComplex.pushforward ℓ f ≅ AdicComplex.pushforward ℓ (g ≫ f) :=
  rightDerivedFunctorPlusCompIso _ _ ≪≫
    rightDerivedFunctorPlusCongr (AdicSheaf.pushforwardComp ℓ g f)

end Complex

end ComparisonTheorems.GeometricCanonicalBasis
