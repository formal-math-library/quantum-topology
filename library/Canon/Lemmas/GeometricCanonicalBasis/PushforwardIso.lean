import Canon.Lemmas.GeometricCanonicalBasis.ConstantSheaf
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Idempotents
import Canon.Lemmas.GeometricCanonicalBasis.PushforwardComp

/-!
# Direct images along isomorphisms of schemes

The direct image of sheaves of `ℚ̄_ℓ`-modules along an isomorphism of schemes is an equivalence. It
keeps the constant sheaf, lisse and constructible sheaves, perverse and simple perverse sheaves.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{u}} (f : Y ⟶ X)

instance (V : X.ProEt) : (Over.post (X := V) (proEtBaseChange f)).IsContinuous
    ((Scheme.ProEt.topology X).over V) ((Scheme.ProEt.topology Y).over _) := by
  have : Functor.PreservesOneHypercovers.{u + 1} (proEtBaseChange f) (Scheme.ProEt.topology X)
      (Scheme.ProEt.topology Y) := Functor.PreservesOneHypercovers.of_coverPreserving
        (.of_isContinuous _ _ _)
  infer_instance

/-- The canonical morphism from the unit to the direct image of the unit is an isomorphism if the
morphism of sheaves of rings is. -/
theorem isIso_unitToPushforwardObjUnit {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} {S : Sheaf J RingCat.{u}}
    {R : Sheaf K RingCat.{u}} [F.IsContinuous J K]
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R) [IsIso φ] :
    IsIso (SheafOfModules.unitToPushforwardObjUnit φ) := by
  have : IsIso ((sheafToPresheaf _ _).map
      ((SheafOfModules.toSheaf S).map (SheafOfModules.unitToPushforwardObjUnit φ))) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun X ↦
      inferInstanceAs (IsIso ((forget₂ RingCat AddCommGrpCat).map (φ.hom.app X)))
  have : IsIso ((SheafOfModules.toSheaf S).map (SheafOfModules.unitToPushforwardObjUnit φ)) :=
    isIso_of_fully_faithful (sheafToPresheaf _ _) _
  exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf S)

set_option backward.isDefEq.respectTransparency false in
/-- The projections of a base change agree after composition with the given morphisms. -/
theorem hom_proEtBaseChangeFst (V : X.ProEt) (v : ((proEtBaseChange f).obj V).left) :
    V.hom (proEtBaseChangeFst f V v) = f (((proEtBaseChange f).obj V).hom v) :=
  congrArg (fun g : ((proEtBaseChange f).obj V).left ⟶ X ↦ g v)
    (pullback.condition (f := V.hom) (g := f))

/-- If the points of an object of the pro-étale site map to an open subset, then the object maps to
this open subset. -/
theorem nonempty_hom_opens (V : X.ProEt) (U : X.Opens) (h : ∀ v, V.hom v ∈ U) :
    Nonempty (V ⟶ Scheme.ProEt.mk U.ι) := by
  have h : Set.range V.hom ⊆ Set.range U.ι := by
    rintro _ ⟨v, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact h v
  obtain ⟨g, hg⟩ : ∃ g, g ≫ U.ι = V.hom := ⟨_, IsOpenImmersion.lift_fac U.ι V.hom h⟩
  exact ⟨MorphismProperty.Over.homMk g hg trivial⟩

variable [IsIso f]

section Sheaf

/-- The base change along an isomorphism is an equivalence. -/
noncomputable def proEtBaseChangeEquiv : X.ProEt ≌ Y.ProEt :=
  CategoryTheory.Equivalence.mk (proEtBaseChange f) (proEtBaseChange (inv f))
    (proEtBaseChangeId.symm ≪≫ eqToIso (by rw [IsIso.inv_hom_id]) ≪≫ proEtBaseChangeComp (inv f) f)
    ((proEtBaseChangeComp f (inv f)).symm ≪≫ eqToIso (by rw [IsIso.hom_inv_id]) ≪≫
      proEtBaseChangeId)

instance : (proEtBaseChange f).IsEquivalence := (proEtBaseChangeEquiv f).isEquivalence_functor

instance : (proEtBaseChange f).IsCocontinuous (Scheme.ProEt.topology X) (Scheme.ProEt.topology Y) :=
  ((proEtBaseChangeEquiv f).toAdjunction.isCocontinuous_iff_coverPreserving _ _).2
    (.of_isContinuous (proEtBaseChange (inv f)) _ _)

set_option backward.isDefEq.respectTransparency false in
instance (U : X.ProEt) : IsIso (proEtBaseChangeFst f U) :=
  inferInstanceAs (IsIso (pullback.fst U.hom f))

instance : IsIso (coefficientMap ℓ f) := by
  have : IsIso ((sheafToPresheaf _ _).map (coefficientMap ℓ f)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun U ↦ (ConcreteCategory.isIso_iff_bijective _).2
      (bijective_adicFunctionsComp_of_isIso ℓ (proEtBaseChangeFst f U.unop))
  exact isIso_of_fully_faithful (sheafToPresheaf _ _) _

/-- The direct image along an isomorphism and along its inverse cancel. -/
noncomputable def AdicSheaf.pushforwardHomInvIso :
    AdicSheaf.pushforward ℓ f ⋙ AdicSheaf.pushforward ℓ (inv f) ≅ 𝟭 (AdicSheaf ℓ Y) :=
  AdicSheaf.pushforwardComp ℓ f (inv f) ≪≫ eqToIso (by rw [IsIso.hom_inv_id]) ≪≫
    AdicSheaf.pushforwardId ℓ

/-- The direct image along the inverse of an isomorphism and along the isomorphism cancel. -/
noncomputable def AdicSheaf.pushforwardInvHomIso :
    AdicSheaf.pushforward ℓ (inv f) ⋙ AdicSheaf.pushforward ℓ f ≅ 𝟭 (AdicSheaf ℓ X) :=
  AdicSheaf.pushforwardComp ℓ (inv f) f ≪≫ eqToIso (by rw [IsIso.inv_hom_id]) ≪≫
    AdicSheaf.pushforwardId ℓ

instance : (AdicSheaf.pushforward ℓ f).IsEquivalence :=
  (CategoryTheory.Equivalence.mk _ _ (AdicSheaf.pushforwardHomInvIso f).symm
    (AdicSheaf.pushforwardInvHomIso f)).isEquivalence_functor

instance : (AdicSheaf.pullback ℓ f).IsEquivalence :=
  (AdicSheaf.pullbackPushforwardAdjunction ℓ f).isEquivalence_left_of_isEquivalence_right

/-- The direct image of the constant sheaf along an isomorphism is the constant sheaf. -/
noncomputable def AdicSheaf.pushforwardUnitIso :
    (AdicSheaf.pushforward ℓ f).obj (SheafOfModules.unit _) ≅ SheafOfModules.unit _ :=
  have := isIso_unitToPushforwardObjUnit (coefficientMap ℓ f)
  (asIso (SheafOfModules.unitToPushforwardObjUnit (coefficientMap ℓ f))).symm

/-- The direct image of a lisse sheaf along an isomorphism is lisse. -/
theorem isLisse_pushforward {F : AdicSheaf ℓ Y} (h : F.IsLisse) :
    AdicSheaf.IsLisse ((AdicSheaf.pushforward ℓ f).obj F) := by
  obtain ⟨J, V, hV, h⟩ := h
  refine ⟨Σ (U : X.ProEt) (j : J), (proEtBaseChange f).obj U ⟶ V j, fun i ↦ i.1, fun T ↦ ?_, ?_⟩
  · refine GrothendieckTopology.superset_covering _ ?_
      ((proEtBaseChange f).cover_lift _ _ (hV ((proEtBaseChange f).obj T)))
    intro Z g ⟨i, ⟨v⟩⟩
    exact ⟨⟨Z, i, v⟩, ⟨𝟙 _⟩⟩
  · rintro ⟨U, j, v⟩
    obtain ⟨I, hI, ⟨e⟩⟩ := h j
    let G := Over.post (X := U) (proEtBaseChange f) ⋙ Over.map v
    let ψ : (coefficientSheaf ℓ X).over U ⟶
        (G.sheafPushforwardContinuous RingCat.{u + 1} ((Scheme.ProEt.topology X).over U)
          ((Scheme.ProEt.topology Y).over (V j))).obj ((coefficientSheaf ℓ Y).over (V j)) :=
      ((Over.forget U).sheafPushforwardContinuous RingCat.{u + 1} _ _).map (coefficientMap ℓ f)
    have : IsIso ψ := inferInstanceAs
      (IsIso (((Over.forget U).sheafPushforwardContinuous RingCat _ _).map (coefficientMap ℓ f)))
    have : G.IsCocontinuous ((Scheme.ProEt.topology X).over U)
        ((Scheme.ProEt.topology Y).over (V j)) :=
      isCocontinuous_comp _ _ _ ((Scheme.ProEt.topology Y).over _)
    have := isIso_unitToPushforwardObjUnit ψ
    exact ⟨I, hI, ⟨(SheafOfModules.pushforward ψ).mapIso e ≪≫
      (SheafOfModules.mapFreeIso (SheafOfModules.pushforward ψ) I
        (asIso (SheafOfModules.unitToPushforwardObjUnit ψ))).symm⟩⟩

/-- A sheaf is lisse if its inverse image along an isomorphism is lisse. -/
theorem isLisse_of_isLisse_pullback {F : AdicSheaf ℓ X}
    (h : ((AdicSheaf.pullback ℓ f).obj F).IsLisse) : F.IsLisse :=
  isLisse_of_iso (asIso ((AdicSheaf.pullbackPushforwardAdjunction ℓ f).unit.app F)).symm
    (isLisse_pushforward f h)

/-- The direct image of a constructible sheaf along an isomorphism is constructible. -/
theorem isConstructible_pushforward {F : AdicSheaf ℓ Y} (h : F.IsConstructible) :
    AdicSheaf.IsConstructible ((AdicSheaf.pushforward ℓ f).obj F) := by
  obtain ⟨n, Z, i, h₁, h₂, h₃⟩ := h
  refine ⟨n, Z, fun j ↦ i j ≫ f, fun j ↦ ?_, fun x ↦ ?_, fun j ↦ ?_⟩
  · have := h₁ j
    infer_instance
  · obtain ⟨j, z, hz⟩ := h₂ (inv f x)
    exact ⟨j, z, (congrArg f hz).trans
      (congrArg (fun b : X ⟶ X ↦ b.base.hom x) (IsIso.inv_hom_id f))⟩
  · refine isLisse_of_iso ?_ (h₃ j)
    exact (AdicSheaf.pullback ℓ (i j)).mapIso
      (asIso ((AdicSheaf.pullbackPushforwardAdjunction ℓ f).counit.app F)).symm ≪≫
        (AdicSheaf.pullbackComp ℓ (i j) f).app _

/-- A point of the support of the direct image along an isomorphism comes from a point of the
support of the sheaf. -/
theorem inv_mem_support {F : AdicSheaf ℓ Y} {x : X}
    (hx : x ∈ AdicSheaf.support ((AdicSheaf.pushforward ℓ f).obj F)) : inv f x ∈ F.support := by
  intro U hU
  obtain ⟨V, g, hV⟩ := hx (inv f ⁻¹ᵁ U) hU
  refine ⟨(proEtBaseChange f).obj V, (nonempty_hom_opens _ U fun v ↦ ?_).some, hV⟩
  let w := proEtBaseChangeFst f V v
  have h₁ : (inv f ⁻¹ᵁ U).ι (g.left w) = V.hom w :=
    congrArg (fun a : V.left ⟶ X ↦ a w) (MorphismProperty.Over.w g)
  have h₂ : V.hom w ∈ inv f ⁻¹ᵁ U := h₁ ▸ (g.left w).2
  have h₃ : inv f (V.hom w) = ((proEtBaseChange f).obj V).hom v :=
    (congrArg (inv f) (hom_proEtBaseChangeFst f V v)).trans
      (congrArg (fun b : Y ⟶ Y ↦ b _) (IsIso.hom_inv_id f))
  exact h₃ ▸ h₂

/-- The direct image along an isomorphism does not increase the dimension of the support. -/
theorem topologicalKrullDim_support_pushforward_le (F : AdicSheaf ℓ Y) :
    topologicalKrullDim (AdicSheaf.support ((AdicSheaf.pushforward ℓ f).obj F)) ≤
      topologicalKrullDim F.support :=
  Topology.IsInducing.topologicalKrullDim_le
    (f := fun x : AdicSheaf.support ((AdicSheaf.pushforward ℓ f).obj F) ↦
      (⟨inv f x, inv_mem_support f x.2⟩ : F.support))
    ((Topology.IsInducing.subtypeVal.of_comp_iff).1
      ((inv f).isOpenEmbedding.isInducing.comp .subtypeVal))

end Sheaf

section Complex

open DerivedCategory

/-- The cohomology of the direct image of a complex along an isomorphism. -/
noncomputable def homologyPushforwardIso (K : AdicComplex ℓ Y) (i : ℤ) :
    (Plus.homologyFunctor _ i).obj ((AdicComplex.pushforward ℓ f).obj K) ≅
      (AdicSheaf.pushforward ℓ f).obj ((Plus.homologyFunctor _ i).obj K) :=
  (rightDerivedFunctorPlusHomologyIso (AdicSheaf.pushforward ℓ f) i).app K

/-- The direct image of a constructible complex along an isomorphism is constructible. -/
theorem isConstructible_complex_pushforward {K : AdicComplex ℓ Y} (h : K.IsConstructible) :
    AdicComplex.IsConstructible ((AdicComplex.pushforward ℓ f).obj K) := by
  obtain ⟨⟨n, hn⟩, h⟩ := h
  refine ⟨⟨n, (Plus.isLE_ι_obj_iff _ _).1 ((isLE_iff _ _).2 fun i hi ↦ ?_)⟩,
    fun i ↦ isConstructible_of_iso (homologyPushforwardIso f K i).symm
      (isConstructible_pushforward f (h i))⟩
  exact (Functor.map_isZero _ (Plus.isZero_homology_of_isLE K n i hi)).of_iso
    (homologyPushforwardIso f K i)

/-- The direct image along an isomorphism keeps the support condition. -/
theorem supportLE_pushforward {K : AdicComplex ℓ Y} {n : ℤ} (h : K.SupportLE n) :
    AdicComplex.SupportLE ((AdicComplex.pushforward ℓ f).obj K) n := fun i d hd ↦
  h i d (by
    rw [support_eq_of_iso (homologyPushforwardIso f K i)] at hd
    exact hd.trans (topologicalKrullDim_support_pushforward_le f _))

instance : (AdicComplex.pushforward ℓ f).IsEquivalence :=
  isEquivalence_rightDerivedFunctorPlus (AdicSheaf.pushforward ℓ f)

/-- The derived direct images along an isomorphism and along its inverse cancel. -/
noncomputable def AdicComplex.pushforwardHomInvIso :
    AdicComplex.pushforward ℓ f ⋙ AdicComplex.pushforward ℓ (inv f) ≅ 𝟭 (AdicComplex ℓ Y) :=
  AdicComplex.pushforwardComp ℓ f (inv f) ≪≫ eqToIso (by rw [IsIso.hom_inv_id]) ≪≫
    AdicComplex.pushforwardId ℓ

/-- The direct image of the constant complex along an isomorphism. -/
noncomputable def AdicComplex.pushforwardConstantIso :
    (AdicComplex.pushforward ℓ f).obj (AdicComplex.constant ℓ Y) ≅ AdicComplex.constant ℓ X :=
  (rightDerivedFunctorPlusSingleIso (AdicSheaf.pushforward ℓ f) 0).app _ ≪≫
    (Plus.singleFunctor _ 0).mapIso (AdicSheaf.pushforwardUnitIso f)

/-- The direct image of a perverse sheaf along an isomorphism is perverse. -/
theorem isPerverse_pushforward {K : AdicComplex ℓ Y} (h : K.IsPerverse) :
    AdicComplex.IsPerverse ((AdicComplex.pushforward ℓ f).obj K) where
  isConstructible := isConstructible_complex_pushforward f h.isConstructible
  supportLE := supportLE_pushforward f h.supportLE
  eq_zero L g hL hL' := by
    apply (AdicComplex.pushforward ℓ (inv f)).map_injective
    rw [Functor.map_zero, ← cancel_mono ((AdicComplex.pushforwardHomInvIso f).hom.app K), zero_comp]
    exact h.eq_zero _ _ (isConstructible_complex_pushforward _ hL) (supportLE_pushforward _ hL')

/-- A complex is zero if its direct image along an isomorphism is. -/
theorem isZero_of_isZero_pushforward {K : AdicComplex ℓ Y}
    (h : IsZero ((AdicComplex.pushforward ℓ f).obj K)) : IsZero K :=
  (Functor.map_isZero (AdicComplex.pushforward ℓ (inv f)) h).of_iso
    ((AdicComplex.pushforwardHomInvIso f).symm.app K)

/-- The direct image of a simple perverse sheaf along an isomorphism is a simple perverse sheaf. -/
theorem isSimplePerverse_pushforward {P : AdicComplex ℓ Y} (h : P.IsSimplePerverse) :
    AdicComplex.IsSimplePerverse ((AdicComplex.pushforward ℓ f).obj P) where
  isPerverse := isPerverse_pushforward f h.isPerverse
  not_isZero h' := h.not_isZero (isZero_of_isZero_pushforward f h')
  isZero_or_isZero _ _ _ hT hA hB :=
    ((isSimplePerverse_of_iso ((AdicComplex.pushforwardHomInvIso f).symm.app P) h).isZero_or_isZero
      _ _ _ ((AdicComplex.pushforward ℓ (inv f)).map_distinguished _ hT)
        (isPerverse_pushforward _ hA) (isPerverse_pushforward _ hB)).imp
          (isZero_of_isZero_pushforward _) (isZero_of_isZero_pushforward _)

end Complex

end ComparisonTheorems.GeometricCanonicalBasis
