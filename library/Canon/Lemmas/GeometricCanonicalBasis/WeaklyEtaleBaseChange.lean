import Canon.Lemmas.GeometricCanonicalBasis.AdicAbelian
import Canon.Lemmas.GeometricCanonicalBasis.DerivedSections
import Canon.Lemmas.GeometricCanonicalBasis.RestrictionInjective
import Canon.Lemmas.MicrolocalSheaf.Derived.Model

/-!
# Base change along weakly étale morphisms

The derived direct image of complexes of sheaves of `ℚ̄_ℓ`-modules along an arbitrary morphism of
schemes commutes with weakly étale base change.

## Main results

* `AdicComplex.isIso_sectionsMap_unit`: the derived sections of the inverse image along a weakly
  étale morphism.
* `AdicComplex.isIso_baseChange_of_weaklyEtale`: the base change map is an isomorphism.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

section Derived

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D]
  [HasDerivedCategory E] [EnoughInjectives C] [EnoughInjectives D] {G : C ⥤ D} {F : D ⥤ C}
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] [F.Additive] (adj : G ⊣ F)
  {S : C ⥤ E} {T : D ⥤ E} [S.Additive] [T.Additive] [PreservesAcyclic F S] (ρ : F ⋙ S ⟶ T)
  [G.PreservesInjectiveObjects]

/-- Let `G ⊣ F` be an adjunction such that `G` is exact and preserves injective objects, and let `ρ`
be a transformation `F ⋙ S ⟶ T`. If the morphisms `S I ⟶ T (G I)` given by the unit and `ρ` are
isomorphisms for injective `I`, then so are the ones between the right derived functors. -/
theorem isIso_map_derivedPlus_unit
    (h : ∀ (I : C) [Injective I], IsIso (S.map (adj.unit.app I) ≫ ρ.app (G.obj I))) (M : Plus C) :
    IsIso (S.rightDerivedFunctorPlus.map (adj.derivedPlus.unit.app M) ≫
      (derivedCompositionMap ρ).app (G.mapDerivedPlus.obj M)) := by
  let τ : S.rightDerivedFunctorPlus ⟶ G.mapDerivedPlus ⋙ T.rightDerivedFunctorPlus :=
    Functor.whiskerRight adj.derivedPlus.unit S.rightDerivedFunctorPlus ≫
      G.mapDerivedPlus.whiskerLeft (derivedCompositionMap ρ)
  change IsIso (τ.app M)
  let K := (InjectiveObject.ι C).mapHomotopyCategoryPlus.obj ((injectiveQh C).objPreimage M)
  rw [← NatTrans.isIso_app_iff_of_iso τ ((injectiveQh C).objObjPreimageIso M)]
  change IsIso (τ.app (Plus.Qh.obj K))
  let L := G.mapHomotopyCategoryPlus.obj K
  have hK (n : ℤ) : Injective (K.obj.as.X n) := inferInstance
  have hL (n : ℤ) : Injective (L.obj.as.X n) := G.injective_obj (K.obj.as.X n)
  let ψ : K ⟶ F.mapHomotopyCategoryPlus.obj L := adj.mapHomotopyPlus.unit.app K
  let θ : G.mapDerivedPlus.obj (Plus.Qh.obj K) ⟶ Plus.Qh.obj L :=
    G.mapDerivedPlusFactors.hom.app K
  have : IsIso θ := inferInstanceAs (IsIso (G.mapDerivedPlusFactors.hom.app K))
  have h₁ : adj.derivedPlus.unit.app (Plus.Qh.obj K) ≫ F.rightDerivedFunctorPlus.map θ =
      Plus.Qh.map ψ ≫ F.rightDerivedFunctorPlusUnit.app L := by
    refine (Adjunction.homEquiv_unit (adj := adj.derivedPlus) (f := θ)).symm.trans
      ((Equiv.eq_symm_apply _).1 (Eq.trans ?_ (adj.derivedPlus_homEquiv_symm hL ψ).symm))
    have h₂ : (adj.mapHomotopyPlus.homEquiv K L).symm ψ = 𝟙 L := by
      rw [Equiv.symm_apply_eq, Adjunction.homEquiv_id]
    rw [h₂, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  have h₂ := unit_comp_derivedMap ρ ψ
  have : IsIso (S.rightDerivedFunctorPlusUnit.app K) := inferInstance
  have : IsIso (T.rightDerivedFunctorPlusUnit.app L) := inferInstance
  have h₃ : IsIso (S.mapHomotopyCategoryPlus.map ψ ≫ (compositionMap ρ).app L) := by
    have h₄ (n : ℤ) : IsIso (((S.mapHomologicalComplex (.up ℤ)).map
        (adj.mapComplexes.unit.app K.obj.as) ≫
          (NatTrans.mapHomologicalComplex ρ (.up ℤ)).app L.obj.as).f n) := h (K.obj.as.X n)
    have h₅ := HomologicalComplex.Hom.isIso_of_components
      ((S.mapHomologicalComplex (.up ℤ)).map (adj.mapComplexes.unit.app K.obj.as) ≫
        (NatTrans.mapHomologicalComplex ρ (.up ℤ)).app L.obj.as)
    have h₆ := Functor.map_isIso (HomotopyCategory.quotient E (.up ℤ))
      ((S.mapHomologicalComplex (.up ℤ)).map (adj.mapComplexes.unit.app K.obj.as) ≫
        (NatTrans.mapHomologicalComplex ρ (.up ℤ)).app L.obj.as)
    have : IsIso ((HomotopyCategory.Plus.ι E).map
        (S.mapHomotopyCategoryPlus.map ψ ≫ (compositionMap ρ).app L)) := by
      refine (congrArg IsIso ?_).mpr h₆
      refine Eq.trans ?_ ((HomotopyCategory.quotient E (.up ℤ)).map_comp _ _).symm
      exact congrArg (_ ≫ ·) (compositionMap_app_hom ρ L)
    exact isIso_of_fully_faithful (HomotopyCategory.Plus.ι E) _
  have h₄ := (derivedCompositionMap ρ).naturality θ
  have h₅ : IsIso (S.rightDerivedFunctorPlus.map
      (Plus.Qh.map ψ ≫ F.rightDerivedFunctorPlusUnit.app L) ≫
        (derivedCompositionMap ρ).app (Plus.Qh.obj L)) := by
    rw [← isIso_comp_left_iff (S.rightDerivedFunctorPlusUnit.app K)]
    exact (congrArg IsIso h₂).mpr (IsIso.comp_isIso' (Functor.map_isIso _ _) ‹_›)
  rw [← isIso_comp_right_iff _ (T.rightDerivedFunctorPlus.map θ)]
  refine (congrArg IsIso ?_).mpr h₅
  rw [← h₁, Functor.map_comp, Category.assoc]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₄.symm)

end Derived

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X X' : Scheme.{u}} (g : X' ⟶ X) [WeaklyEtale g] (V : X'.ProEt)

section Sheaf

/-- The sections over `V` of the inverse image of a sheaf along a weakly étale morphism are its
sections over `V`. -/
theorem isIso_sections_unit (F : AdicSheaf ℓ X) :
    IsIso ((AdicSheaf.sections ℓ ((proEtMap g).obj V)).map
      ((AdicSheaf.pullbackPushforwardAdjunction ℓ g).unit.app F) ≫
        (AdicSheaf.restrict g ((proEtMapAdjunction g).unit.app V)).app
          ((AdicSheaf.pullback ℓ g).obj F)) := by
  have h₁ : (restrictionPushforwardAdjunction ℓ g).unit.app F ≫
      (AdicSheaf.pushforward ℓ g).map ((restrictionIsoPullback ℓ g).hom.app F) =
        (AdicSheaf.pullbackPushforwardAdjunction ℓ g).unit.app F :=
    (restrictionPushforwardAdjunction ℓ g).unit_leftAdjointUniq_hom_app _ F
  have h₂ : (AdicSheaf.sections ℓ ((proEtMap g).obj V)).map
      ((restrictionPushforwardAdjunction ℓ g).unit.app F) ≫
        (AdicSheaf.restrict g ((proEtMapAdjunction g).unit.app V)).app
          ((AdicSheaf.restriction ℓ g).obj F) = 𝟙 _ := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (x : F.val.obj _) ↦ ?_)
    refine (F.val.map_comp_apply ((proEtMapAdjunction g).counit.app ((proEtMap g).obj V)).op
      ((proEtMap g).map ((proEtMapAdjunction g).unit.app V)).op x).symm.trans ?_
    refine (F.val.congr_map_apply (congrArg Quiver.Hom.op
      ((proEtMapAdjunction g).left_triangle_components V)) x).trans ?_
    exact congr_map_id _ _
  have h₃ := (AdicSheaf.restrict g ((proEtMapAdjunction g).unit.app V)).naturality
    ((restrictionIsoPullback ℓ g).hom.app F)
  rw [← h₁, Functor.map_comp, Category.assoc]
  refine (congrArg (fun k ↦ IsIso ((AdicSheaf.sections ℓ ((proEtMap g).obj V)).map
      ((restrictionPushforwardAdjunction ℓ g).unit.app F) ≫ k)) h₃).mpr ?_
  rw [reassoc_of% h₂]
  have : IsIso ((AdicSheaf.sections ℓ V).map ((restrictionIsoPullback ℓ g).hom.app F)) :=
    inferInstance
  exact (congrArg IsIso (Category.id_comp _)).mpr this

end Sheaf

namespace AdicComplex

section

variable {Y : Scheme.{u}} {f : Y ⟶ X} {K : AdicComplex ℓ X} {L L' : AdicComplex ℓ Y}
  {U : X.ProEt} {V : Y.ProEt} (v : V ⟶ (proEtBaseChange f).obj U)

/-- The maps of derived sections are natural in the complex on `Y`. -/
theorem sectionsMap_comp_map (φ : K ⟶ (pushforward ℓ f).obj L) (b : L ⟶ L') :
    sectionsMap φ v ≫ (sections ℓ V).map b = sectionsMap (φ ≫ (pushforward ℓ f).map b) v := by
  have h := (restrictSections f v).naturality b
  rw [sectionsMap, sectionsMap, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) h.symm

end

/-- The derived sections over `V` of the inverse image of a complex along a weakly étale morphism
are its derived sections over `V`. -/
theorem isIso_sectionsMap_unit (M : AdicComplex ℓ X) :
    IsIso (sectionsMap (L := (pullback ℓ g).obj M)
      ((pullbackPushforwardAdjunction ℓ g).unit.app M) ((proEtMapAdjunction g).unit.app V)) :=
  isIso_map_derivedPlus_unit (G := AdicSheaf.pullback ℓ g) (F := AdicSheaf.pushforward ℓ g)
    (S := AdicSheaf.sections ℓ ((proEtMap g).obj V)) (T := AdicSheaf.sections ℓ V)
    (AdicSheaf.pullbackPushforwardAdjunction ℓ g)
    (AdicSheaf.restrict g ((proEtMapAdjunction g).unit.app V))
    (fun I _ ↦ isIso_sections_unit g V I) M

section

variable {X X' Y Y' : Scheme.{u}} {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X}
  (sq : IsPullback g' f' f g)

set_option backward.isDefEq.respectTransparency false in
include sq in
/-- The base change of a weakly étale scheme over `X'`, seen as a scheme over `Y`. -/
theorem exists_iso_proEtBaseChange [WeaklyEtale g] [WeaklyEtale g'] (V : X'.ProEt) :
    ∃ e : (proEtMap g').obj ((proEtBaseChange f').obj V) ≅
        (proEtBaseChange f).obj ((proEtMap g).obj V),
      e.hom.left ≫ proEtBaseChangeFst f _ = proEtBaseChangeFst f' V := by
  have sq₁ : IsPullback (proEtBaseChangeFst f' V) ((proEtBaseChange f').obj V).hom V.hom f' :=
    IsPullback.of_hasPullback _ _
  have sq₂ : IsPullback (proEtBaseChangeFst f ((proEtMap g).obj V))
      ((proEtBaseChange f).obj ((proEtMap g).obj V)).hom (V.hom ≫ g) f :=
    IsPullback.of_hasPullback _ _
  have sq₃ := sq₁.paste_vert sq.flip
  exact ⟨MorphismProperty.Over.isoMk (sq₃.isoIsPullback _ _ sq₂)
    (sq₃.isoIsPullback_hom_snd _ _ sq₂), sq₃.isoIsPullback_hom_fst _ _ sq₂⟩

/-- The base change map is adjoint to the direct image of the unit. -/
theorem unit_comp_map_baseChange (w : g' ≫ f = f' ≫ g) (K : AdicComplex ℓ Y) :
    (pullbackPushforwardAdjunction ℓ g).unit.app ((pushforward ℓ f).obj K) ≫
        (pushforward ℓ g).map ((baseChange w).app K) =
      (pushforward ℓ f).map ((pullbackPushforwardAdjunction ℓ g').unit.app K) ≫
        (pushforwardSquareIso w).hom.app ((pullback ℓ g').obj K) := by
  rw [baseChange_eq]
  exact unit_app_comp_map_mate_app _ _ _ _

/-- The unit of the adjunction between composition with `h` and base change along `h` is a section
of the projection from the base change. -/
theorem unit_app_left_comp_fst (h : Y ⟶ X) [WeaklyEtale h] (W : Y.ProEt) :
    ((proEtMapAdjunction h).unit.app W).left ≫ proEtBaseChangeFst h ((proEtMap h).obj W) = 𝟙 _ :=
  pullback.lift_fst _ _ _

/-- The derived direct image commutes with weakly étale base change. -/
theorem isIso_baseChange_of_weaklyEtale [WeaklyEtale g] (K : AdicComplex ℓ Y) :
    IsIso ((baseChange sq.w).app K) := by
  have : WeaklyEtale g' := MorphismProperty.of_isPullback sq.flip ‹_›
  refine isIso_of_forall_isIso_sections _ fun V _ ↦ ?_
  obtain ⟨e, he⟩ := exists_iso_proEtBaseChange sq V
  let V' := (proEtBaseChange f').obj V
  let v := (proEtMapAdjunction g).unit.app V
  have h₁ : IsIso (sectionsMap (L := (pushforward ℓ f').obj ((pullback ℓ g').obj K))
      ((pushforward ℓ f).map ((pullbackPushforwardAdjunction ℓ g').unit.app K) ≫
        (pushforwardSquareIso sq.w).hom.app ((pullback ℓ g').obj K)) v) := by
    refine (isIso_sectionsMap_square_iff sq.w _ _ (V' := V') (u := e.hom)
      (v' := (proEtMapAdjunction g').unit.app V') (u' := 𝟙 V') ?_).2
        (isIso_sectionsMap_unit g' V' K)
    rw [unit_app_left_comp_fst g V, unit_app_left_comp_fst g' V', he]
    exact (Category.id_comp _).trans ((Category.id_comp _).symm.trans (Category.comp_id _).symm)
  have h₂ := isIso_sectionsMap_unit g V ((pushforward ℓ f).obj K)
  have h₃ := (sectionsMap_comp_map v (L := (pullback ℓ g).obj ((pushforward ℓ f).obj K)) _
    ((baseChange sq.w).app K)).trans (congrArg (sectionsMap · v) (unit_comp_map_baseChange sq.w K))
  exact (isIso_comp_left_iff _ _).1 ((congrArg IsIso h₃).mpr h₁)

end

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
