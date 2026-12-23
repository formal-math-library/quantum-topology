import Canon.Lemmas.GeometricCanonicalBasis.DerivedPullback
import Canon.Lemmas.GeometricCanonicalBasis.Generation.GenericFibre
import Canon.Lemmas.GeometricCanonicalBasis.PullbackCover
import Canon.Lemmas.GeometricCanonicalBasis.PushforwardIso

/-!
# The constant sheaf and the direct image of its inverse image

Let `f : Y ⟶ X` be a morphism of schemes. The canonical morphism from the constant sheaf on `X` to
the direct image of its inverse image is a monomorphism if `f` is surjective. It is an isomorphism
if `f` is the generic point of a normal integral affine scheme.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The morphism from the constant sheaf to the direct image of its inverse image is given by
composition of functions with `f`. -/
theorem unit_app_comp_pullbackUnitIso :
    (AdicSheaf.pullbackPushforwardAdjunction ℓ f).unit.app (SheafOfModules.unit _) ≫
      (AdicSheaf.pushforward ℓ f).map (AdicSheaf.pullbackUnitIso ℓ f).hom =
      SheafOfModules.unitToPushforwardObjUnit (coefficientMap ℓ f) :=
  SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit (coefficientMap ℓ f)

variable {f} in
/-- If the functions on all weakly étale schemes over `X` are those on their base changes, then the
constant sheaf on `X` is the direct image of its inverse image. -/
theorem isIso_unit_app_of_bijective {F : AdicSheaf ℓ X} (e : F ≅ SheafOfModules.unit _)
    (h : ∀ U : X.ProEt, Function.Bijective
      (adicFunctionsComp.{u + 1} ℓ (proEtBaseChangeFst f U).base.hom)) :
    IsIso ((AdicSheaf.pullbackPushforwardAdjunction ℓ f).unit.app F) := by
  have : IsIso ((sheafToPresheaf _ _).map (coefficientMap ℓ f)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun U ↦ (ConcreteCategory.isIso_iff_bijective _).2 (h U.unop)
  have : IsIso (coefficientMap ℓ f) := isIso_of_fully_faithful (sheafToPresheaf _ _) _
  have : IsIso ((AdicSheaf.pullbackPushforwardAdjunction ℓ f).unit.app (SheafOfModules.unit _) ≫
      (AdicSheaf.pushforward ℓ f).map (AdicSheaf.pullbackUnitIso ℓ f).hom) := by
    rw [unit_app_comp_pullbackUnitIso]
    exact isIso_unitToPushforwardObjUnit (coefficientMap ℓ f)
  exact (NatTrans.isIso_app_iff_of_iso _ e).2 (IsIso.of_isIso_comp_right _
    ((AdicSheaf.pushforward ℓ f).map (AdicSheaf.pullbackUnitIso ℓ f).hom))

/-- The constant sheaf is a subsheaf of the direct image of its inverse image along a surjective
morphism. -/
theorem mono_unit_app_of_surjective [Surjective f] {F : AdicSheaf ℓ X}
    (e : F ≅ SheafOfModules.unit _) :
    Mono ((AdicSheaf.pullbackPushforwardAdjunction ℓ f).unit.app F) := by
  have : Mono ((AdicSheaf.pullbackPushforwardAdjunction ℓ f).unit.app (SheafOfModules.unit _) ≫
      (AdicSheaf.pushforward ℓ f).map (AdicSheaf.pullbackUnitIso ℓ f).hom) := by
    rw [unit_app_comp_pullbackUnitIso]
    refine (SheafOfModules.forget _).mono_of_mono_map (PresheafOfModules.mono_of_injective
      fun U s t hst ↦ coefficientSection_ext fun x ↦ ?_)
    obtain ⟨y, rfl⟩ := (proEtBaseChangeFst f U.unop).surjective x
    exact congrArg (fun r : (coefficientSheaf ℓ Y).obj.obj _ ↦ coefficientValue r y) hst
  have := mono_of_mono ((AdicSheaf.pullbackPushforwardAdjunction ℓ f).unit.app
    (SheafOfModules.unit (coefficientSheaf ℓ X)))
    ((AdicSheaf.pushforward ℓ f).map (AdicSheaf.pullbackUnitIso ℓ f).hom)
  exact ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff
    (Arrow.isoMk e ((AdicSheaf.pullback ℓ f ⋙ AdicSheaf.pushforward ℓ f).mapIso e)
      ((AdicSheaf.pullbackPushforwardAdjunction ℓ f).unit.naturality e.hom))).2 this

set_option backward.isDefEq.respectTransparency false in
variable (ℓ) in
/-- The functions on weakly étale schemes over a normal ring are those on their generic fibres. -/
theorem bijective_adicFunctionsComp_proEtBaseChangeFst {A K : Type u} [CommRing A] [Field K]
    [Algebra A K] [IsIntegrallyClosedIn A K]
    [WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap A K)))] (U : (Spec (.of A)).ProEt) :
    Function.Bijective (adicFunctionsComp.{u + 1} ℓ
      (proEtBaseChangeFst (Spec.map (CommRingCat.ofHom (algebraMap A K))) U).base.hom) := by
  let h₁ : IsPullback (proEtBaseChangeFst (Spec.map (CommRingCat.ofHom (algebraMap A K))) U)
      (pullback.snd _ _) U.hom (Spec.map (CommRingCat.ofHom (algebraMap A K))) :=
    IsPullback.of_hasPullback _ _
  let h₂ := isPullback_prod U (.mk (Spec.map (CommRingCat.ofHom (algebraMap A K))))
  have h₃ := (bijective_adicFunctionsComp_of_isIso ℓ (h₁.isoIsPullback _ _ h₂).hom).comp
    (bijective_restrictHom_unit_fst ℓ (K := K) U)
  refine (congrArg Function.Bijective (funext fun s ↦ ?_)).mpr h₃
  exact congrArg (fun g ↦ adicFunctionsComp ℓ g.base.hom s) (h₁.isoIsPullback_hom_fst _ _ h₂).symm

end ComparisonTheorems.GeometricCanonicalBasis
