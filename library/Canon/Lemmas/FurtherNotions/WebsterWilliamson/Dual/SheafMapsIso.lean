import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.RestrictedSquare
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Family
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Restriction

/-!
# Restriction of the sheaves of maps along a functor

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_sheafMaps_iso`: restriction along a continuous and
  cocontinuous functor commutes with the sheaves of the maps between complexes, if it keeps the maps
  from the restrictions of the first complex to the objects of the site.
-/

open CategoryTheory Limits Opposite DerivedCategory WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Generic

variable {R : Type} [CommRing R] {A A' : Type*} [Category* A] [Category* A'] [Preadditive A]
  [Preadditive A'] [Linear R A] [Linear R A'] (V : A ⥤ A') [V.Additive] [V.Linear R]

variable (R) in
/-- The composite of a map with the values of a linear functor. -/
def compMapLinear {T : A} {T' : A'} (τ : T' ⟶ V.obj T) (L : A) : (T ⟶ L) →ₗ[R] (T' ⟶ V.obj L) where
  toFun f := τ ≫ V.map f
  map_add' f g := by rw [Functor.map_add, Preadditive.comp_add]
  map_smul' r f := by rw [Functor.map_smul, Linear.comp_smul, RingHom.id_apply]

variable [LocallySmall.{0} A] [LocallySmall.{0} A'] {C C' : Type 1} [Category.{0} C]
  [Category.{0} C'] {v : C' ⥤ C} {F : C ⥤ A ⥤ A} {F' : C' ⥤ A' ⥤ A'} {V}
  (τ : ∀ W, V ⋙ F'.obj W ⟶ F.obj (v.obj W) ⋙ V)

section

variable {K L : A} (h : ∀ W, Function.Bijective
  fun f : (F.obj (v.obj W)).obj K ⟶ L ↦ (τ W).app K ≫ V.map f)

/-- The modules of the maps to an object, and to its value under a linear functor. -/
def mapsPresheafEquiv (W : C') : (((mapsPresheaf R F).obj L).obj (op K)).obj (op (v.obj W)) ≃ₗ[R]
    (((mapsPresheaf R F').obj (V.obj L)).obj (op (V.obj K))).obj (op W) :=
  (mapsToEquiv R).symm.trans ((LinearEquiv.ofBijective (compMapLinear R V ((τ W).app K) L)
    (h W)).trans (mapsToEquiv R))

theorem mapsPresheafEquiv_apply (W : C') (x : (F.obj (v.obj W)).obj K ⟶ L) :
    mapsPresheafEquiv τ h W (mapsToEquiv R x) = mapsToEquiv R ((τ W).app K ≫ V.map x) :=
  congrArg ((LinearEquiv.ofBijective (compMapLinear R V ((τ W).app K) L) (h W)).trans
    (mapsToEquiv R)) ((mapsToEquiv R).symm_apply_apply x)

end

variable {B : Type*} [Category* B] (G : B ⥤ A) (hτ : ∀ ⦃W W' : C'⦄ (g : W ⟶ W') K,
    (F'.map g).app (V.obj K) ≫ (τ W').app K = (τ W).app K ≫ V.map ((F.map (v.map g)).app K)) {L : A}
  (h : ∀ K W, Function.Bijective
    fun f : (F.obj (v.obj W)).obj (G.obj K) ⟶ L ↦ (τ W).app (G.obj K) ≫ V.map f)

/-- The presheaves of the maps to an object, and to its value under a linear functor. -/
def mapsPresheafIso : G.op ⋙ (mapsPresheaf R F).obj L ⋙ (Functor.whiskeringLeft _ _ _).obj v.op ≅
    (G ⋙ V).op ⋙ (mapsPresheaf R F').obj (V.obj L) :=
  NatIso.ofComponents (fun K ↦ NatIso.ofComponents
      (fun W ↦ (mapsPresheafEquiv τ (h K.unop) W.unop).toModuleIso) fun {W W'} g ↦
        mapsTo_ext R fun x ↦ by
      refine (congrArg (mapsPresheafEquiv τ (h K.unop) W'.unop)
        (map_mapsToEquiv ((F.map (v.map g.unop)).app (G.obj K.unop)) x)).trans
          ((mapsPresheafEquiv_apply _ _ _ _).trans ?_)
      refine .trans ?_ (congrArg ((((mapsPresheaf R F').obj (V.obj L)).obj
        (op (V.obj (G.obj K.unop)))).map g) (mapsPresheafEquiv_apply τ (h K.unop) W.unop x)).symm
      refine .trans ?_ (map_mapsToEquiv ((F'.map g.unop).app (V.obj (G.obj K.unop)))
        ((τ W.unop).app (G.obj K.unop) ≫ V.map x)).symm
      rw [V.map_comp, reassoc_of% hτ])
    fun {K K'} u ↦ NatTrans.ext (funext fun W ↦ mapsTo_ext R fun x ↦ by
      refine (congrArg (mapsPresheafEquiv τ (h K'.unop) W.unop)
        (map_mapsToEquiv ((F.obj (v.obj W.unop)).map (G.map u.unop)) x)).trans
          ((mapsPresheafEquiv_apply _ _ _ _).trans ?_)
      refine .trans ?_ (congrArg ((((mapsPresheaf R F').obj (V.obj L)).map
        (V.map (G.map u.unop)).op).app W) (mapsPresheafEquiv_apply τ (h K.unop) W.unop x)).symm
      refine .trans ?_ (map_mapsToEquiv ((F'.obj W.unop).map (V.map (G.map u.unop)))
        ((τ W.unop).app (G.obj K.unop) ≫ V.map x)).symm
      have := (τ W.unop).naturality (G.map u.unop)
      simp only [Functor.comp_map] at this
      rw [V.map_comp, reassoc_of% this])

variable [EssentiallySmall.{0} C] [EssentiallySmall.{0} C'] (J' : GrothendieckTopology C')
  (J : GrothendieckTopology C) [v.IsContinuous J' J] [v.IsCocontinuous J' J]

/-- The restrictions of the sheaves of maps along a continuous and cocontinuous functor. -/
def mapsSheafPullbackIso : G.op ⋙ (mapsSheaf J R F).obj L ⋙ sitePullback R v J' J ≅
    (G ⋙ V).op ⋙ (mapsSheaf J' R F').obj (V.obj L) :=
  have (Y : Cᵒᵖ) : HasLimitsOfShape (StructuredArrow Y v.op) (ModuleCat.{0} R) :=
    hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
  Functor.isoWhiskerLeft (G.op ⋙ (mapsPresheaf R F).obj L)
      (v.pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} R) J' J).symm ≪≫
    Functor.isoWhiskerRight (mapsPresheafIso τ G hτ h) (presheafToSheaf J' _)

end Generic

section Derived

variable {R : Type} [CommRing R] {A A' : Type*} [Category* A] [Category* A'] [Abelian A]
  [Abelian A'] [HasDerivedCategory A] [HasDerivedCategory A'] [Linear R A] [Linear R A']
  [LocallySmall.{0} (Plus A)] [LocallySmall.{0} (Plus A')] {V : A ⥤ A'} [V.Additive] [V.Linear R]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V] {C C' : Type 1} [Category.{0} C]
  [Category.{0} C'] {v : C' ⥤ C} {F : C ⥤ A ⥤ A} {F' : C' ⥤ A' ⥤ A'} [∀ X, (F.obj X).Additive]
  [∀ X, PreservesFiniteLimits (F.obj X)] [∀ X, PreservesFiniteColimits (F.obj X)]
  [∀ X, (F'.obj X).Additive] [∀ X, PreservesFiniteLimits (F'.obj X)]
  [∀ X, PreservesFiniteColimits (F'.obj X)] [EssentiallySmall.{0} C] [EssentiallySmall.{0} C']
  (J' : GrothendieckTopology C') (J : GrothendieckTopology C) [v.IsContinuous J' J]
  [v.IsCocontinuous J' J] (τ : ∀ W, V ⋙ F'.obj W ⟶ F.obj (v.obj W) ⋙ V)
  (hτ : ∀ ⦃W W' : C'⦄ (g : W ⟶ W') M,
    (F'.map g).app (V.obj M) ≫ (τ W').app M = (τ W).app M ≫ V.map ((F.map (v.map g)).app M))
  {B : Type*} [Category* B] (G : B ⥤ Plus A) {L : Plus A}
  (h : ∀ K W, Function.Bijective fun f : (F.obj (v.obj W)).mapDerivedPlus.obj (G.obj K) ⟶ L ↦
    (exchangeMap (τ W)).app (G.obj K) ≫ V.mapDerivedPlus.map f)

/-- The restrictions of the sheaves of maps of complexes along a continuous and cocontinuous
functor. -/
def mapsSheafDerivedIso : G.op ⋙ (mapsSheaf J R (derivedFamily F)).obj L ⋙ sitePullback R v J' J ≅
    (G ⋙ V.mapDerivedPlus).op ⋙ (mapsSheaf J' R (derivedFamily F')).obj (V.mapDerivedPlus.obj L) :=
  mapsSheafPullbackIso (fun W ↦ exchangeMap (τ W)) G
    (fun W W' g K ↦ exchangeMap_naturality (τ W) (τ W') _ _ (hτ g) K) h J' J

end Derived

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  [EssentiallySmall.{0} D] {R : Type} [CommRing R] {v : D ⥤ C} {J' : GrothendieckTopology D}
  {J : GrothendieckTopology C} [v.IsContinuous J' J] [v.IsCocontinuous J' J]
  [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))] [HasDerivedCategory (Sheaf J' (ModuleCat.{0} R))]
  [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} R)))]
  [LocallySmall.{0} (Plus (Sheaf J' (ModuleCat.{0} R)))]

instance : (sitePullback R v J' J).Linear R where

/-- Restriction along a continuous and cocontinuous functor commutes with the sheaves of maps. -/
theorem nonempty_sheafMaps_iso {B : Type*} [Category* B] (G : B ⥤ Plus (Sheaf J (ModuleCat.{0} R)))
    {L : Plus (Sheaf J (ModuleCat.{0} R))} (h : ∀ K W, Function.Bijective
      fun f : ((extendedRestriction J R).obj (v.obj W)).mapDerivedPlus.obj (G.obj K) ⟶ L ↦
        (exchangeMap (restrictedSquare R v J' J W)).app (G.obj K) ≫
          (sitePullback R v J' J).mapDerivedPlus.map f) :
    Nonempty (G.op ⋙ (sheafMaps J R).obj L ⋙ sitePullback R v J' J ≅
      (G ⋙ (sitePullback R v J' J).mapDerivedPlus).op ⋙
        (sheafMaps J' R).obj ((sitePullback R v J' J).mapDerivedPlus.obj L)) := by
  have e : sheafMaps J R = mapsSheaf J R (derivedFamily (extendedRestriction J R)) := rfl
  have e' : sheafMaps J' R = mapsSheaf J' R (derivedFamily (extendedRestriction J' R)) := rfl
  rw [e, e']
  exact ⟨mapsSheafDerivedIso J' J (restrictedSquare R v J' J)
    (fun _ _ ↦ restrictedSquare_naturality) G h⟩

end FurtherNotions.WebsterWilliamson
