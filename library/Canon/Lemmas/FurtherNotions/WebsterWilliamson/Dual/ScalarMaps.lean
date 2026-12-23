import Canon.Lemmas.MicrolocalSheaf.Derived.StalkPlus
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.FamilyMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ScalarExtension
import Mathlib.CategoryTheory.Sites.Adjunction

/-!
# Sheaves of maps and restriction of scalars

Let `O` be an algebra over `A`. Let `H` be a functor from a category that is linear over `O` to one
that is linear over `A`, and `T` a right adjoint. If `H` respects the multiplication by elements of
`A`, then the sheaf of the maps from `H K` to `L` is that of the maps from `K` to `T L`, as a sheaf
of modules over `A`.

## Main definitions

* `WebsterWilliamson.sheafifyRestrictIso`: sheafification commutes with the restriction of scalars.
* `WebsterWilliamson.mapsSheafRestrictIso`: the isomorphism between the two sheaves of maps.
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {A O : Type*} [CommRing A] [CommRing O] {B C : Type*} [Category* B] [Category* C]
  [Abelian B] [Abelian C] [Linear O B] [Linear A C] [HasDerivedCategory B] [HasDerivedCategory C]
  {U : B ⥤ C} [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] {z : O} {a : A}

/-- If an exact functor takes the multiplication by a scalar to that by another one, then this holds
on complexes. -/
theorem map_smul_mapDerivedPlus (h : ∀ X, U.map (z • 𝟙 X) = a • 𝟙 (U.obj X)) {K K' : Plus B}
    (f : K ⟶ K') : U.mapDerivedPlus.map (z • f) = a • U.mapDerivedPlus.map f := by
  let i := Functor.mapDerivedPlusId B
  have h₁ : Functor.whiskerRight (z • 𝟙 (𝟭 B)) U = a • 𝟙 (𝟭 B ⋙ U) := NatTrans.ext (funext h)
  have h₂ := mapDerivedPlusComp_inv_whiskerRight (G := U) (z • 𝟙 (𝟭 B))
  rw [h₁, mapDerivedPlus_smul, mapDerivedPlus_smul, mapDerivedPlus_id, mapDerivedPlus_id,
    Linear.comp_smul, Category.comp_id] at h₂
  have h₃ : U.mapDerivedPlus.map (z • 𝟙 ((𝟭 B).mapDerivedPlus.obj K')) = a • 𝟙 _ := by
    refine (cancel_mono (((𝟭 B).mapDerivedPlusComp U).inv.app K')).1
      ((congr_app h₂ K').symm.trans ?_)
    exact ((Linear.smul_comp ..).trans (congrArg (a • ·) (Category.id_comp _))).symm
  have h₄ : z • f = (f ≫ i.inv.app K') ≫ (z • 𝟙 _) ≫ i.hom.app K' := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.assoc, i.inv_hom_id_app]
    exact congrArg (z • ·) (Category.comp_id f).symm
  rw [h₄, Functor.map_comp, Functor.map_comp _ (z • _), h₃, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, ← Functor.map_comp, Category.assoc, i.inv_hom_id_app]
  exact congrArg (fun g ↦ a • U.mapDerivedPlus.map g) (Category.comp_id f)

end

section

variable {A O : Type} [CommRing A] [CommRing O] [Algebra A O] {D D' : Type*} [Category* D]
  [Category* D'] [Preadditive D] [Preadditive D'] [Linear O D] [Linear A D'] [LocallySmall.{0} D]
  [LocallySmall.{0} D'] {H : D ⥤ D'} {T : D' ⥤ D} [T.Additive]

/-- The bijection of an adjunction is linear over `A`, if the left adjoint is. -/
def restrictedHomEquiv (adj : H ⊣ T)
    (hH : ∀ (K : D) (a : A), H.map (algebraMap A O a • 𝟙 K) = a • 𝟙 _) (K : D) (L : D') :
    (H.obj K ⟶ L) ≃ₗ[A]
      (ModuleCat.restrictScalars (algebraMap A O)).obj (((mapsTo O).obj (T.obj L)).obj (op K)) where
  toFun x := mapsToEquiv O (adj.homEquiv K L x)
  invFun x := (adj.homEquiv K L).symm ((mapsToEquiv O).symm x)
  left_inv x := by simp
  right_inv x := by
    refine (congrArg (mapsToEquiv O) ((adj.homEquiv K L).apply_symm_apply _)).trans ?_
    exact (mapsToEquiv O).apply_symm_apply x
  map_add' x y := by
    rw [adj.homEquiv_unit, Functor.map_add, Preadditive.comp_add]
    exact map_add (mapsToEquiv O) _ _
  map_smul' a x := by
    have h : a • x = H.map (algebraMap A O a • 𝟙 K) ≫ x := by
      rw [hH, Linear.smul_comp, Category.id_comp]
    rw [h, adj.homEquiv_naturality_left, Linear.smul_comp, Category.id_comp]
    exact (mapsToEquiv O).map_smul _ _

/-- The maps from the values of a left adjoint, as modules over `A`. -/
def mapsToRestrictIso (adj : H ⊣ T)
    (hH : ∀ (K : D) (a : A), H.map (algebraMap A O a • 𝟙 K) = a • 𝟙 _) (L : D') :
    H.op ⋙ (mapsTo A).obj L ≅
      (mapsTo O).obj (T.obj L) ⋙ ModuleCat.restrictScalars (algebraMap A O) :=
  NatIso.ofComponents (fun K ↦ ((mapsToEquiv A).symm ≪≫ₗ
      restrictedHomEquiv adj hH K.unop L).toModuleIso) fun {K K'} f ↦ mapsTo_ext A fun x ↦ by
    have key {K : D} (x : H.obj K ⟶ L) : ((mapsToEquiv A).symm ≪≫ₗ restrictedHomEquiv adj hH K L)
        (mapsToEquiv A x) = mapsToEquiv O (adj.homEquiv K L x) :=
      congrArg (restrictedHomEquiv adj hH K L) ((mapsToEquiv A).symm_apply_apply x)
    refine (congrArg ((mapsToEquiv A).symm ≪≫ₗ restrictedHomEquiv adj hH K'.unop L)
      (map_mapsToEquiv (H.map f.unop) x)).trans ((key _).trans ?_)
    rw [adj.homEquiv_naturality_left]
    exact (map_mapsToEquiv f.unop _).symm.trans
      (congrArg (((mapsTo O).obj (T.obj L)).map f) (key x).symm)

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)
  {F : C ⥤ D ⥤ D} {F' : C ⥤ D' ⥤ D'}

variable (A O) in
/-- Sheafification commutes with the restriction of scalars. -/
def sheafifyRestrictIso :
    (Functor.whiskeringRight Cᵒᵖ _ _).obj (ModuleCat.restrictScalars.{0} (algebraMap A O)) ⋙
        presheafToSheaf J (ModuleCat.{0} A) ≅
      presheafToSheaf J (ModuleCat.{0} O) ⋙
        sheafCompose J (ModuleCat.restrictScalars.{0} (algebraMap A O)) :=
  have := Sheaf.preservesSheafification_of_adjunction J
    (ModuleCat.restrictCoextendScalarsAdj.{0, 0, 0} (algebraMap A O))
  sheafComposeNatIso J (ModuleCat.restrictScalars.{0} (algebraMap A O))
    (sheafificationAdjunction J (ModuleCat.{0} O)) (sheafificationAdjunction J (ModuleCat.{0} A))

/-- The sheaves of the maps from the values of a left adjoint, as sheaves of modules over `A`. -/
def mapsSheafRestrictIso (adj : H ⊣ T)
    (hH : ∀ (K : D) (a : A), H.map (algebraMap A O a • 𝟙 K) = a • 𝟙 _)
    (e : H ⋙ F'.flip ≅ F.flip ⋙ (Functor.whiskeringRight C D D').obj H) (L : D') :
    H.op ⋙ (mapsSheaf J A F').obj L ≅ (mapsSheaf J O F).obj (T.obj L) ⋙
      sheafCompose J (ModuleCat.restrictScalars.{0} (algebraMap A O)) :=
  Functor.isoWhiskerRight (NatIso.op e).symm (Functor.opHom _ _ ⋙
      (Functor.whiskeringRight _ _ _).obj ((mapsTo A).obj L) ⋙ presheafToSheaf J _) ≪≫
    Functor.isoWhiskerLeft (F.flip.op ⋙ Functor.opHom _ _) (Functor.isoWhiskerRight
        ((Functor.whiskeringRight _ _ _).mapIso (mapsToRestrictIso adj hH L))
        (presheafToSheaf J _)) ≪≫
      Functor.isoWhiskerLeft ((mapsPresheaf O F).obj (T.obj L)) (sheafifyRestrictIso A O J)

end

end WebsterWilliamson
