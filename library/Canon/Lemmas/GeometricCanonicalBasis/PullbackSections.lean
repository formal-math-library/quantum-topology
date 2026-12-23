import Canon.Lemmas.GeometricCanonicalBasis.FilteredPullback
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Basis

/-!
# Sections of inverse images of sheaves of modules

Let `F : C ⥤ D` be a continuous, representably flat functor between sites and `φ` a morphism of
sheaves of rings that makes `S` the inverse image of `R`. Locally every section of the inverse image
of an `R`-module `M` comes from a section of `M`, and if the image of a section of `M` vanishes,
then locally a restriction of the section does.

## Main definitions

* `pullbackMap φ M h`: the map from the sections of `M` over `U` to those of its inverse image over
  an object with a morphism `h` to `F U`.

## Main results

* `exists_pullbackMap_eq`: sections of the inverse image come from sections of `M`.
* `exists_restrict_eq_zero`: sections of `M` whose images vanish.
-/

open CategoryTheory Opposite

universe u

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D] {F : C ⥤ D}
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} [F.IsContinuous J K]
  {R : Sheaf J RingCat.{u + 1}} {S : Sheaf K RingCat.{u + 1}}
  (φ : R ⟶ (F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj S)
  [(SheafOfModules.pushforward.{u + 1} φ).IsRightAdjoint] (M : SheafOfModules.{u + 1} R)

/-- The morphism from a sheaf of modules to the direct image of its inverse image, on the underlying
presheaves of abelian groups. -/
def pullbackUnit : M.val.presheaf ⟶ F.op ⋙ ((SheafOfModules.pullback φ).obj M).val.presheaf :=
  (PresheafOfModules.toPresheaf _).map
    ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M).val

/-- The map from the sections of a sheaf of modules over `U` to those of its inverse image over an
object `V` with a morphism to `F U`. -/
def pullbackMap {V : D} {U : C} (h : V ⟶ F.obj U) :
    M.val.obj (op U) →+ ((SheafOfModules.pullback φ).obj M).val.obj (op V) :=
  (restrictHom _ h).comp (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M).val.app
    (op U)).hom.toAddMonoidHom

/-- The map of a section over `U` to the inverse image, through the extension of the presheaf. -/
theorem extensionDesc_toExtension {V : D} {U : C} (h : V ⟶ F.obj U) (m : M.val.obj (op U)) :
    (extensionDesc (pullbackUnit φ M)).app (op V)
      ((toExtension h : M.val.presheaf.obj (op U) ⟶ _) m) = pullbackMap φ M h m :=
  ConcreteCategory.congr_hom (toExtension_descApp (pullbackUnit φ M) h) m

/-- The inverse image of sections is semilinear. -/
theorem pullbackMap_smul {V : D} {U : C} (h : V ⟶ F.obj U) (r : R.obj.obj (op U))
    (m : M.val.obj (op U)) : pullbackMap φ M h (r • m) =
      S.obj.map h.op (φ.hom.app (op U) r) • pullbackMap φ M h m :=
  (congrArg (restrictHom _ h)
    ((((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M).val.app (op U)).hom.map_smul
      r m)).trans (restrictHom_smul _ h _ _)

/-- Restriction of the inverse image of a section. -/
theorem restrict_pullbackMap {V W : D} {U : C} (i : W ⟶ V) (h : V ⟶ F.obj U)
    (m : M.val.obj (op U)) : restrictHom _ i (pullbackMap φ M h m) = pullbackMap φ M (i ≫ h) m :=
  restrictHom_restrictHom _ _ _ _

/-- Inverse image of the restriction of a section. -/
theorem pullbackMap_restrict {V : D} {U U' : C} (h : V ⟶ F.obj U') (k : U' ⟶ U)
    (m : M.val.obj (op U)) :
    pullbackMap φ M h (restrictHom M k m) = pullbackMap φ M (h ≫ F.map k) m :=
  (congrArg (restrictHom _ h)
    (ConcreteCategory.congr_hom ((pullbackUnit φ M).naturality k.op) m)).trans
      (restrictHom_restrictHom _ _ _ _)

variable [RepresentablyFlat F] [HasSheafify K AddCommGrpCat.{u + 1}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [Presheaf.IsLocallyInjective K (extensionDesc (F := F) (G := R.obj) (H := S.obj) φ.hom)]
  [Presheaf.IsLocallySurjective K (extensionDesc (F := F) (G := R.obj) (H := S.obj) φ.hom)]

/-- The inverse image of a sheaf of modules is the sheaf associated to the inverse image of the
underlying presheaf. -/
theorem exists_extensionDesc_pullbackUnit_eq :
    ∃ e : sheafify K (extension F M.val.presheaf) ≅
        ((SheafOfModules.pullback φ).obj M).val.presheaf,
      extensionDesc (pullbackUnit φ M) = toSheafify K (extension F M.val.presheaf) ≫ e.hom := by
  let e := ((sheafExtensionAdjunction φ).leftAdjointUniq
    (SheafOfModules.pullbackPushforwardAdjunction φ)).app M
  refine ⟨(SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).mapIso e,
    extension_hom_ext ?_⟩
  rw [extensionUnit_desc]
  exact (congrArg (fun g ↦ (PresheafOfModules.toPresheaf _).map g.val)
    ((sheafExtensionAdjunction φ).unit_leftAdjointUniq_hom_app
      (SheafOfModules.pullbackPushforwardAdjunction φ) M)).symm

instance : Presheaf.IsLocallyInjective K (extensionDesc (pullbackUnit φ M)) := by
  obtain ⟨e, he⟩ := exists_extensionDesc_pullbackUnit_eq φ M
  rw [he]
  infer_instance

instance : Presheaf.IsLocallySurjective K (extensionDesc (pullbackUnit φ M)) := by
  obtain ⟨e, he⟩ := exists_extensionDesc_pullbackUnit_eq φ M
  rw [he]
  infer_instance

/-- Locally every section of the inverse image of a sheaf of modules comes from a section of the
sheaf. -/
theorem exists_pullbackMap_eq {V : D} (s : ((SheafOfModules.pullback φ).obj M).val.obj (op V)) :
    ∃ T ∈ K V, ∀ ⦃W : D⦄ (i : W ⟶ V), T i → ∃ (U : C) (h : W ⟶ F.obj U) (m : M.val.obj (op U)),
      pullbackMap φ M h m = restrictHom _ i s := by
  refine ⟨_, Presheaf.imageSieve_mem K (extensionDesc (pullbackUnit φ M)) s, fun W i hi ↦ ?_⟩
  obtain ⟨t, ht⟩ := hi
  obtain ⟨U, h, m, rfl⟩ := exists_toExtension_eq M.val t
  exact ⟨U, h, m, (extensionDesc_toExtension φ M h m).symm.trans ht⟩

/-- If the image of a section of a sheaf of modules in the inverse image vanishes, then locally a
restriction of the section vanishes. -/
theorem exists_restrict_eq_zero {V : D} {U : C} (h : V ⟶ F.obj U) (m : M.val.obj (op U))
    (hm : pullbackMap φ M h m = 0) :
    ∃ T ∈ K V, ∀ ⦃W : D⦄ (i : W ⟶ V), T i → ∃ (U' : C) (k : U' ⟶ U) (h' : W ⟶ F.obj U'),
      h' ≫ F.map k = i ≫ h ∧ restrictHom M k m = 0 := by
  refine ⟨_, Presheaf.equalizerSieve_mem K (extensionDesc (pullbackUnit φ M))
    ((toExtension h : M.val.presheaf.obj (op U) ⟶ _) m) 0 ?_, fun W i hi ↦ ?_⟩
  · exact ((extensionDesc_toExtension φ M h m).trans hm).trans (map_zero _).symm
  · refine (toExtension_eq_zero_iff (i ≫ h) m).1 ?_
    exact (ConcreteCategory.congr_hom (toExtension_map (G := M.val.presheaf) i h) m).symm.trans
      (hi.trans (map_zero _))

end ComparisonTheorems.GeometricCanonicalBasis
