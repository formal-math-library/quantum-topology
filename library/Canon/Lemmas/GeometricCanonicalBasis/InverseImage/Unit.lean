import Canon.Lemmas.GeometricCanonicalBasis.InverseImage.Criterion

/-!
# Sections of inverse images

Locally every section of the inverse image of a sheaf of modules comes from a section of the sheaf,
and a section of the sheaf is zero locally if it becomes zero in the inverse image.

## Main results

* `isLocalInverseImage_unit`: sections of inverse images.
-/

universe u

open CategoryTheory

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D] {F : C ⥤ D}
  [RepresentablyFlat F]

/-- The inverse image of a presheaf of modules is locally the inverse image. -/
theorem isLocalInverseImage_extensionUnit {R : Cᵒᵖ ⥤ RingCat.{u + 1}}
    (M : PresheafOfModules.{u + 1} R) (K : GrothendieckTopology D) :
    IsLocalInverseImage K (extensionUnit : M.presheaf ⟶ F.op ⋙ extension F M.presheaf) where
  liftSieve_mem {V} s := by
    obtain ⟨U, h, m, rfl⟩ := exists_toExtension_eq M s
    refine K.superset_covering ?_ (K.top_mem V)
    rintro W f -
    have h₁ := ConcreteCategory.congr_hom
      (extensionUnit_app_map (G := M.presheaf) (F := F) (f ≫ h)) m
    exact ⟨U, f ≫ h, m, h₁.trans
      (ConcreteCategory.congr_hom (toExtension_map (G := M.presheaf) f h) m).symm⟩
  zeroSieve_mem {V U} h m hm := by
    obtain ⟨U', k, h', e, hk⟩ := (toExtension_eq_zero_iff h m).1
      ((ConcreteCategory.congr_hom (extensionUnit_app_map h) m).symm.trans hm)
    refine K.superset_covering ?_ (K.top_mem V)
    rintro W f -
    exact ⟨U', k, f ≫ h', by rw [Category.assoc, e], hk⟩

variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} [F.IsContinuous J K]
  {R : Sheaf J RingCat.{u + 1}} {S : Sheaf K RingCat.{u + 1}}
  (φ : R ⟶ (F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj S)
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [Presheaf.IsLocallyInjective K (extensionDesc (F := F) (G := R.obj) (H := S.obj) φ.hom)]
  [Presheaf.IsLocallySurjective K (extensionDesc (F := F) (G := R.obj) (H := S.obj) φ.hom)]

/-- The inverse image of a sheaf of modules is locally the inverse image. -/
theorem isLocalInverseImage_unit (M : SheafOfModules.{u + 1} R) : IsLocalInverseImage K
    (presheafHom ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M)) := by
  let N := (sheafExtension φ).obj M
  let ψ := (sheafExtensionAdjunction φ).unit.app M
  let β : extension F M.val.presheaf ⟶ N.val.presheaf :=
    CategoryTheory.toSheafify K (extension F M.val.presheaf)
  have hβ : K.W β := K.W_toSheafify _
  have := hβ.isLocallyInjective
  have := hβ.isLocallySurjective
  have h₁ : IsLocalInverseImage K (presheafHom ψ) :=
    (isLocalInverseImage_extensionUnit M.val K).of_isLocallyBijective (J := J) (𝟙 _) β
      (Category.id_comp _)
  let e := ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv M N).symm ψ
  have : IsIso e := h₁.isIso_homEquiv_symm
  have he : (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M =
      ψ ≫ (SheafOfModules.pushforward φ).map (inv e) :=
    (Iso.eq_comp_inv ((SheafOfModules.pushforward φ).mapIso (asIso e))).2
      ((Adjunction.homEquiv_unit _ _ _ _).symm.trans (Equiv.apply_symm_apply _ _))
  let β' : N.val.presheaf ⟶ ((SheafOfModules.pullback φ).obj M).val.presheaf :=
    (SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map (inv e)
  have : IsIso β' :=
    Functor.map_isIso (SheafOfModules.forget S ⋙ PresheafOfModules.toPresheaf S.obj) (inv e)
  refine h₁.of_isLocallyBijective (J := J) (𝟙 _) β' ?_
  rw [he]
  exact Category.id_comp _

end ComparisonTheorems.GeometricCanonicalBasis
