/-
Images in the endomorphisms of a semisimple module category.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.OppositeLinear
import Canon.Lemmas.HigherFusion.GappedBoundary.ImageMultifusion
import Canon.Lemmas.HigherFusion.GappedBoundary.RegularFactor
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.TensorCat.FPdimCatOne
import Canon.Lemmas.TensorCat.KongZheng.EndMultifusion
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.FinBimodEnd

/-!
# Images among the endomorphisms of a module category

Let `N` be a semisimple module category with locally small category of endomorphisms. A fully
faithful functor into these that keeps the unit and products up to isomorphism has as image a
multifusion category, which acts on `N` by a monoidal functor, right exactly and linearly.

* `HigherFusion.exists_monoidal_image`: the image.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

noncomputable section

namespace HigherFusion

attribute [local instance] Preadditive.monoidalOpposite Linear.monoidalOpposite

variable {Ξ : FinTensorCat.{0, 0, 1} ℂ} (N : FinBimodCat ℂ (FinTensorCat.vect ℂ) Ξ)

/-- A functor keeping products, made monoidal on its image. -/
theorem exists_monoidal_image [IsSemisimple Ξ.carrier] [IsSemisimple N.carrier]
    [LocallySmall.{0} (N ⟶ N)] {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [IsMultifusion ℂ B] (F : B ⥤ (EndMonoidal N)ᴹᵒᵖ) [F.Full] [F.Faithful]
    (h₁ : Nonempty (F.obj (𝟙_ B) ≅ 𝟙_ _))
    (hm : ∀ X Y, Nonempty (F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)) :
    ∃ (S : FinTensorCat.{0, 0, 1} ℂ) (ι : S.carrier ⥤ (EndMonoidal N)ᴹᵒᵖ) (_ : ι.Monoidal),
      (¬ IsZero (𝟙_ B) → IsFusionCat S) ∧ ι.Full ∧ ι.Faithful ∧
        (∀ n : N.carrier, IsRightExactLinear ℂ (RegularFactor.orbitAt ι n)) ∧
        ι.essImage = F.essImage := by
  have : IsSemisimple (FinTensorCat.vect ℂ).carrier := fgModuleCat_isMultifusion.toIsSemisimple
  have := N.isMultifusion_oppositeEndCat_large
  have : IsMultifusion ℂ N.endCat :=
    haveI : (unmopFunctor N.oppositeEndCat).Additive := ⟨rfl⟩
    haveI : (unmopFunctor N.oppositeEndCat).Linear ℂ := ⟨fun _ _ => rfl⟩
    IsMultifusion.mop ℂ (C := N.oppositeEndCat)
  have : (FinBimodCat.endCat.toHom N).Faithful :=
    ⟨fun h => MonoidalOpposite.hom_ext h⟩
  have : LocallySmall.{0} N.endCat := locallySmall_of_faithful (FinBimodCat.endCat.toHom N)
  obtain ⟨D, _, _, _, _, h⟩ := exists_isTensorEquivalent_of_locallySmall.{0} ℂ N.endCat
  have := h.isMultifusion_iff.1 inferInstance
  obtain ⟨R, _, ⟨hRa, hRl, -⟩, _⟩ := h.symm
  let F₀ : B ⥤ N.endCat := F
  have : F₀.Full := ‹F.Full›
  have : F₀.Faithful := ‹F.Faithful›
  let e := R.asEquivalence
  obtain ⟨i₁⟩ := h₁
  obtain ⟨S, ι, _, hS, _, _, _, _, hι, hfus⟩ := exists_finTensorCat_essImage (F₀ ⋙ R.inv)
    ⟨R.preimageIso (e.counitIso.app _ ≪≫ i₁ ≪≫ Functor.Monoidal.εIso R)⟩
    fun X Y => (hm X Y).map fun j => R.preimageIso (e.counitIso.app _ ≪≫ j ≪≫
      (MonoidalCategory.tensorIso (e.counitIso.app (F₀.obj X)).symm
        (e.counitIso.app (F₀.obj Y)).symm) ≪≫ Functor.Monoidal.μIso R _ _)
  let ι' : S.carrier ⥤ (EndMonoidal N)ᴹᵒᵖ := (ι ⋙ R : S.carrier ⥤ N.endCat)
  let _ : ι'.Monoidal := (inferInstance : (ι ⋙ R).Monoidal)
  refine ⟨S, ι', inferInstance, hfus, (inferInstance : (ι ⋙ R).Full),
    (inferInstance : (ι ⋙ R).Faithful), fun n => ?_, ?_⟩
  · have : (RegularFactor.orbitAt ι' n).Additive :=
      ⟨fun {_ _ f g} => congrArg (fun η => η.unmop.1.app n) ((ι ⋙ R).map_add (f := f) (g := g))⟩
    have : (RegularFactor.orbitAt ι' n).Linear ℂ :=
      ⟨fun f r => congrArg (fun η => η.unmop.1.app n) ((ι ⋙ R).map_smul r f)⟩
    have := hS.toIsSemisimple
    have : IsLocallyFinite ℂ N.carrier := N.isFiniteAbelian.toIsLocallyFinite
    exact ⟨inferInstance, inferInstance,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ _⟩
  · funext W
    refine propext ⟨fun ⟨s, ⟨a⟩⟩ => ?_, fun ⟨x, ⟨a⟩⟩ => ?_⟩
    · obtain ⟨x, ⟨b⟩⟩ := (hι ▸ ι.obj_mem_essImage s : (F₀ ⋙ R.inv).essImage (ι.obj s))
      exact ⟨x, ⟨(e.counitIso.app (F₀.obj x)).symm ≪≫ R.mapIso b ≪≫ a⟩⟩
    · obtain ⟨s, ⟨b⟩⟩ := (hι.symm ▸ (F₀ ⋙ R.inv).obj_mem_essImage x :
        ι.essImage ((F₀ ⋙ R.inv).obj x))
      exact ⟨s, ⟨R.mapIso b ≪≫ e.counitIso.app (F₀.obj x) ≪≫ a⟩⟩

end HigherFusion

end
