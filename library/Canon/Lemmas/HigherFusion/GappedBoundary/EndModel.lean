/-
A small model of the endomorphisms of a semisimple module category, acting on it.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.EndImage

/-!
# The endomorphisms of a module category as a multifusion category

The endomorphisms of a semisimple module category with locally small category of endomorphisms
are, monoidally and linearly, a multifusion category, which acts on it right exactly and linearly.

* `HigherFusion.exists_endModel`: the model.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

noncomputable section

namespace HigherFusion

attribute [local instance] Preadditive.monoidalOpposite Linear.monoidalOpposite

variable {Ξ : FinTensorCat.{0, 0, 1} ℂ} (N : FinBimodCat ℂ (FinTensorCat.vect ℂ) Ξ)

/-- **A small model of the endomorphisms.** -/
theorem exists_endModel [IsSemisimple Ξ.carrier] [IsSemisimple N.carrier]
    [LocallySmall.{0} (N ⟶ N)] :
    ∃ (S : FinTensorCat.{0, 0, 1} ℂ) (ι : S.carrier ⥤ (EndMonoidal N)ᴹᵒᵖ) (_ : ι.Monoidal),
      IsMultifusion ℂ S.carrier ∧ ι.IsEquivalence ∧
        (∀ {X Y : S.carrier} (f g : X ⟶ Y) (n : N.carrier),
          (ι.map (f + g)).unmop.1.app n = (ι.map f).unmop.1.app n + (ι.map g).unmop.1.app n) ∧
        (∀ {X Y : S.carrier} (f : X ⟶ Y) (z : ℂ) (n : N.carrier),
          (ι.map (z • f)).unmop.1.app n = z • (ι.map f).unmop.1.app n) ∧
        ∀ n : N.carrier, IsRightExactLinear ℂ (RegularFactor.orbitAt ι n) := by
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
  obtain ⟨S, ι, _, hS, _, _, _, _, hι, -⟩ := exists_finTensorCat_essImage (𝟭 D)
    ⟨Iso.refl _⟩ fun _ _ => ⟨Iso.refl _⟩
  have : ι.EssSurj := ⟨fun X => hι.symm ▸ (𝟭 D).obj_mem_essImage X⟩
  have : ι.IsEquivalence := {}
  let ι' : S.carrier ⥤ (EndMonoidal N)ᴹᵒᵖ := (ι ⋙ R : S.carrier ⥤ N.endCat)
  let _ : ι'.Monoidal := (inferInstance : (ι ⋙ R).Monoidal)
  refine ⟨S, ι', inferInstance, hS, (inferInstance : (ι ⋙ R).IsEquivalence),
    fun f g n => congrArg (fun η => η.unmop.1.app n) ((ι ⋙ R).map_add (f := f) (g := g)),
    fun f z n => congrArg (fun η => η.unmop.1.app n) ((ι ⋙ R).map_smul z f), fun n => ?_⟩
  have : (RegularFactor.orbitAt ι' n).Additive :=
    ⟨fun {_ _ f g} => congrArg (fun η => η.unmop.1.app n) ((ι ⋙ R).map_add (f := f) (g := g))⟩
  have : (RegularFactor.orbitAt ι' n).Linear ℂ :=
    ⟨fun f r => congrArg (fun η => η.unmop.1.app n) ((ι ⋙ R).map_smul r f)⟩
  have := hS.toIsSemisimple
  have : IsLocallyFinite ℂ N.carrier := N.isFiniteAbelian.toIsLocallyFinite
  exact ⟨inferInstance, inferInstance,
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ _⟩

end HigherFusion

end
