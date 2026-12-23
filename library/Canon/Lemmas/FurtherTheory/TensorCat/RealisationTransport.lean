/-
Realised extensions carried along an equivalence of extensions.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.ChartMap
import Canon.Lemmas.TensorCat.GradedExtension.CocycleTwist

/-!
# Realisations along an equivalence of extensions

* `FurtherTheory.GradedExtension.exists_realisedExtension_of_isEquivalent`: an extension equivalent
  to that of a realised extension carries an equivalent realised extension.
-/

noncomputable section

namespace FurtherTheory.GradedExtension

open TensorCat TensorCat.GradedExtension CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}

/-- **Transport of a realised extension** along an equivalence of extensions. -/
theorem exists_realisedExtension_of_isEquivalent (R : RealisedExtension S T)
    {E : GradedExtension C G} (h : R.extension.IsEquivalent E) :
    ∃ R' : RealisedExtension S T, R'.extension = E ∧ R.IsEquivalent R' := by
  obtain ⟨F, _, ⟨hadd, hlin, -, -, hcol⟩, _, hd, α, _⟩ := h
  have hF : IsRightExactLinear k F := ⟨hadd, hlin, hcol⟩
  let I := inclBimod F hF α
  have hfull : ∀ g, (intoTotal (R.realisation.comp g)).Full := R.realisation.comp_full
  have hfaith : ∀ g, (intoTotal (R.realisation.comp g)).Faithful := R.realisation.comp_faithful
  let R' : E.Realisation S T := .ofComparisons (fun g => R.realisation.comp g ≫ I)
    (fun g => inferInstanceAs ((intoTotal (R.realisation.comp g)) ⋙ F).Full)
    (fun g => inferInstanceAs ((intoTotal (R.realisation.comp g)) ⋙ F).Faithful)
    (fun g x => by
      constructor
      · intro hx
        have hy : E.grading.component g (F.obj (F.objPreimage x)) :=
          GradedFamily.of_iso _ E.grading.biproduct_mem (F.objObjPreimageIso x).symm hx
        obtain ⟨u, ⟨e⟩⟩ := (R.realisation.comp_essImage g _).1 (component_of_map_mem F hF hd hy)
        exact ⟨u, ⟨F.mapIso e ≪≫ F.objObjPreimageIso x⟩⟩
      · rintro ⟨u, ⟨e⟩⟩
        exact GradedFamily.of_iso _ E.grading.biproduct_mem e
          (hd _ _ ((R.realisation.comp_essImage g _).2 (Functor.obj_mem_essImage _ u))))
    (fun g h => (R.realisation.nonempty_comparison_of_eq g h _ rfl).some.push F hF α)
  refine ⟨⟨E, R'⟩, rfl, ⟨{
    functor := F
    isRightExactLinear := hF
    isEquivalence := inferInstance
    map_component := hd
    tensorIso := fun x y => Functor.Monoidal.μIso F x y
    tensorIso_naturality := fun f f' => Functor.LaxMonoidal.μ_natural F f f'
    tensorIso_assoc := fun {_ _ _ x y z} _ _ _ => by
      rw [Units.val_one, one_smul]
      exact Functor.LaxMonoidal.associativity F x y z
    exists_unitIso := ⟨Functor.Monoidal.εIso F, fun x =>
      ⟨(Functor.LaxMonoidal.left_unitality F x).symm,
        (Functor.LaxMonoidal.right_unitality F x).symm⟩⟩
    inclIso := α
    inclIso_tensor := fun c c' =>
      (Category.assoc _ _ _).symm.trans (NatTrans.IsMonoidal.tensor (τ := α.hom) c c')
    exists_compIso := fun g => ⟨Iso.refl _, fun c m => by
      refine (Category.id_comp _).trans ?_
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      exact (MonoidalCategory.tensorHom_id (C := E.total.carrier) _ _).symm, fun m d => by
      refine (Category.id_comp _).trans ?_
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      exact (MonoidalCategory.id_tensorHom (C := E.total.carrier) _ _).symm⟩
    isNormalised := ⟨fun _ _ _ _ => by simp, fun _ _ => rfl⟩ }⟩⟩

end FurtherTheory.GradedExtension

end
