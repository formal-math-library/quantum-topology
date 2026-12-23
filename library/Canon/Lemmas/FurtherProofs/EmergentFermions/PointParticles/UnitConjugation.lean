import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.RelatedAction
import Canon.Lemmas.FurtherTheory.FusionTwo.UnitInterchange

/-!
# Conjugation by the unit

The cells of a 1-morphism of the Drinfeld centre conjugate every 2-morphism by the unit object into
itself.

## Main results

* `FurtherProofs.EmergentFermions.related_unit`: conjugation by the unit is trivial.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M}

/-- Tensoring with the unit on the left is bijective on 2-morphisms. -/
theorem bijective_leftMap₂_unit {a b : M} (f g : a ⟶ b) : Function.Bijective
    fun η : f ⟶ g => leftMap₂ (S := C.toTensorAssociator) C.tensorUnit.unit η := by
  have : ((Pseudofunctor.id M).mapFunctor a b).IsEquivalence :=
    inferInstanceAs (𝟭 (a ⟶ b)).IsEquivalence
  let P := (Prod.sectR C.tensorUnit.unit M).toPseudofunctor.comp C.tensor
  have : (P.mapFunctor a b).IsEquivalence :=
    FurtherTheory.isEquivalence_mapFunctor_of_equivalence C.tensorUnit.leftUnitor a b
  exact ⟨fun _ _ h => (P.mapFunctor a b).map_injective h, (P.mapFunctor a b).map_surjective⟩

/-- Tensoring with the unit on the right is injective on 2-morphisms. -/
theorem injective_rightMap₂_unit {a b : M} {f g : a ⟶ b} {η θ : f ⟶ g}
    (h : rightMap₂ (S := C.toTensorAssociator) η C.tensorUnit.unit =
      rightMap₂ (S := C.toTensorAssociator) θ C.tensorUnit.unit) : η = θ := by
  have : ((Pseudofunctor.id M).mapFunctor a b).IsEquivalence :=
    inferInstanceAs (𝟭 (a ⟶ b)).IsEquivalence
  let P := (Prod.sectL M C.tensorUnit.unit).toPseudofunctor.comp C.tensor
  have : (P.mapFunctor a b).IsEquivalence :=
    FurtherTheory.isEquivalence_mapFunctor_of_equivalence C.tensorUnit.rightUnitor a b
  exact (P.mapFunctor a b).map_injective h

variable {a a' : M} {h : TwoHalfBraiding C a} {h' : TwoHalfBraiding C a'}
  (F H : TwoHalfBraiding.Hom h h')

/-- A 2-morphism has a conjugate by the unit, and only one. -/
theorem existsUnique_related_unit (η : F.hom ⟶ H.hom) :
    ∃! η', Related F.cell H.cell C.tensorUnit.unit η η' := by
  obtain ⟨e, he⟩ := h.isEquivalence C.tensorUnit.unit
  have : (precomp (C.tensorObj C.tensorUnit.unit a') (h.app C.tensorUnit.unit)).IsEquivalence := by
    show (precomp _ (h.braid.app C.tensorUnit.unit)).IsEquivalence
    rw [← he]
    exact (e.precompEquivalence _).isEquivalence_functor
  let F' := precomp (C.tensorObj C.tensorUnit.unit a') (h.app C.tensorUnit.unit)
  obtain ⟨ξ, hξ⟩ := F'.map_surjective ((F.cell C.tensorUnit.unit).inv ≫
    rightMap₂ η C.tensorUnit.unit ▷ h'.app C.tensorUnit.unit ≫ (H.cell C.tensorUnit.unit).hom)
  obtain ⟨η', hη'⟩ := (bijective_leftMap₂_unit (C := C) F.hom H.hom).2 ξ
  refine ⟨η', ?_, fun θ hθ => ?_⟩
  · refine (Iso.inv_comp_eq _).1 ?_
    rw [show leftMap₂ C.tensorUnit.unit η' = ξ from hη']
    exact hξ.symm
  · refine (bijective_leftMap₂_unit (C := C) F.hom H.hom).1 (F'.map_injective ?_)
    exact ((Iso.inv_comp_eq _).2 hθ).symm.trans (hξ.symm.trans (congrArg F'.map hη'.symm))

variable {F H}

/-- A 2-morphism is determined by its conjugate by the unit. -/
theorem eq_of_related_unit {η θ η' : F.hom ⟶ H.hom}
    (h₁ : Related F.cell H.cell C.tensorUnit.unit η η')
    (h₂ : Related F.cell H.cell C.tensorUnit.unit θ η') : η = θ := by
  obtain ⟨e, he⟩ := h'.isEquivalence C.tensorUnit.unit
  refine injective_rightMap₂_unit (C := C) ?_
  have h₁₂ := (cancel_mono (H.cell C.tensorUnit.unit).hom).1 (Eq.trans h₁ h₂.symm)
  change _ ▷ h'.braid.app C.tensorUnit.unit = _ ▷ h'.braid.app C.tensorUnit.unit at h₁₂
  rw [← he] at h₁₂
  exact eq_of_whiskerRight_eq e.unit.symm h₁₂

/-- **Conjugation by the unit is trivial.** -/
theorem related_unit (η : F.hom ⟶ H.hom) :
    Related F.cell H.cell C.tensorUnit.unit η η := by
  obtain ⟨η', h₁, hu⟩ := existsUnique_related_unit F H η
  obtain ⟨η'', h₂, -⟩ := existsUnique_related_unit F H η'
  obtain ⟨g, ⟨u⟩, ⟨v⟩⟩ :=
    (TensorComparison.isEquivalence_app C.tensorUnit.leftUnitor C.tensorUnit.unit).1
  have h₃ := (Related.tensorObj F.monoidal H.monoidal h₁ h₂).of_equivalence F.natural H.natural
    (Bicategory.Equivalence.mkOfAdjointifyCounit u v)
  obtain rfl : η'' = η' := hu _ h₃
  obtain rfl := eq_of_related_unit h₁ h₂
  exact h₁

end FurtherProofs.EmergentFermions

end
