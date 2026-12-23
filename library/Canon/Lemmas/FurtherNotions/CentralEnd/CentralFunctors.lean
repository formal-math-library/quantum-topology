import Canon.Lemmas.FurtherNotions.CentralEnd.DrinfeldCentre
import Canon.Lemmas.FurtherNotions.CentralEnd.Lift

/-!
# Central functors and the Drinfeld centre

The central functors from a braided category to a linear Gray category with one object are the
braided linear functors to the endomorphisms of the unit of the Drinfeld centre.

## Main results

* `FurtherNotions.CentralEnd.exists_centralFunctor_centre`: the correspondence.
-/

universe w w₁ v₂ v₁ u₂ u₁ u

open CategoryTheory Bicategory HigherFusion
open LinearTwoCat FurtherProofs.MultifusionClassification FurtherProofs.EmergentFermions

namespace FurtherNotions.CentralEnd

variable {k : Type w} [Field k] {ι : Type} [Subsingleton ι] {D : LinearGrayCat.{w, u} k ι} {i : ι}
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

attribute [local instance] Supplements.endUnitBraided in
/-- **Central functors are the braided functors to the endomorphisms of the unit of the Drinfeld
centre.**  For a linear Gray category with one object, every linear Drinfeld centre of its monoidal
2-category and every braided linear category `E`, the functors `J.lift` of the central functors `J`
from `E` are, up to monoidal isomorphism, the braided linear functors from `E` to the endomorphisms
of the unit of the centre. -/
theorem exists_centralFunctor_centre [∀ a b : Z, Preadditive (a ⟶ b)]
    [∀ a b : Z, Linear k (a ⟶ b)] (h : IsLinearDrinfeldCentre Br k (D.monoidalBicategory i))
    (E : Type u₂) [Category.{v₂} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [BraidedCategory E] :
    ∃ (Φ : EndMonoidal MZ.tensorUnit.unit ⥤ D.CentralEnd) (_ : Φ.Braided),
      Φ.IsEquivalence ∧ Φ.Additive ∧ Φ.Linear k ∧
      (∀ (F : E ⥤ EndMonoidal MZ.tensorUnit.unit) [F.Braided] [F.Additive] [F.Linear k],
        ∃ (J : D.CentralFunctor E) (e : J.lift ≅ F ⋙ Φ), NatTrans.IsMonoidal e.hom) ∧
      ∀ J : D.CentralFunctor E, ∃ (F : E ⥤ EndMonoidal MZ.tensorUnit.unit) (_ : F.Braided)
        (e : J.lift ≅ F ⋙ Φ), F.Additive ∧ F.Linear k ∧ NatTrans.IsMonoidal e.hom := by
  obtain ⟨Φ, _, hΦ, _⟩ := isBraidedEquivalent_centre h
  have := hΦ.additive
  have := hΦ.linear
  refine ⟨Φ, inferInstance, inferInstance, inferInstance, inferInstance, fun F _ _ _ => ?_,
    fun J => ?_⟩
  · refine ⟨ofFunctor (F ⋙ Φ), .refl _, CentralEnd.hom_ext fun j => ?_, fun X Y => ?_⟩
    · exact (Category.comp_id _).trans (Category.id_comp _)
    · refine (Category.comp_id _).trans (.trans (CentralEnd.hom_ext fun j => ?_)
        ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans (Category.id_comp _)).symm)
      exact Category.id_comp _
  · let e := Φ.asEquivalence
    let _ : e.functor.Braided := ‹Φ.Braided›
    let _ := TensorCat.inverseBraided e
    have := TensorCat.isMonoidal_inverseMonoidal e
    have : e.functor.Additive := ‹Φ.Additive›
    have : e.functor.Linear k := ‹Φ.Linear k›
    have := e.inverseLinear k
    have : NatTrans.IsMonoidal e.counitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.counit)
    exact ⟨J.lift ⋙ e.inverse, inferInstance, J.lift.rightUnitor.symm ≪≫
      Functor.isoWhiskerLeft J.lift e.counitIso.symm ≪≫ (Functor.associator _ _ _).symm,
      inferInstance, inferInstance, inferInstanceAs (NatTrans.IsMonoidal
        (J.lift.rightUnitor.inv ≫ Functor.whiskerLeft J.lift e.counitIso.inv ≫
          (Functor.associator J.lift e.inverse e.functor).inv))⟩

end FurtherNotions.CentralEnd
