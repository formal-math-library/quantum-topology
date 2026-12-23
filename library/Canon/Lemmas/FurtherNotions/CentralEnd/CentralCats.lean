import Canon.Lemmas.FurtherNotions.CentralEnd.CentralFunctors
import Canon.Lemmas.FurtherNotions.CentralEnd.Compatibilities

/-!
# Linear Gray categories over a braided category, with one object

A linear Gray category with one object is a monoidal 2-category.  The linear Gray categories over a
braided linear category `E` with this underlying monoidal 2-category are classified by the braided
linear functors from `E` to the endomorphisms of the unit of its Drinfeld centre.

## Main results

* `FurtherNotions.CentralEnd.exists_centralCat_hom_iff`: the classification.
-/

universe w w₁ v₂ v₁ u₂ u₁ u

open CategoryTheory Bicategory HigherFusion
open LinearTwoCat FurtherProofs.MultifusionClassification FurtherProofs.EmergentFermions
open Functor.LaxMonoidal (ε μ)

namespace FurtherNotions.CentralEnd

/-- Monoidal functors are monoidally isomorphic exactly if their composites with a fully faithful
monoidal functor are. -/
theorem exists_isMonoidal_comp_iff {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] {F F' : A ⥤ B} [F.Monoidal]
    [F'.Monoidal] {Φ : B ⥤ C} [Φ.Monoidal] [Φ.Full] [Φ.Faithful] :
    (∃ e : F ⋙ Φ ≅ F' ⋙ Φ, NatTrans.IsMonoidal e.hom) ↔
      ∃ e : F ≅ F', NatTrans.IsMonoidal e.hom := by
  refine ⟨fun ⟨e, _⟩ => ⟨Functor.fullyFaithfulCancelRight Φ e, Φ.map_injective ?_,
    fun X Y => Φ.map_injective ?_⟩, fun ⟨e, _⟩ => ⟨Functor.isoWhiskerRight e Φ,
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight e.hom Φ))⟩⟩
  · rw [← cancel_epi (ε Φ)]
    simpa using NatTrans.IsMonoidal.unit (τ := e.hom)
  · rw [← cancel_epi (μ Φ _ _), Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_tensor]
    simpa using NatTrans.IsMonoidal.tensor (τ := e.hom) X Y

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {E : Type u₂}
  [Category.{v₂} E] [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]

/-- Linear Gray categories over `E` with the same underlying category are related by a morphism that
is the identity there exactly if their functors to the central endomorphisms are monoidally
isomorphic. -/
theorem exists_functor_eq_id_iff {J J' : D.CentralFunctor E} :
    (∃ f : CentralCat.mk D J ⟶ CentralCat.mk D J', f.functor = 𝟙 D) ↔
      ∃ e : J.lift ≅ J'.lift, NatTrans.IsMonoidal e.hom := by
  refine ⟨?_, fun ⟨e, he⟩ => ⟨⟨𝟙 D, compatEquiv.symm ⟨e, he⟩⟩, rfl⟩⟩
  rintro ⟨⟨_, c⟩, rfl⟩
  exact ⟨(compatEquiv c).1, (compatEquiv c).2⟩

/-- The functor to the central endomorphisms of the central functor of `F` is `F`. -/
theorem exists_lift_ofFunctor_iso (F : E ⥤ D.CentralEnd) [F.Braided] [F.Additive] [F.Linear k] :
    ∃ e : (ofFunctor F).lift ≅ F, NatTrans.IsMonoidal e.hom := by
  have h (G : {G : (G : E ⥤ D.CentralEnd) × G.Braided // G.1.Additive ∧ G.1.Linear k})
      (hG : G = ⟨⟨F, inferInstance⟩, inferInstance, inferInstance⟩) :
      letI := G.1.2; ∃ e : G.1.1 ≅ F, NatTrans.IsMonoidal e.hom := by
    subst hG
    exact ⟨.refl F, inferInstanceAs (NatTrans.IsMonoidal (𝟙 F))⟩
  exact h _ ((equivBraided D E).apply_symm_apply _)

variable [Subsingleton ι] {i : ι} {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

attribute [local instance] Supplements.endUnitBraided in
/-- **Linear Gray categories over `E` with one object** are monoidal 2-categories with a braided
linear functor from `E` to the endomorphisms of the unit of the Drinfeld centre.  For a linear Gray
category `D` with one object and every linear Drinfeld centre of its monoidal 2-category, each such
functor `F` makes `D` a linear Gray category over `E`.  All linear Gray categories over `E` with
underlying category `D` are so obtained up to morphisms that are the identity on `D`, and two
functors give the same one exactly if they are monoidally isomorphic. -/
theorem exists_centralCat_hom_iff [∀ a b : Z, Preadditive (a ⟶ b)]
    [∀ a b : Z, Linear k (a ⟶ b)] (h : IsLinearDrinfeldCentre Br k (D.monoidalBicategory i)) :
    ∃ (Φ : EndMonoidal MZ.tensorUnit.unit ⥤ D.CentralEnd) (_ : Φ.Braided) (_ : Φ.Additive)
      (_ : Φ.Linear k), Φ.IsEquivalence ∧
      (∀ J : D.CentralFunctor E, ∃ (F : E ⥤ EndMonoidal MZ.tensorUnit.unit) (_ : F.Braided)
        (_ : F.Additive) (_ : F.Linear k)
        (f : CentralCat.mk D (ofFunctor (F ⋙ Φ)) ⟶ CentralCat.mk D J), f.functor = 𝟙 D) ∧
      ∀ (F F' : E ⥤ EndMonoidal MZ.tensorUnit.unit) [F.Braided] [F.Additive] [F.Linear k]
        [F'.Braided] [F'.Additive] [F'.Linear k],
        (∃ f : CentralCat.mk D (ofFunctor (F ⋙ Φ)) ⟶ CentralCat.mk D (ofFunctor (F' ⋙ Φ)),
          f.functor = 𝟙 D) ↔ ∃ e : F ≅ F', NatTrans.IsMonoidal e.hom := by
  let _ := Supplements.endUnitBraided MZ
  obtain ⟨Φ, _, hΦ, _, _, -, hJ⟩ := exists_centralFunctor_centre h E
  refine ⟨Φ, inferInstance, inferInstance, inferInstance, hΦ, fun J => ?_, fun F F' => ?_⟩
  · obtain ⟨F, _, e, _, _, he⟩ := hJ J
    obtain ⟨e', he'⟩ := exists_lift_ofFunctor_iso (F ⋙ Φ)
    exact ⟨F, inferInstance, inferInstance, inferInstance, exists_functor_eq_id_iff.2
      ⟨e' ≪≫ e.symm, inferInstanceAs (NatTrans.IsMonoidal (e'.hom ≫ e.inv))⟩⟩
  · intros
    obtain ⟨e, he⟩ := exists_lift_ofFunctor_iso (F ⋙ Φ)
    obtain ⟨e', he'⟩ := exists_lift_ofFunctor_iso (F' ⋙ Φ)
    rw [exists_functor_eq_id_iff, ← exists_isMonoidal_comp_iff (Φ := Φ)]
    refine ⟨fun ⟨f, hf⟩ => ?_, fun ⟨f, hf⟩ => ?_⟩
    · exact ⟨e.symm ≪≫ f ≪≫ e', inferInstanceAs (NatTrans.IsMonoidal (e.inv ≫ f.hom ≫ e'.hom))⟩
    · exact ⟨e ≪≫ f ≪≫ e'.symm, inferInstanceAs (NatTrans.IsMonoidal (e.hom ≫ f.hom ≫ e'.inv))⟩

end FurtherNotions.CentralEnd
