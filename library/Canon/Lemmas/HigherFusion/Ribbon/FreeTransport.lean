import Canon.HigherFusion.Ribbon.FreeRibbon
import Canon.Lemmas.HigherFusion.Ribbon.MonoidalIso
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Mathlib.CategoryTheory.Monoidal.Braided.Transport
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Free ribbon categories along equivalences

A ribbon category structure is carried back along an equivalence of categories, and a category
braided equivalent to the free ribbon category on an object, by a functor that preserves the
twists, is free on the image of the object.

## Main results

* `HigherFusion.exists_ribbon_transport`
* `HigherFusion.IsFreeRibbonOn.of_equivalence`
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe v u w₁ w₂ w₃ w₄

noncomputable section

namespace HigherFusion

/-- A ribbon category structure is carried back along an equivalence. -/
theorem exists_ribbon_transport {D : Type w₂} [Category.{w₁} D] {E : Type w₄} [Category.{w₃} E]
    [MonoidalCategory E] [BraidedCategory E] [RigidCategory E] (θE : 𝟭 E ≅ 𝟭 E)
    (hE : TensorCat.IsRibbon θE) (G : D ⥤ E) [G.IsEquivalence] :
    ∃ (_ : MonoidalCategory D) (_ : BraidedCategory D) (_ : RigidCategory D)
      (θ : 𝟭 D ≅ 𝟭 D) (_ : G.Braided) (F : E ⥤ D) (_ : F.Braided),
      F.IsEquivalence ∧ TensorCat.IsRibbon θ ∧ TensorCat.PreservesTwist G θ θE ∧
        TensorCat.PreservesTwist F θE θ ∧ Nonempty (F ⋙ G ≅ 𝟭 E) := by
  let e : E ≌ D := G.asEquivalence.symm
  let m : MonoidalCategory D := (inferInstance : MonoidalCategory (Monoidal.Transported e))
  let b : BraidedCategory D := (inferInstance : BraidedCategory (Monoidal.Transported e))
  let hG : G.Braided := (inferInstance : (Monoidal.equivalenceTransported e).inverse.Braided)
  let r : RigidCategory D := rigidCategoryOfEquivalence (F := G) G.asEquivalence.toAdjunction
  let e' : D ≌ E := G.asEquivalence
  let : e'.functor.Braided := hG
  let hF : e'.inverse.Braided := TensorCat.inverseBraided e'
  let θ : 𝟭 D ≅ 𝟭 D := NatIso.ofComponents (fun X => G.preimageIso (θE.app (G.obj X)))
    fun {X Y} f => G.map_injective (by
      simp only [Functor.id_map, Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage,
        Iso.app_hom]
      exact θE.hom.naturality (G.map f))
  have hθ : TensorCat.PreservesTwist G θ θE := fun X => G.map_preimage _
  exact ⟨m, b, r, θ, hG, e'.inverse, hF, inferInstance,
    TensorCat.IsRibbon.of_preservesTwist G hθ hE, hθ,
    TensorCat.PreservesTwist.inverse e' hθ, ⟨e'.counitIso⟩⟩

section Free

variable {C : Type w₂} [Category.{w₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {D : Type w₄} [Category.{w₃} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D]

/-- **Freeness passes along braided equivalences that preserve the twists.** -/
theorem IsFreeRibbonOn.of_equivalence {θ : 𝟭 C ≅ 𝟭 C} {P : C} (hC : IsFreeRibbonOn.{v, u} θ P)
    (F : C ⥤ D) [F.Braided] [F.IsEquivalence] {θ' : 𝟭 D ≅ 𝟭 D}
    (hF : TensorCat.PreservesTwist F θ θ') {Q : D} (h : F.obj P ≅ Q) :
    IsFreeRibbonOn.{v, u} θ' Q := by
  have hθ' : TensorCat.IsRibbon θ' := TensorCat.IsRibbon.map_of_essSurj F hF hC.1
  refine ⟨hθ', fun E _ _ _ _ θE hE => ⟨fun X => ?_, fun A B _ _ hA hB e => ?_⟩⟩
  · obtain ⟨G, _, hG, ⟨i⟩⟩ := (hC.2 E θE hE).1 X
    let e := F.asEquivalence
    let : e.functor.Braided := (inferInstance : F.Braided)
    let : e.inverse.Braided := TensorCat.inverseBraided e
    have hinv : TensorCat.PreservesTwist e.inverse θ' θ := hF.inverse e
    refine ⟨e.inverse ⋙ G, inferInstance,
      ⟨hθ', hE, fun Y => (congrArg G.map (hinv Y)).trans (hG.2.2 _)⟩,
      ⟨G.mapIso (e.inverse.mapIso h.symm ≪≫ (e.unitIso.app P).symm) ≪≫ i⟩⟩
  · have hFA : TensorCat.IsRibbonFunctor (F ⋙ A) θ θE :=
      ⟨hC.1, hE, fun Y => (congrArg A.map (hF Y)).trans (hA.2.2 _)⟩
    have hFB : TensorCat.IsRibbonFunctor (F ⋙ B) θ θE :=
      ⟨hC.1, hE, fun Y => (congrArg B.map (hF Y)).trans (hB.2.2 _)⟩
    obtain ⟨β, ⟨hβ, hβP⟩, huniq⟩ := (hC.2 E θE hE).2 (F ⋙ A) (F ⋙ B) hFA hFB
      (A.mapIso h ≪≫ e ≪≫ B.mapIso h.symm)
    let W := (Functor.whiskeringLeft C D E).obj F
    let α : A ≅ B := W.preimageIso β
    have hα : Functor.whiskerLeft F α.hom = β.hom := W.map_preimage β.hom
    refine ⟨α, ⟨?_, ?_⟩, fun α' hα' => ?_⟩
    · have : NatTrans.IsMonoidal (Functor.whiskerLeft F α.hom) := by rw [hα]; exact hβ
      exact isMonoidal_of_whiskerLeft F α.hom
    · have hP : α.hom.app (F.obj P) = A.map h.hom ≫ e.hom ≫ B.map h.inv :=
        (congrArg (fun t => t.app P) hα).trans hβP
      rw [← cancel_epi (A.map h.hom), α.hom.naturality, hP]
      simp
    · obtain ⟨hm, hQ⟩ := hα'
      have hw : Functor.isoWhiskerLeft F α' = β := huniq _ ⟨by
        rw [Functor.isoWhiskerLeft_hom]; infer_instance, by
        simp only [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.trans_hom,
          Functor.mapIso_hom, Iso.symm_hom]
        rw [← hQ, ← α'.hom.naturality, ← A.map_comp_assoc, Iso.hom_inv_id]
        simp⟩
      refine Iso.ext (W.map_injective ?_)
      exact (congrArg Iso.hom hw).trans hα.symm

end Free

end HigherFusion
