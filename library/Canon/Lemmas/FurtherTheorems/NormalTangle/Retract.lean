/-
Functors between categories with duals, and retracts of free ones.
-/
import Canon.Lemmas.CategoryTheory.Dagger.Unitary
import Canon.Lemmas.CategoryTheory.PivotalFunctor
import Canon.FurtherTheorems.NormalTangle.Duals

/-!
# Functors between categories with duals

## Main statements

* `FurtherTheorems.CategoryWithDuals.IsFunctor.id`, `FurtherTheorems.CategoryWithDuals.IsFunctor.comp`:
  identity functors and composites respect the structure.
* `FurtherTheorems.CategoryWithDuals.IsFreeOn.of_retract`: a category with duals that is a retract of a
  free one, up to isomorphism, is free.
-/

open CategoryTheory MonoidalCategory Functor

universe v u v₁ u₁ v₂ u₂

namespace FurtherTheorems.CategoryWithDuals

variable {k : ℕ} {C : CategoryWithDuals.{v, u} k} {D : CategoryWithDuals.{v₁, u₁} k}
  {E : CategoryWithDuals.{v₂, u₂} k}

theorem IsFunctor.isUnitary_map {F : C ⥤ D} [F.Monoidal] (hF : C.IsFunctor D F) {X Y : C}
    {f : X ⟶ Y} (h : IsUnitary f) : IsUnitary (F.map f) :=
  ⟨by rw [← hF.1, ← F.map_comp, h.hom_dagger_id, F.map_id],
    by rw [← hF.1, ← F.map_comp, h.dagger_hom_id, F.map_id]⟩

/-- Identity functors respect the structure. -/
theorem IsFunctor.id (C : CategoryWithDuals.{v, u} k) : C.IsFunctor C (𝟭 C) :=
  ⟨fun _ => rfl, .id _, fun _ _ => .id _, .id C, fun _ _ _ =>
    (Category.id_comp _).trans (Category.comp_id _).symm⟩

/-- Functors that respect the structure can be composed. -/
theorem IsFunctor.comp {F : C ⥤ D} {G : D ⥤ E} [F.Monoidal] [G.Monoidal] (hF : C.IsFunctor D F)
    (hG : D.IsFunctor E G) : C.IsFunctor E (F ⋙ G) := by
  refine ⟨fun f => ?_, ?_, fun X Y => ?_, hF.2.2.2.1.comp hG.2.2.2.1, fun hk X Y => ?_⟩
  · rw [Functor.comp_map, hF.1, hG.1, Functor.comp_map]
  · rw [LaxMonoidal.comp_ε]
    exact hG.2.1.comp (hG.isUnitary_map hF.2.1)
  · rw [LaxMonoidal.comp_μ]
    exact (hG.2.2.1 _ _).comp (hG.isUnitary_map (hF.2.2.1 _ _))
  · have h1 := hF.2.2.2.2 hk X Y
    have h2 := hG.2.2.2.2 hk (F.obj X) (F.obj Y)
    intro _ _
    rw [LaxMonoidal.comp_μ, LaxMonoidal.comp_μ, Category.assoc, Functor.comp_map, ← G.map_comp, h1,
      G.map_comp, reassoc_of% h2]
    rfl

/-- A category with duals that is a retract of a free one, up to isomorphism, is free. -/
theorem IsFreeOn.of_retract {P : C} {Q : D} (h : C.IsFreeOn.{v, u, v₂, u₂} P) {F : C ⥤ D}
    {G : D ⥤ C} [F.Monoidal] [G.Monoidal] (hF : C.IsFunctor D F) (hG : D.IsFunctor C G)
    (u : G ⋙ F ≅ 𝟭 D) [NatTrans.IsMonoidal u.hom] (hu : ∀ X, IsUnitary (u.hom.app X))
    (i : G.obj Q ≅ P) (hi : IsUnitary i.hom) : D.IsFreeOn.{v₁, u₁, v₂, u₂} Q := by
  refine fun E => ⟨fun X => ?_, fun H K _ _ hH hK e he => ?_⟩
  · obtain ⟨H, _, hH, e, he⟩ := (h E).1 X
    exact ⟨G ⋙ H, inferInstance, hG.comp hH, H.mapIso i ≪≫ e, (hH.isUnitary_map hi).comp he⟩
  · let j : F.obj P ≅ Q := F.mapIso i.symm ≪≫ u.app Q
    have hj : IsUnitary j.hom := (hF.isUnitary_map hi.inv).comp (hu Q)
    obtain ⟨α, ⟨h1, h2, h3⟩, h4⟩ := (h E).2 (F ⋙ H) (F ⋙ K) (hF.comp hH) (hF.comp hK)
      (H.mapIso j ≪≫ e ≪≫ K.mapIso j.symm)
      ((hH.isUnitary_map hj).comp (he.comp (hK.isUnitary_map hj.inv)))
    let β : H ≅ K := H.leftUnitor.symm ≪≫ isoWhiskerRight u.symm H ≪≫ associator G F H ≪≫
      isoWhiskerLeft G α ≪≫ (associator G F K).symm ≪≫ isoWhiskerRight u K ≪≫ K.leftUnitor
    have hβ X : β.hom.app X = H.map (u.inv.app X) ≫ α.hom.app (G.obj X) ≫ K.map (u.hom.app X) := by
      simp [β]
    have hβ' : NatTrans.IsMonoidal β.hom := by
      simp only [β, Iso.trans_hom, Iso.symm_hom, isoWhiskerRight_hom, isoWhiskerLeft_hom]
      infer_instance
    refine ⟨β, ⟨hβ', fun X => ?_, ?_⟩, fun γ hγ => ?_⟩
    · rw [hβ]
      exact (hH.isUnitary_map (IsUnitary.inv (e := u.app X) (hu X))).comp
        ((h2 _).comp (hK.isUnitary_map (hu X)))
    · have h5 : α.hom.app (G.obj Q) =
          H.map (F.map i.hom) ≫ α.hom.app P ≫ K.map (F.map i.inv) := by
        rw [← Category.assoc]
        exact (Iso.eq_comp_inv (K.mapIso (F.mapIso i))).2 (α.hom.naturality i.hom).symm
      have hu1 : F.map i.hom ≫ j.hom = u.hom.app Q := (F.mapIso i).hom_inv_id_assoc _
      have hu2 : j.inv ≫ F.map i.inv = u.inv.app Q := by
        rw [← cancel_epi (u.hom.app Q), Iso.hom_inv_id_app, ← hu1]
        simp
      have h6 : H.map (u.inv.app Q) ≫ H.map (F.map i.hom) ≫ H.map j.hom = 𝟙 _ := by
        rw [← H.map_comp, ← H.map_comp, hu1, Iso.inv_hom_id_app]
        exact H.map_id _
      have h7 : K.map j.inv ≫ K.map (F.map i.inv) ≫ K.map (u.hom.app Q) = 𝟙 _ := by
        rw [← K.map_comp_assoc, hu2, ← K.map_comp, Iso.inv_hom_id_app]
        exact K.map_id _
      rw [hβ, h5, h3]
      change H.map (u.inv.app Q) ≫ (H.map (F.map i.hom) ≫ (H.map j.hom ≫ e.hom ≫ K.map j.inv) ≫
        K.map (F.map i.inv)) ≫ K.map (u.hom.app Q) = e.hom
      simp only [Category.assoc, h7, reassoc_of% h6]
      simp
    · have h5 := h4 (isoWhiskerLeft F γ) ⟨by
        have := hγ.1
        rw [isoWhiskerLeft_hom]
        infer_instance, fun X => hγ.2.1 _, ?_⟩
      · ext X
        have h6 := γ.hom.naturality (u.hom.app X)
        rw [hβ, ← h5]
        change _ = _ ≫ γ.hom.app _ ≫ _
        rw [← h6, ← H.map_comp_assoc]
        simp
      · change γ.hom.app _ = _
        have h6 := γ.hom.naturality j.hom
        rw [hγ.2.2] at h6
        rw [← cancel_mono (K.map j.hom), ← h6]
        simp [← K.map_comp]

end FurtherTheorems.CategoryWithDuals
