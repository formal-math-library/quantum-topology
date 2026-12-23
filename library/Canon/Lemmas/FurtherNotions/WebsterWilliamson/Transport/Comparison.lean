import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Functors and maps to and from the identity

Let `P` be a functor between two categories with endofunctors that map to the identity. If the
endofunctor of the target inverts the images of these maps, it can be compared with that of the
source. The same is true for endofunctors with maps from the identity. The condition can be checked
after functors that reflect isomorphisms.
-/

open CategoryTheory

namespace FurtherNotions.WebsterWilliamson

variable {D D' : Type*} [Category* D] [Category* D'] (P : D ⥤ D')

section ToId

variable {S : D ⥤ D} (τ : S ⟶ 𝟭 D) {S' : D' ⥤ D'} (τ' : S' ⟶ 𝟭 D')

/-- If `S'` inverts the images of the maps `S ⟶ 𝟭`, there are maps from `S'` after `P` to `P` after
`S`. -/
theorem exists_comparison_toId (h : ∀ E, IsIso (S'.map (P.map (τ.app E)))) :
    ∃ b : P ⋙ S' ⟶ S ⋙ P, (∀ E, b.app E ≫ P.map (τ.app E) = τ'.app (P.obj E)) ∧
      ∀ E, IsIso (τ'.app (P.obj (S.obj E))) → IsIso (b.app E) := by
  refine ⟨{ app E := inv (S'.map (P.map (τ.app E))) ≫ τ'.app (P.obj (S.obj E))
            naturality E F f := ?_ }, fun E ↦ ?_, fun E _ ↦ ?_⟩
  · have h₂ := congrArg (fun g ↦ S'.map (P.map g)) (τ.naturality f)
    have h₃ := τ'.naturality (P.map (S.map f))
    dsimp at h₂ h₃ ⊢
    simp only [Functor.map_comp] at h₂
    rw [← cancel_epi (S'.map (P.map (τ.app E))), Category.assoc, IsIso.hom_inv_id_assoc, ← h₃,
      ← reassoc_of% h₂, IsIso.hom_inv_id_assoc]
  · have h₃ := τ'.naturality (P.map (τ.app E))
    dsimp at h₃ ⊢
    rw [Category.assoc, ← h₃, IsIso.inv_hom_id_assoc]
  · infer_instance

variable {C C' : Type*} [Category* C] [Category* C'] {U : D ⥤ C} {U' : D' ⥤ C'}
  [U'.ReflectsIsomorphisms] {Q : C ⥤ C'} (d : P ⋙ U' ≅ U ⋙ Q) {S₀ : C ⥤ C} {τ₀ : S₀ ⟶ 𝟭 C}
  {S₀' : C' ⥤ C'} {τ₀' : S₀' ⟶ 𝟭 C'} (i : S ⋙ U ≅ U ⋙ S₀)
  (hi : ∀ E, U.map (τ.app E) = i.hom.app E ≫ τ₀.app (U.obj E)) (i' : S' ⋙ U' ≅ U' ⋙ S₀')
  (hi' : ∀ E, U'.map (τ'.app E) = i'.hom.app E ≫ τ₀'.app (U'.obj E))

include d i hi i' hi'

/-- The comparison is an isomorphism if the functors lie over others for which it is. -/
theorem exists_iso_comparison_toId (h : ∀ E, IsIso (S₀'.map (Q.map (τ₀.app E))))
    (h' : ∀ E, IsIso (τ₀'.app (Q.obj (S₀.obj E)))) :
    ∃ b : P ⋙ S' ⟶ S ⋙ P, (∀ E, b.app E ≫ P.map (τ.app E) = τ'.app (P.obj E)) ∧
      ∀ E, IsIso (b.app E) := by
  obtain ⟨b, hb, hb'⟩ := exists_comparison_toId P τ τ' fun E ↦ by
    let N : P ⋙ S' ⋙ U' ≅ U ⋙ Q ⋙ S₀' :=
      Functor.isoWhiskerLeft P i' ≪≫ Functor.isoWhiskerRight d S₀'
    have h₁ : IsIso (S₀'.map (Q.map (U.map (τ.app E)))) := by
      rw [hi, Q.map_comp, S₀'.map_comp]
      exact IsIso.comp_isIso' inferInstance (h _)
    have h₂ : IsIso (U'.map (S'.map (P.map (τ.app E)))) := (NatIso.isIso_map_iff N (τ.app E)).2 h₁
    exact isIso_of_reflects_iso _ U'
  refine ⟨b, hb, fun E ↦ hb' E ?_⟩
  have h₁ := (NatTrans.isIso_app_iff_of_iso τ₀'
    (d.app (S.obj E) ≪≫ Q.mapIso (i.app E))).2 (h' (U.obj E))
  have h₂ : IsIso (U'.map (τ'.app (P.obj (S.obj E)))) := by
    rw [hi']
    exact IsIso.comp_isIso' inferInstance h₁
  exact isIso_of_reflects_iso _ U'

end ToId

section FromId

variable {T : D ⥤ D} (η : 𝟭 D ⟶ T) {T' : D' ⥤ D'} (η' : 𝟭 D' ⟶ T')

/-- If the map from the identity to `T'` is invertible at the images of the values of `T`, there are
maps from `T'` after `P` to `P` after `T`. -/
theorem exists_comparison_fromId (h : ∀ E, IsIso (η'.app (P.obj (T.obj E)))) :
    ∃ c : P ⋙ T' ⟶ T ⋙ P, (∀ E, η'.app (P.obj E) ≫ c.app E = P.map (η.app E)) ∧
      ∀ E, IsIso (T'.map (P.map (η.app E))) → IsIso (c.app E) := by
  refine ⟨{ app E := T'.map (P.map (η.app E)) ≫ inv (η'.app (P.obj (T.obj E)))
            naturality E F f := ?_ }, fun E ↦ ?_, fun E _ ↦ ?_⟩
  · have h₂ := congrArg (fun g ↦ T'.map (P.map g)) (η.naturality f)
    have h₃ := η'.naturality (P.map (T.map f))
    dsimp at h₂ h₃ ⊢
    simp only [Functor.map_comp] at h₂
    rw [← cancel_mono (η'.app (P.obj (T.obj F)))]
    simp only [Category.assoc, h₃, IsIso.inv_hom_id_assoc, h₂, IsIso.inv_hom_id, Category.comp_id]
  · have h₃ := η'.naturality (P.map (η.app E))
    dsimp at h₃ ⊢
    rw [← reassoc_of% h₃, IsIso.hom_inv_id, Category.comp_id]
  · infer_instance

variable {C C' : Type*} [Category* C] [Category* C'] {U : D ⥤ C} {U' : D' ⥤ C'}
  [U'.ReflectsIsomorphisms] {Q : C ⥤ C'} (d : P ⋙ U' ≅ U ⋙ Q) {T₀ : C ⥤ C} {η₀ : 𝟭 C ⟶ T₀}
  {T₀' : C' ⥤ C'} {η₀' : 𝟭 C' ⟶ T₀'} (j : T ⋙ U ≅ U ⋙ T₀)
  (hj : ∀ E, U.map (η.app E) ≫ j.hom.app E = η₀.app (U.obj E)) (j' : T' ⋙ U' ≅ U' ⋙ T₀')
  (hj' : ∀ E, U'.map (η'.app E) ≫ j'.hom.app E = η₀'.app (U'.obj E))

include d j hj j' hj'

/-- The comparison is an isomorphism where the comparison of the endofunctors below is one. -/
theorem exists_iso_comparison_fromId (h : ∀ E, IsIso (η₀'.app (Q.obj (T₀.obj E)))) :
    ∃ c : P ⋙ T' ⟶ T ⋙ P, (∀ E, η'.app (P.obj E) ≫ c.app E = P.map (η.app E)) ∧
      ∀ E, IsIso (T₀'.map (Q.map (η₀.app (U.obj E)))) → IsIso (c.app E) := by
  obtain ⟨c, hc, hc'⟩ := exists_comparison_fromId P η η' fun E ↦ by
    have h₁ := (NatTrans.isIso_app_iff_of_iso η₀'
      (d.app (T.obj E) ≪≫ Q.mapIso (j.app E))).2 (h (U.obj E))
    have h₂ : IsIso (U'.map (η'.app (P.obj (T.obj E)))) := by
      have h₃ : IsIso (U'.map (η'.app (P.obj (T.obj E))) ≫ j'.hom.app (P.obj (T.obj E))) := by
        rw [hj']
        exact h₁
      exact IsIso.of_isIso_comp_right _ (j'.hom.app (P.obj (T.obj E)))
    exact isIso_of_reflects_iso _ U'
  refine ⟨c, hc, fun E hE ↦ hc' E ?_⟩
  let N : P ⋙ T' ⋙ U' ≅ U ⋙ Q ⋙ T₀' := Functor.isoWhiskerLeft P j' ≪≫ Functor.isoWhiskerRight d T₀'
  have h₁ : IsIso (T₀'.map (Q.map (U.map (η.app E)))) := by
    have h₂ : IsIso (T₀'.map (Q.map (U.map (η.app E))) ≫ T₀'.map (Q.map (j.hom.app E))) := by
      rw [← T₀'.map_comp, ← Q.map_comp, hj]
      exact hE
    exact IsIso.of_isIso_comp_right _ (T₀'.map (Q.map (j.hom.app E)))
  have h₂ : IsIso (U'.map (T'.map (P.map (η.app E)))) := (NatIso.isIso_map_iff N (η.app E)).2 h₁
  exact isIso_of_reflects_iso _ U'

end FromId

end FurtherNotions.WebsterWilliamson
