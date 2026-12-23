/-
Equivalences that respect products respect units.
-/
import Canon.Lemmas.HigherFusion.Pants.MatchedProducts

/-!
# Units come for free

An equivalence of monoidal categories with natural isomorphisms `H a ⊗ H b ≅ H (a ⊗ b)` that satisfy
the law of association respects the units in one way.

* `HigherFusion.Pants.exists_unitIso`: the comparison of the units.
-/

universe v w v' w'

open CategoryTheory MonoidalCategory

namespace HigherFusion.Pants

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B'] {H : B ⥤ B'}
  {δ : H.prod H ⋙ tensor B' ≅ tensor B ⋙ H}

/-- **Equivalences that respect products respect units.** -/
theorem exists_unitIso [H.IsEquivalence] (assoc : ∀ a b c, AssocAt δ a b c) :
    ∃ ε : 𝟙_ B' ≅ H.obj (𝟙_ B), (∀ a, LeftUnitAt δ ε a) ∧ ∀ a, RightUnitAt δ ε a := by
  let l (a : B) : H.obj (𝟙_ B) ⊗ H.obj a ≅ H.obj a := muIso δ (𝟙_ B) a ≪≫ H.mapIso (λ_ a)
  let e := H.objPreimage (𝟙_ B')
  let i : H.obj e ≅ 𝟙_ B' := H.objObjPreimageIso (𝟙_ B')
  let ε : H.obj (𝟙_ B) ≅ 𝟙_ B' :=
    (ρ_ _).symm ≪≫ whiskerLeftIso _ i.symm ≪≫ l e ≪≫ i
  have hμl {a a' : B} (f : a ⟶ a') (b : B) :
      H.map f ▷ H.obj b ≫ (muIso δ a' b).hom = (muIso δ a b).hom ≫ H.map (f ▷ b) := by
    have h := muIso_naturality δ f (𝟙 b)
    rwa [H.map_id, tensorHom_id, tensorHom_id] at h
  have hμr (a : B) {b b' : B} (f : b ⟶ b') :
      H.obj a ◁ H.map f ≫ (muIso δ a b').hom = (muIso δ a b).hom ≫ H.map (a ◁ f) := by
    have h := muIso_naturality δ (𝟙 a) f
    rwa [H.map_id, id_tensorHom, id_tensorHom] at h
  have hl {a b : B} (f : a ⟶ b) : H.obj (𝟙_ B) ◁ H.map f ≫ (l b).hom = (l a).hom ≫ H.map f := by
    simp only [l, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, reassoc_of% hμr]
    rw [← H.map_comp, ← H.map_comp, leftUnitor_naturality]
  have h₁ (a b : B) : (l a).hom ▷ H.obj b ≫ (muIso δ a b).hom =
      (α_ _ _ _).hom ≫ H.obj (𝟙_ B) ◁ (muIso δ a b).hom ≫ (l (a ⊗ b)).hom := by
    have h := assoc (𝟙_ B) a b
    rw [AssocAt] at h
    simp only [l, Iso.trans_hom, Functor.mapIso_hom, comp_whiskerRight, Category.assoc, hμl]
    rw [← reassoc_of% h, ← H.map_comp, leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]
  have h₂ (a b : B) : ((muIso δ a (𝟙_ B)).hom ≫ H.map (ρ_ a).hom) ▷ H.obj b =
      (α_ _ _ _).hom ≫ H.obj a ◁ (l b).hom := by
    have h := assoc a (𝟙_ B) b
    rw [AssocAt] at h
    rw [← cancel_mono (muIso δ a b).hom]
    simp only [l, Iso.trans_hom, Functor.mapIso_hom, comp_whiskerRight, whiskerLeft_comp,
      Category.assoc, hμl, hμr]
    rw [← reassoc_of% h, ← H.map_comp, triangle]
  have left (b : B) : (l b).hom = ε.hom ▷ H.obj b ≫ (λ_ (H.obj b)).hom := by
    obtain ⟨θ, hθ⟩ := H.map_surjective ((muIso δ e b).inv ≫ i.hom ▷ H.obj b ≫ (λ_ (H.obj b)).hom)
    have h := h₁ e b =≫ H.map θ
    simp only [Category.assoc] at h
    rw [← hl] at h
    rw [← whiskerLeft_comp_assoc, hθ, Iso.hom_inv_id_assoc, whiskerLeft_comp] at h
    simp only [ε, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, comp_whiskerRight,
      Category.assoc]
    rw [h, associator_naturality_middle_assoc, Category.assoc, ← whiskerLeft_comp_assoc,
      ← comp_whiskerRight, i.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp,
      triangle_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  have cancel {X Y : B'} {f g : X ⟶ Y} (h : f ▷ H.obj e = g ▷ H.obj e) : f = g := by
    have h' : f ▷ 𝟙_ B' = g ▷ 𝟙_ B' := by
      rw [← cancel_epi (X ◁ i.hom), whisker_exchange, h, whisker_exchange]
    rwa [whiskerRight_id, whiskerRight_id, cancel_epi, cancel_mono] at h'
  refine ⟨ε.symm, fun a => ?_, fun a => ?_⟩
  · have h := ε.inv ▷ H.obj a ≫= left a
    rw [← comp_whiskerRight_assoc, ε.inv_hom_id, id_whiskerRight, Category.id_comp] at h
    exact h.symm
  · have h := h₂ a e
    rw [left, whiskerLeft_comp, ← associator_naturality_middle_assoc, triangle,
      ← comp_whiskerRight] at h
    rw [RightUnitAt, cancel h, ← whiskerLeft_comp_assoc]
    simp

end HigherFusion.Pants
