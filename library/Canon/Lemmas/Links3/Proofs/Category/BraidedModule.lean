import Canon.Other.Proofs.Category.BraidedModuleCategory
import Canon.TensorCat.BraidedModule
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Braided module categories, on the left and on the right

A proof in the library takes braided module categories over `A` with `A` acting on the left
(`Canon.BraidedModuleCategory`).  Such a category is a right module category over the monoidal
opposite of `A`, and the loops of the proof are the inverses of the automorphisms of an official
braided module structure (`TensorCat.BraidedModuleCategory`).

## Main result

* `Published3.Links.BraidedModule.exists_loop_iff`
-/

universe v u v' u'

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite

namespace Published3.Links.BraidedModule

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v'} M] [MonoidalLeftAction A M]

/-- **Braided module categories.**  Automorphisms of `X ⊙ₗ m` are the loops of a braided module
category in the sense of the proof exactly when their inverses are the automorphisms of an official
one, for `M` as a right module category over the monoidal opposite of `A`. -/
theorem exists_loop_iff (loop : ∀ (X : A) (m : M), X ⊙ₗ m ≅ X ⊙ₗ m) :
    letI := MonoidalRightAction.monoidalOppositeRightAction A M
    (∃ B : Canon.BraidedModuleCategory A M, B.loop = loop) ↔
      ∃ B : TensorCat.BraidedModuleCategory Aᴹᵒᵖ M, ∀ m X, B.aut m (mop X) = (loop X m).symm := by
  let := MonoidalRightAction.monoidalOppositeRightAction A M
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨{ aut := fun m X => (B.loop X.unmop m).symm
              aut_naturality := fun {m m' x x'} f g => ?_
              aut_action := fun m x y => ?_
              aut_tensor := fun m x y => ?_ }, fun _ _ => rfl⟩
    · change (g.unmop ⊙ₗₘ f) ≫ (B.loop _ m').inv = (B.loop _ m).inv ≫ (g.unmop ⊙ₗₘ f)
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, actionHom_def, Category.assoc,
        B.loop_naturality_right, ← Category.assoc, ← Category.assoc, B.loop_naturality_left]
    · change (B.loop y.unmop (x.unmop ⊙ₗ m)).inv = (αₗ y.unmop x.unmop m).inv ≫
        (β_ x.unmop y.unmop).inv ⊵ₗ m ≫ (αₗ x.unmop y.unmop m).hom ≫
          x.unmop ⊴ₗ (B.loop y.unmop m).inv ≫ (αₗ x.unmop y.unmop m).inv ≫
            (β_ y.unmop x.unmop).inv ⊵ₗ m ≫ (αₗ y.unmop x.unmop m).hom
      refine (IsIso.Iso.inv_hom _).symm.trans (IsIso.inv_eq_of_hom_inv_id ?_)
      rw [B.loop_action]
      simp
    · change (B.loop (y.unmop ⊗ x.unmop) m).inv = (β_ y.unmop x.unmop).hom ⊵ₗ m ≫
        (β_ x.unmop y.unmop).hom ⊵ₗ m ≫ (αₗ y.unmop x.unmop m).hom ≫
          (B.loop y.unmop (x.unmop ⊙ₗ m)).inv ≫ y.unmop ⊴ₗ (B.loop x.unmop m).inv ≫
            (αₗ y.unmop x.unmop m).inv
      have hn := B.loop_naturality_left
        ((β_ y.unmop x.unmop).hom ≫ (β_ x.unmop y.unmop).hom) m
      refine (IsIso.Iso.inv_hom _).symm.trans (IsIso.inv_eq_of_hom_inv_id ?_)
      rw [← comp_actionHomLeft_assoc, ← reassoc_of% hn, B.loop_tensor]
      simp [-actionHomLeft_action, -whiskerLeft_actionHomLeft]
  · rintro ⟨B, hB⟩
    have hn : ∀ {X X' : A} {m m' : M} (f : X ⟶ X') (g : m ⟶ m'),
        (f ⊙ₗₘ g) ≫ (loop X' m').hom = (loop X m).hom ≫ (f ⊙ₗₘ g) := fun {X X' m m'} f g => by
      have h := B.aut_naturality g f.mop
      rw [hB, hB] at h
      change (f ⊙ₗₘ g) ≫ (loop X' m').inv = (loop X m).inv ≫ (f ⊙ₗₘ g) at h
      rw [← Iso.inv_comp_eq, ← reassoc_of% h]
      simp
    refine ⟨{ loop := loop
              loop_naturality_left := fun f m => ?_
              loop_naturality_right := fun X _ _ g => ?_
              loop_action := fun X Y m => ?_
              loop_tensor := fun X Y m => ?_ }, rfl⟩
    · simpa using hn f (𝟙 m)
    · simpa using hn (𝟙 X) g
    · have h := B.aut_action m (mop Y) (mop X)
      rw [hB, hB] at h
      change (loop X (Y ⊙ₗ m)).inv = (αₗ X Y m).inv ≫ (β_ Y X).inv ⊵ₗ m ≫ (αₗ Y X m).hom ≫
        Y ⊴ₗ (loop X m).inv ≫ (αₗ Y X m).inv ≫ (β_ X Y).inv ⊵ₗ m ≫ (αₗ X Y m).hom at h
      refine (IsIso.Iso.inv_inv _).symm.trans (IsIso.inv_eq_of_hom_inv_id ?_)
      rw [h]
      simp
    · have h := B.aut_tensor m (mop Y) (mop X)
      rw [hB] at h
      rw [hB, hB] at h
      change (loop (X ⊗ Y) m).inv = (β_ X Y).hom ⊵ₗ m ≫ (β_ Y X).hom ⊵ₗ m ≫ (αₗ X Y m).hom ≫
        (loop X (Y ⊙ₗ m)).inv ≫ X ⊴ₗ (loop Y m).inv ≫ (αₗ X Y m).inv at h
      have hn' := hn ((β_ Y X).inv ≫ (β_ X Y).inv) (𝟙 m)
      rw [actionHom_id, ← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at hn'
      refine (IsIso.Iso.inv_inv _).symm.trans (IsIso.inv_eq_of_hom_inv_id ?_)
      rw [reassoc_of% hn', h]
      simp [-actionHomLeft_action, -whiskerLeft_actionHomLeft]

end Published3.Links.BraidedModule
