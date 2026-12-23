/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ActionIso

/-!
# Isomorphisms over the elements of an acting group, moved by elements

## Main definitions

* `TensorCat.GroupAction.moveIso`: an isomorphism over `b`, moved by `a`, as one over `c` to a moved
  object.

## Main results

* `TensorCat.GroupAction.moveIso_comp`: composition.
* `FurtherTheory.GraphHQFT.tensorIso_trans`, `tensorIso_map`, `signedIso_trans`, `signedIso_map`:
  tensor products and duals of composites with isomorphisms in the category.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (F : C ⥤ C) [F.Monoidal]

theorem tensorIso_trans {m n l : ℕ} {X : Fin m → C} {Y : Fin n → C} {Z : Fin l → C} (h₁ : m = n)
    (h₂ : n = l) (f : ∀ i, X i ≅ Y (i.cast h₁)) (g : ∀ i, Y i ≅ F.obj (Z (i.cast h₂))) :
    tensorIso (𝟭 C) h₁ f ≪≫ tensorIso F h₂ g =
      tensorIso F (h₁.trans h₂) fun i => f i ≪≫ g (i.cast h₁) := by
  have h := tensorIso_transIso F.rightUnitor (F := 𝟭 C) h₁ h₂ (h₁.trans h₂) f g
  simp only [transIso_rightUnitor] at h
  exact h.symm

theorem tensorIso_map {m n l : ℕ} {X : Fin m → C} {Y : Fin n → C} {Z : Fin l → C} (h₁ : m = n)
    (h₂ : n = l) (f : ∀ i, X i ≅ F.obj (Y (i.cast h₁))) (g : ∀ i, Y i ≅ Z (i.cast h₂)) :
    tensorIso F h₁ f ≪≫ F.mapIso (tensorIso (𝟭 C) h₂ g) =
      tensorIso F (h₁.trans h₂) fun i => f i ≪≫ F.mapIso (g (i.cast h₁)) := by
  have h := tensorIso_transIso (Functor.leftUnitor F) (F' := 𝟭 C) h₁ h₂ (h₁.trans h₂) f g
  simp only [transIso_leftUnitor] at h
  exact h.symm

variable [RightRigidCategory C]

theorem signedIso_map {X Y Z : C} (f : X ≅ F.obj Y) (g : Y ≅ Z) {e e' e'' : Bool} (h₁ : e = e')
    (h₂ : e' = e'') : signedIso F f h₁ ≪≫ F.mapIso (signedIso (𝟭 C) g h₂) =
      signedIso F (f ≪≫ F.mapIso g) (h₁.trans h₂) := by
  have h := signedIso_transIso (Functor.leftUnitor F) (F' := 𝟭 C) f g h₁ h₂ (h₁.trans h₂)
  simp only [transIso_leftUnitor] at h
  exact h.symm

theorem signedIso_trans {X Y Z : C} (f : X ≅ Y) (g : Y ≅ F.obj Z) {e e' e'' : Bool} (h₁ : e = e')
    (h₂ : e' = e'') : signedIso (𝟭 C) f h₁ ≪≫ signedIso F g h₂ =
      signedIso F (f ≪≫ g) (h₁.trans h₂) := by
  have h := signedIso_transIso F.rightUnitor (F := 𝟭 C) f g h₁ h₂ (h₁.trans h₂)
  simp only [transIso_rightUnitor] at h
  exact h.symm

end FurtherTheory.GraphHQFT

namespace TensorCat.GroupAction

open FurtherTheory.GraphHQFT

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C) {a b c d e : G} {X Y Z X' Y' : C}

/-- An isomorphism `X ≅ F b Y`, moved by `a`, as an isomorphism over `c` to the object `F d Y`. -/
def moveIso (h : c * d = a * b) (f : X ≅ (T.F b).obj Y) :
    (T.F a).obj X ≅ (T.F c).obj ((T.F d).obj Y) :=
  T.compIso rfl (Iso.refl _) f ≪≫ T.splitIso h Y

theorem compIso_moveIso (h : c * d = a * b) (f : X ≅ (T.F b).obj Y) (h₁ : c * d = e)
    (h₂ : a * b = e) :
    T.compIso h₁ (T.moveIso h f) (Iso.refl _) = T.compIso h₂ (Iso.refl _) f := by
  subst h₂
  ext
  simp [moveIso, compIso, transIso, splitIso]

/-- Moved isomorphisms are composed. -/
theorem moveIso_comp {b' b'' c' c'' d' : G} (h : c * d = a * b) (h' : c' * d' = d * b')
    (f : X ≅ (T.F b).obj Y) (f' : Y ≅ (T.F b').obj Z) (hb : b * b' = b'') (hc : c * c' = c'')
    (h'' : c'' * d' = a * b'') : T.compIso hc (T.moveIso h f) (T.moveIso h' f') =
      T.moveIso h'' (T.compIso hb f f') := by
  refine T.compIso_left_inj (b := d') (c := a * b'') h'' (Iso.refl _) ?_
  rw [T.compIso_moveIso h'' _ h'' rfl, T.compIso_assoc _ _ _ hc h'' rfl (by
      rw [← mul_assoc, hc, h'']), T.compIso_moveIso h' _ rfl h'.symm]
  have h₁ : c * d * b' = a * b'' := by rw [h, mul_assoc, hb]
  rw [← T.compIso_assoc (T.moveIso h f) (Iso.refl _) f' rfl h₁ h'.symm,
    T.compIso_moveIso h f rfl h.symm, T.compIso_assoc _ _ _ _ _ hb rfl]

/-- A moved isomorphism, followed by another one. -/
theorem compIso_moveIso_comp {b' b'' e' : G} (h : c * d = a * b) (f : X ≅ (T.F b).obj Y)
    (g : Y ≅ (T.F b').obj Z) (hb : b * b' = b'') (h₁ : d * b' = e') (h₂ : c * e' = e)
    (h₃ : a * b'' = e) : T.compIso h₂ (T.moveIso h f) (T.compIso h₁ (Iso.refl _) g) =
      T.compIso h₃ (Iso.refl _) (T.compIso hb f g) := by
  have h₄ : c * d * b' = e := by rw [mul_assoc, h₁, h₂]
  rw [← T.compIso_assoc (T.moveIso h f) (Iso.refl _) g rfl h₄ h₁, T.compIso_moveIso h f rfl h.symm,
    T.compIso_assoc _ _ _ _ _ hb h₃]

/-- An isomorphism at the end of both factors of a quotient does not matter. -/
theorem compIso_trans_symm (h : a * b = c) (f : X ≅ (T.F a).obj Y) (f' : X' ≅ (T.F a).obj Y)
    (g : Y ≅ (T.F b).obj Z) :
    T.compIso h f g ≪≫ (T.compIso h f' g).symm = f ≪≫ f'.symm := by
  ext
  simp [compIso, transIso]

/-- An isomorphism at the beginning of both factors of a quotient. -/
theorem compIso_trans_symm_trans (h : a * b = c) (f : X ≅ (T.F a).obj Y) (f' : X' ≅ (T.F a).obj Y')
    (g : Y ≅ (T.F b).obj Z) (g' : Y' ≅ (T.F b).obj Z) :
    (T.compIso h f g ≪≫ (T.compIso h f' g').symm) ≪≫ f' =
      f ≪≫ (T.F a).mapIso (g ≪≫ g'.symm) := by
  ext
  simp [compIso, transIso]

end TensorCat.GroupAction

end
