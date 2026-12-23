import Canon.Lemmas.LanglandsSatake.Window.Transition
import Mathlib.CategoryTheory.HomCongr

/-!
# Realisations from the products with the distinguished object

Let the windows `(a, b)` sit fully faithfully in the windows `(0, b)`, compatibly with the lifts,
and let the product with the lift of the distinguished object at `(0, a)` be that inclusion,
naturally. With one step of the transition at the windows from `0` this is a realisation.

## Main definitions

* `LanglandsSatake.Window.Realisation.ofUnit`
-/

noncomputable section

universe v u v' u'

open CategoryTheory

namespace LanglandsSatake.Window.Realisation

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)] (W : Product S) {C : Type u'}
  [Category.{v'} C] (lev : C → ℕ) (one : C) (hone : lev one = 0)
  (L : ∀ a b, Below lev (b - a) ⥤ S a b)
  (hL : ∀ c, 0 < c → ∀ A B : Below lev (c - 0),
    Function.Bijective fun f : A ⟶ B => (L 0 c).map f)
  (J : ∀ {a b : ℕ}, a < b → (S a b ⥤ S 0 b))
  (hJ : ∀ {a b : ℕ} (h : a < b) (X Y : S a b), Function.Bijective fun f : X ⟶ Y => (J h).map f)
  (ι : ∀ {a b : ℕ} (h : a < b), L a b ⋙ J h ≅
    ObjectProperty.ιOfLE (show (fun A => lev A ≤ b - a : ObjectProperty C) ≤
      (fun A => lev A ≤ b - 0 : ObjectProperty C) from
        fun _ hA => Nat.le_trans hA (Nat.sub_le_sub_left (Nat.zero_le a) b)) ⋙ L 0 b)
  (β : ∀ {a b : ℕ} (_ : 0 < a) (h : a < b),
    (W.tensor 0 a b).flip.obj ((L 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅ J h)
  (step : ∀ (b : ℕ) (_ : 0 < b) (A : C) (hA : lev A ≤ b - 0),
    W.prod ((L b (b + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ((L 0 b).obj ⟨A, hA⟩) ≅
      (L 0 (b + 1)).obj ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩)
  (step_naturality : ∀ (b : ℕ) (hb : 0 < b) (A B : Below lev (b - 0)) (f : A ⟶ B),
    W.wl _ ((L 0 b).map f) ≫ (step b hb B.1 B.2).hom = (step b hb A.1 A.2).hom ≫
      (L 0 (b + 1)).map (ObjectProperty.homMk f.hom))

include hL hJ ι β step_naturality in
/-- **A realisation from the products with the distinguished object.** -/
def ofUnit : Realisation W C where
  lev := lev
  one := one
  lev_one := hone
  L := L
  L_bijective := hL
  wr_bijective a b ha hab X Y := by
    have h : (fun f : X ⟶ Y => W.wr f ((L 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)) =
        (fun g => (β ha hab).hom.app X ≫ g ≫ (β ha hab).inv.app Y) ∘ fun f => (J hab).map f :=
      funext fun f => by
        simp only [Function.comp]
        rw [(β ha hab).inv.naturality, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
        rfl
    rw [h]
    exact (((β ha hab).app X).symm.homCongr ((β ha hab).app Y).symm).bijective.comp (hJ hab X Y)
  base a b ha hab A hA := (β ha hab).app ((L a b).obj ⟨A, hA⟩) ≪≫ (ι hab).app ⟨A, hA⟩
  base_naturality a b ha hab A B f := by
    simp only [Iso.trans_hom, Iso.app_hom]
    erw [(β ha hab).hom.naturality_assoc, (ι hab).hom.naturality f]
    rw [Category.assoc]
    rfl
  step := step
  step_naturality := step_naturality

end LanglandsSatake.Window.Realisation

end
