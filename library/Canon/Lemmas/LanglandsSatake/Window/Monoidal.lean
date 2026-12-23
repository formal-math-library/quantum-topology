import Canon.Lemmas.LanglandsSatake.Window.Unitors
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The monoidal category of a closed realisation

The product functor, the associator and the unitors of a closed realisation satisfy the pentagon
and the triangle, which are the pentagon of the associative product read at one window. So the
category is monoidal, with the distinguished object as unit.

## Main definitions

* `LanglandsSatake.Window.Realisation.Closure.monoidalCategory`.
-/

noncomputable section

universe v u v' u'

open CategoryTheory MonoidalCategory

namespace LanglandsSatake.Window

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)]

namespace Realisation.Closure

variable {W : Product S} {C : Type u'} [Category.{v'} C] {R : Realisation W C} (T : R.Closure)

theorem associator_naturality {A A' B B' D D' : C} (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') :
    T.tensorHom (T.tensorHom f g) h ≫ (T.associator A' B' D').hom =
      (T.associator A B D).hom ≫ T.tensorHom f (T.tensorHom g h) := by
  obtain ⟨b, hb⟩ : ∃ b, b = R.gap D + R.gap D' := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = b + (R.gap B + R.gap B') := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = c + (R.gap A + R.gap A') := ⟨_, rfl⟩
  have hD : 0 + R.gap D ≤ b := by omega
  have hD' : 0 + R.gap D' ≤ b := by omega
  have hB : b + R.gap B ≤ c := by omega
  have hB' : b + R.gap B' ≤ c := by omega
  have hA : c + R.gap A ≤ d := by omega
  have hA' : c + R.gap A' ≤ d := by omega
  have hd₀ : 0 < d := ((R.lt_of_gap_le hD).trans (R.lt_of_gap_le hB)).trans (R.lt_of_gap_le hA)
  refine R.map_injective hd₀ (T.lev_obj_le_sub hD (T.gap_obj_le hB hA))
    (T.lev_obj_le_sub (T.gap_obj_le hD' hB') hA') ?_
  rw [← cancel_mono (T.rightBracket hD' hB' hA').hom,
    R.map_comp _ _ _ (T.lev_obj_le_sub hD' (T.gap_obj_le hB' hA')),
    R.map_comp _ _ _ (T.lev_obj_le_sub (T.gap_obj_le hD hB) hA)]
  simp only [Category.assoc]
  rw [T.iso_associator hD' hB' hA']
  have hR : R.map 0 d (T.tensorHom f (T.tensorHom g h)) (T.lev_obj_le_sub (T.gap_obj_le hD hB) hA)
      (T.lev_obj_le_sub (T.gap_obj_le hD' hB') hA') ≫ (T.rightBracket hD' hB' hA').hom =
      (T.rightBracket hD hB hA).hom ≫
        W.wr (R.map c d f (R.lev_le_sub hA) (R.lev_le_sub hA')) _ ≫
          W.wl _ (W.wr (R.map b c g (R.lev_le_sub hB) (R.lev_le_sub hB')) _ ≫
            W.wl _ (R.map 0 b h (R.lev_le_sub hD) (R.lev_le_sub hD'))) := by
    simp only [rightBracket, Iso.trans_hom, Product.wlIso_hom, Category.assoc]
    rw [T.iso_naturality_assoc f _ (T.gap_obj_le hD hB) hA (T.gap_obj_le hD' hB') hA', ← W.wl_comp,
      T.iso_naturality g h hD hB hD' hB', W.wl_comp, W.exchange_assoc]
  rw [hR, ← Category.assoc, T.iso_associator hD hB hA]
  simp only [leftBracket, Iso.trans_hom, Product.wrIso_hom, W.wl_comp, Category.assoc]
  rw [T.iso_naturality_assoc _ h hD (T.gap_obj_le hB hA) hD' (T.gap_obj_le hB' hA'),
    W.exchange_assoc, ← W.wr_comp_assoc, T.iso_naturality f g hB hA hB' hA', W.wr_comp, W.wr_comp]
  simp only [Category.assoc]
  rw [W.assoc_nat₃, W.assoc_nat₂_assoc, W.assoc_nat₁_assoc]

theorem rightUnitor_naturality {A A' : C} (f : A ⟶ A') :
    T.tensorHom f (𝟙 R.one) ≫ (T.rightUnitor A').hom = (T.rightUnitor A).hom ≫ f := by
  obtain ⟨c, hc⟩ : ∃ c, c = R.gap R.one + (R.gap A + R.gap A') := ⟨_, rfl⟩
  have hB : 0 + R.gap R.one ≤ R.gap R.one := (Nat.zero_add _).le
  have hA : R.gap R.one + R.gap A ≤ c := by omega
  have hA' : R.gap R.one + R.gap A' ≤ c := by omega
  refine R.map_injective ((R.lt_of_gap_le hB).trans (R.lt_of_gap_le hA))
    (T.lev_obj_le_sub hB hA) (lev_le_of_gap hB hA') ?_
  rw [R.map_comp _ _ _ (T.lev_obj_le_sub hB hA'), R.map_comp _ f _ (lev_le_of_gap hB hA),
    T.rightUnitAt_rightUnitor hB hA, T.rightUnitAt_rightUnitor hB hA',
    T.iso_naturality_assoc f _ hB hA hB hA', R.map_id, W.wl_id, Category.id_comp,
    R.right_naturality, Category.assoc]

theorem leftUnitor_naturality {A A' : C} (f : A ⟶ A') :
    T.tensorHom (𝟙 R.one) f ≫ (T.leftUnitor A').hom = (T.leftUnitor A).hom ≫ f := by
  obtain ⟨b, hb⟩ : ∃ b, b = R.gap A + R.gap A' := ⟨_, rfl⟩
  have hB : 0 + R.gap A ≤ b := by omega
  have hB' : 0 + R.gap A' ≤ b := by omega
  have hA : b + R.gap R.one ≤ b + R.gap R.one := le_rfl
  have hbc := R.lt_of_gap_le hA
  refine R.map_injective ((R.lt_of_gap_le hB).trans hbc) (T.lev_obj_le_sub hB hA)
    (Nat.le_trans (R.lev_le_sub hB') (Nat.sub_le_sub_right hbc.le 0)) ?_
  rw [R.map_comp _ _ _ (T.lev_obj_le_sub hB' hA),
    R.map_comp _ f _ (Nat.le_trans (R.lev_le_sub hB) (Nat.sub_le_sub_right hbc.le 0)),
    T.leftUnitAt_leftUnitor hB hA, T.leftUnitAt_leftUnitor hB' hA,
    T.iso_naturality_assoc _ f hB hA hB' hA, R.map_id, W.wr_id, Category.id_comp,
    R.left_naturality, Category.assoc]

theorem triangle (A D : C) :
    (T.associator A R.one D).hom ≫ T.tensorHom (𝟙 A) (T.leftUnitor D).hom =
      T.tensorHom (T.rightUnitor A).hom (𝟙 D) := by
  obtain ⟨b, hb⟩ : ∃ b, b = R.gap D := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = b + R.gap R.one := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = c + R.gap A := ⟨_, rfl⟩
  have hD : 0 + R.gap D ≤ b := by omega
  have hB : b + R.gap R.one ≤ c := by omega
  have hA : c + R.gap A ≤ d := by omega
  have hbc := R.lt_of_gap_le hB
  have hD' : 0 + R.gap D ≤ c := hD.trans hbc.le
  have hA' : b + R.gap A ≤ d := (Nat.add_le_add_right hbc.le _).trans hA
  refine R.map_injective ((R.lt_of_gap_le hD').trans (R.lt_of_gap_le hA))
    (T.lev_obj_le_sub hD (T.gap_obj_le hB hA)) (T.lev_obj_le_sub hD' hA) ?_
  rw [← cancel_mono (T.iso (A := A) hD hA').hom,
    T.iso_naturality _ _ hD (T.gap_obj_le hB hA) hD hA', R.map_id, W.wl_id, Category.comp_id,
    T.rightUnitAt_rightUnitor hB hA, R.map_comp _ _ _ (T.lev_obj_le_sub (T.gap_obj_le hD hB) hA),
    Category.assoc, ← T.iso_shift hD hbc hA,
    T.iso_naturality_assoc _ _ (T.gap_obj_le hD hB) hA hD' hA, R.map_id, W.wr_id,
    Category.id_comp, T.leftUnitAt_leftUnitor hD hB, W.wl_comp, Category.assoc]
  simp only [Realisation.shift, Iso.trans_hom, Iso.symm_hom, Product.wlIso_hom, Product.wrIso_hom,
    W.wl_hom_inv_assoc]
  have h := T.iso_associator hD hB hA
  simp only [rightBracket, leftBracket, Iso.trans_hom, Product.wlIso_hom,
    Product.wrIso_hom] at h
  rw [reassoc_of% h, W.wr_comp, Iso.hom_inv_id_assoc]

theorem pentagon (A B D E : C) :
    T.tensorHom (T.associator A B D).hom (𝟙 E) ≫ (T.associator A (T.obj B D) E).hom ≫
        T.tensorHom (𝟙 A) (T.associator B D E).hom =
      (T.associator (T.obj A B) D E).hom ≫ (T.associator A B (T.obj D E)).hom := by
  obtain ⟨p, hp⟩ : ∃ p, p = R.gap E := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = p + R.gap D := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = q + R.gap B := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = r + R.gap A := ⟨_, rfl⟩
  have hE : 0 + R.gap E ≤ p := by omega
  have hD : p + R.gap D ≤ q := by omega
  have hB : q + R.gap B ≤ r := by omega
  have hA : r + R.gap A ≤ s := by omega
  have hDE := T.gap_obj_le hE hD
  have hBD := T.gap_obj_le hD hB
  have hAB := T.gap_obj_le hB hA
  have hs₀ : 0 < s := (((R.lt_of_gap_le hE).trans (R.lt_of_gap_le hD)).trans
    (R.lt_of_gap_le hB)).trans (R.lt_of_gap_le hA)
  refine R.map_injective hs₀ (T.lev_obj_le_sub hE (T.gap_obj_le hD hAB))
    (T.lev_obj_le_sub (T.gap_obj_le hDE hB) hA) ?_
  rw [← cancel_mono ((T.rightBracket hDE hB hA).hom ≫
    W.wl (R.obj r s A (R.lev_le_sub hA))
      (W.wl (R.obj q r B (R.lev_le_sub hB)) (T.iso hE hD).hom)),
    R.map_comp _ _ _ (T.lev_obj_le_sub hE (T.gap_obj_le hBD hA)),
    R.map_comp _ _ _ (T.lev_obj_le_sub (T.gap_obj_le hE hBD) hA),
    R.map_comp _ _ _ (T.lev_obj_le_sub hDE hAB)]
  simp only [Category.assoc]
  rw [T.iso_associator_assoc hDE hB hA]
  conv_lhs =>
    simp only [rightBracket, Iso.trans_hom, Product.wlIso_hom, Category.assoc]
  rw [T.iso_naturality_assoc _ _ (T.gap_obj_le hE hBD) hA (T.gap_obj_le hDE hB) hA, R.map_id,
    W.wr_id, Category.id_comp, ← W.wl_comp (R.obj r s A _) (T.iso hDE hB).hom, ← W.wl_comp]
  have h₁ : R.map 0 r (T.associator B D E).hom (T.lev_obj_le_sub hE (T.gap_obj_le hD hB))
      (T.lev_obj_le_sub hDE hB) ≫ (T.iso hDE hB).hom ≫
        W.wl (R.obj q r B (R.lev_le_sub hB)) (T.iso hE hD).hom = (T.leftBracket hE hD hB).hom := by
    rw [← T.iso_associator hE hD hB]
    simp only [rightBracket, Iso.trans_hom, Product.wlIso_hom]
  rw [h₁]
  conv_lhs =>
    simp only [leftBracket, Iso.trans_hom, Product.wrIso_hom, W.wl_comp, Category.assoc]
  have h₂ := T.iso_associator (A := A) hE hBD hA
  simp only [rightBracket, leftBracket, Iso.trans_hom, Product.wlIso_hom,
    Product.wrIso_hom] at h₂
  rw [reassoc_of% h₂, T.iso_naturality_assoc _ _ hE (T.gap_obj_le hD hAB) hE (T.gap_obj_le hBD hA),
    R.map_id, W.wl_id, Category.id_comp, ← W.assoc_nat₂_assoc, ← W.wr_comp_assoc,
    ← W.wr_comp_assoc]
  have h₃ := T.iso_associator (A := A) hD hB hA
  simp only [rightBracket, leftBracket, Iso.trans_hom, Product.wlIso_hom,
    Product.wrIso_hom] at h₃
  rw [Category.assoc, h₃]
  simp only [W.wr_comp, leftBracket, Iso.trans_hom, Product.wrIso_hom, Category.assoc]
  rw [← W.assoc_nat₃, ← W.exchange_assoc, W.assoc_pentagon]
  have h₄ := T.iso_associator (A := T.obj A B) hE hD hAB
  simp only [rightBracket, leftBracket, Iso.trans_hom, Product.wlIso_hom,
    Product.wrIso_hom] at h₄
  rw [reassoc_of% h₄, W.assoc_nat₁_assoc]

/-- The tensor structure of a closed realisation. -/
@[implicit_reducible]
def monoidalStruct : MonoidalCategoryStruct C where
  tensorObj := T.obj
  whiskerLeft A _ _ g := T.tensorHom (𝟙 A) g
  whiskerRight f B := T.tensorHom f (𝟙 B)
  tensorHom f g := T.tensorHom f g
  tensorUnit := R.one
  associator := T.associator
  leftUnitor := T.leftUnitor
  rightUnitor := T.rightUnitor

/-- **A closed realisation gives a monoidal category**: products are the objects whose lifts are
the products of the lifts, with the associator of the product, and the unit is the distinguished
object. -/
@[implicit_reducible]
def monoidalCategory : MonoidalCategory C :=
  letI := T.monoidalStruct
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => T.tensorHom_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (T.tensorHom_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun f g h => T.associator_naturality f g h)
    (leftUnitor_naturality := fun f => T.leftUnitor_naturality f)
    (rightUnitor_naturality := fun f => T.rightUnitor_naturality f)
    (pentagon := fun A B D E => T.pentagon A B D E)
    (triangle := fun A D => T.triangle A D)

end Realisation.Closure

end LanglandsSatake.Window
