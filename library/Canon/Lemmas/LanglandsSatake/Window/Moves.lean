import Canon.Lemmas.LanglandsSatake.Window.Transition

/-!
# Moving a product between windows

The product `L b c A ⊗ L a b B` of two lifts moves to a larger top window by the left transition
of the first factor and to a smaller middle window by the transitions of both factors. The moves
compose, commute and are natural.

## Main definitions

* `LanglandsSatake.Window.Realisation.up`, `LanglandsSatake.Window.Realisation.shift`,
  `LanglandsSatake.Window.Realisation.down`: the moves of the top, middle and bottom windows.
-/

noncomputable section

universe v u v' u'

open CategoryTheory

namespace LanglandsSatake.Window

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)]

namespace Realisation

variable {W : Product S} {C : Type u'} [Category.{v'} C] (R : Realisation W C) {a' a b b' b'' c c' c'' : ℕ}
  (A B : C)

/-- Moving the top window of a product. -/
def up (hbc : b < c) (hcc : c < c') (hA : R.lev A ≤ c - b) (Y : S a b) :
    W.prod (R.unit c c') (W.prod (R.obj b c A hA) Y) ≅
      W.prod (R.obj b c' A (Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_of_lt hcc) b))) Y :=
  (W.assoc a b c c' _ _ _).symm ≪≫ W.wrIso (R.left hbc hcc A hA) Y

/-- Moving the middle window of a product down. -/
def shift (hab : a < b) (hbb : b < b') (hbc : b' < c) (hA : R.lev A ≤ c - b')
    (hB : R.lev B ≤ b - a) :
    W.prod (R.obj b' c A hA)
        (R.obj a b' B (Nat.le_trans hB (Nat.sub_le_sub_right (Nat.le_of_lt hbb) a))) ≅
      W.prod (R.obj b c A (Nat.le_trans hA (Nat.sub_le_sub_left (Nat.le_of_lt hbb) c)))
        (R.obj a b B hB) :=
  W.wlIso _ (R.left hab hbb B hB).symm ≪≫ (W.assoc a b b' c _ _ _).symm ≪≫
    W.wrIso (R.right hbb hbc A hA) _

/-- Moving the bottom window of a product down. -/
def down (haa : a' < a) (hab : a < b) (hB : R.lev B ≤ b - a) (X : S b c) :
    W.prod (W.prod X (R.obj a b B hB)) (R.unit a' a) ≅
      W.prod X (R.obj a' b B (Nat.le_trans hB (Nat.sub_le_sub_left (Nat.le_of_lt haa) b))) :=
  W.assoc a' a b c _ _ _ ≪≫ W.wlIso X (R.right haa hab B hB)

variable {A B}

@[reassoc]
theorem up_naturality (hbc : b < c) (hcc : c < c') {A' : C} (f : A ⟶ A') (hA : R.lev A ≤ c - b)
    (hA' : R.lev A' ≤ c - b) {Y Y' : S a b} (g : Y ⟶ Y') :
    W.wl (R.unit c c') (W.wr (R.map b c f hA hA') Y ≫ W.wl _ g) ≫ (R.up A' hbc hcc hA' Y').hom =
      (R.up A hbc hcc hA Y).hom ≫
        W.wr (R.map b c' f (Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_of_lt hcc) b))
          (Nat.le_trans hA' (Nat.sub_le_sub_right (Nat.le_of_lt hcc) b))) Y ≫ W.wl _ g := by
  rw [← cancel_epi (W.assoc a b c c' (R.unit c c') (R.obj b c A hA) Y).hom]
  simp only [up, Iso.trans_hom, Iso.symm_hom, Product.wrIso_hom, W.wl_comp, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← W.assoc_nat₂_assoc, ← W.assoc_nat₃_assoc, Iso.hom_inv_id_assoc, W.exchange,
    ← Category.assoc, ← W.wr_comp, R.left_naturality, W.wr_comp, Category.assoc]

@[reassoc]
theorem shift_naturality (hab : a < b) (hbb : b < b') (hbc : b' < c) {A' B' : C} (f : A ⟶ A')
    (g : B ⟶ B') (hA : R.lev A ≤ c - b') (hA' : R.lev A' ≤ c - b') (hB : R.lev B ≤ b - a)
    (hB' : R.lev B' ≤ b - a) :
    (W.wr (R.map b' c f hA hA') _ ≫ W.wl _ (R.map a b' g
        (Nat.le_trans hB (Nat.sub_le_sub_right (Nat.le_of_lt hbb) a))
        (Nat.le_trans hB' (Nat.sub_le_sub_right (Nat.le_of_lt hbb) a)))) ≫
        (R.shift A' B' hab hbb hbc hA' hB').hom =
      (R.shift A B hab hbb hbc hA hB).hom ≫
        W.wr (R.map b c f (Nat.le_trans hA (Nat.sub_le_sub_left (Nat.le_of_lt hbb) c))
          (Nat.le_trans hA' (Nat.sub_le_sub_left (Nat.le_of_lt hbb) c))) _ ≫
          W.wl _ (R.map a b g hB hB') := by
  simp only [shift, Iso.trans_hom, Iso.symm_hom, Product.wlIso_hom, Product.wrIso_hom,
    Category.assoc]
  rw [← cancel_epi (W.wl (R.obj b' c A hA) (R.left hab hbb B hB).hom),
    ← cancel_epi (W.assoc a b b' c (R.obj b' c A hA) (R.unit b b') (R.obj a b B hB)).hom]
  have h₁ := congrArg (W.wl (R.obj b' c A' hA')) (R.left_naturality hab hbb g hB hB')
  simp only [W.wl_comp] at h₁
  rw [W.exchange_assoc, ← reassoc_of% h₁, W.wl_hom_inv_assoc, W.wl_hom_inv_assoc,
    Iso.hom_inv_id_assoc, ← W.assoc_nat₁_assoc, ← W.assoc_nat₃_assoc,
    Iso.hom_inv_id_assoc, W.exchange, ← W.wr_comp_assoc, ← W.wr_comp_assoc,
    R.right_naturality]

@[reassoc]
theorem down_naturality (haa : a' < a) (hab : a < b) {B' : C} {X X' : S b c} (f : X ⟶ X')
    (g : B ⟶ B') (hB : R.lev B ≤ b - a) (hB' : R.lev B' ≤ b - a) :
    W.wr (W.wr f _ ≫ W.wl X' (R.map a b g hB hB')) (R.unit a' a) ≫
        (R.down B' haa hab hB' X').hom =
      (R.down B haa hab hB X).hom ≫ W.wr f _ ≫
        W.wl X' (R.map a' b g (Nat.le_trans hB (Nat.sub_le_sub_left (Nat.le_of_lt haa) b))
          (Nat.le_trans hB' (Nat.sub_le_sub_left (Nat.le_of_lt haa) b))) := by
  simp only [down, Iso.trans_hom, Product.wlIso_hom, W.wr_comp, Category.assoc]
  rw [W.assoc_nat₂_assoc, W.assoc_nat₁_assoc, ← W.wl_comp, R.right_naturality, W.wl_comp,
    W.exchange_assoc]

/-- The moves of the top window compose. -/
@[reassoc]
theorem up_up (hbc : b < c) (hcc : c < c') (hcc' : c' < c'') (hA : R.lev A ≤ c - b) (Y : S a b) :
    W.wl (R.unit c' c'') (R.up A hbc hcc hA Y).hom ≫
        (R.up A (hbc.trans hcc) hcc'
          (Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_of_lt hcc) b)) Y).hom =
      (W.assoc a c c' c'' _ _ _).inv ≫
        W.wr (R.right hcc hcc' R.one (R.lev_one_le _)).hom _ ≫
          (R.up A hbc (hcc.trans hcc') hA Y).hom := by
  rw [← cancel_epi (W.assoc a c c' c'' (R.unit c' c'') (R.unit c c')
      (W.prod (R.obj b c A hA) Y)).hom,
    ← cancel_epi (W.assoc a b c c'' (W.prod (R.unit c' c'') (R.unit c c')) (R.obj b c A hA) Y).hom]
  simp only [up, Iso.trans_hom, Iso.symm_hom, Product.wrIso_hom, W.wl_comp, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← W.assoc_nat₁_assoc, Iso.hom_inv_id_assoc, ← W.wr_comp, R.left_left, W.wr_comp, W.wr_comp,
    ← W.assoc_pentagon_assoc, W.wl_hom_inv_assoc,
    ← W.assoc_nat₂_assoc, Iso.hom_inv_id_assoc]

/-- The moves of the middle window compose. -/
@[reassoc]
theorem shift_shift (hab : a < b) (hbb : b < b') (hbb' : b' < b'') (hbc : b'' < c)
    (hA : R.lev A ≤ c - b'') (hB : R.lev B ≤ b - a) :
    (R.shift A B (hab.trans hbb) hbb' hbc hA
        (Nat.le_trans hB (Nat.sub_le_sub_right (Nat.le_of_lt hbb) a))).hom ≫
      (R.shift A B hab hbb (hbb'.trans hbc)
        (Nat.le_trans hA (Nat.sub_le_sub_left (Nat.le_of_lt hbb') c)) hB).hom =
    (R.shift A B hab (hbb.trans hbb') hbc hA hB).hom := by
  simp only [shift, Iso.trans_hom, Iso.symm_hom, Product.wlIso_hom, Product.wrIso_hom,
    Category.assoc]
  have hl := congrArg (W.wl (R.obj b'' c A hA)) (R.left_left hab hbb hbb' B hB)
  simp only [W.wl_comp] at hl
  rw [← cancel_epi (W.wl (R.obj b'' c A hA) (R.left hab (hbb.trans hbb') B hB).hom),
    W.wl_hom_inv_assoc]
  rw [← cancel_epi (W.wl (R.obj b'' c A hA) (W.wr (R.right hbb hbb' R.one (R.lev_one_le _)).hom
    (R.obj a b B hB))), reassoc_of% hl, W.wl_hom_inv_assoc,
    ← cancel_epi (W.assoc a b b'' c (R.obj b'' c A hA) (W.prod (R.unit b' b'') (R.unit b b'))
      (R.obj a b B hB)).hom,
    ← cancel_epi (W.wr (W.assoc b b' b'' c (R.obj b'' c A hA) (R.unit b' b'') (R.unit b b')).hom
      (R.obj a b B hB)), W.assoc_pentagon_assoc, ← W.assoc_nat₃_assoc, Iso.hom_inv_id_assoc,
    W.exchange_assoc, W.wl_hom_inv_assoc,
    ← W.assoc_nat₁_assoc, Iso.hom_inv_id_assoc, ← W.assoc_nat₂_assoc, Iso.hom_inv_id_assoc,
    ← W.wr_comp, R.right_right, W.wr_comp, W.wr_comp]

/-- The moves of the top and of the middle window commute. -/
@[reassoc]
theorem shift_up (hab : a < b) (hbb : b < b') (hbc : b' < c) (hcc : c < c')
    (hA : R.lev A ≤ c - b') (hB : R.lev B ≤ b - a) :
    W.wl (R.unit c c') (R.shift A B hab hbb hbc hA hB).hom ≫
        (R.up A (hbb.trans hbc) hcc
          (Nat.le_trans hA (Nat.sub_le_sub_left (Nat.le_of_lt hbb) c)) _).hom =
      (R.up A hbc hcc hA _).hom ≫ (R.shift A B hab hbb (hbc.trans hcc)
        (Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_of_lt hcc) b')) hB).hom := by
  rw [← cancel_epi (W.wl (R.unit c c') (W.wl (R.obj b' c A hA) (R.left hab hbb B hB).hom)),
    ← cancel_epi (W.wl (R.unit c c') (W.assoc a b b' c (R.obj b' c A hA) (R.unit b b')
      (R.obj a b B hB)).hom),
    ← cancel_epi (W.assoc a b c c' (R.unit c c') (W.prod (R.obj b' c A hA) (R.unit b b'))
      (R.obj a b B hB)).hom,
    ← cancel_epi (W.wr (W.assoc b b' c c' (R.unit c c') (R.obj b' c A hA) (R.unit b b')).hom
      (R.obj a b B hB))]
  simp only [up, shift, Iso.trans_hom, Iso.symm_hom, Product.wlIso_hom, Product.wrIso_hom,
    W.wl_comp, Category.assoc]
  rw [W.wl_wl_hom_inv_assoc, W.wl_hom_inv_assoc, ← W.assoc_nat₂_assoc, Iso.hom_inv_id_assoc,
    W.assoc_pentagon_assoc, ← W.assoc_nat₃_assoc, Iso.hom_inv_id_assoc, ← W.exchange_assoc,
    W.wl_hom_inv_assoc,
    ← W.assoc_nat₁_assoc, Iso.hom_inv_id_assoc, ← W.wr_comp, ← W.wr_comp, ← W.wr_comp,
    R.left_right]

end Realisation

end LanglandsSatake.Window
