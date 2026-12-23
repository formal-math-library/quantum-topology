import Canon.Lemmas.LanglandsSatake.Window.Moves

/-!
# The products of lifts are lifts

Suppose that for any two objects the product of their lifts at one small window is the lift of an
object. Moving this isomorphism through the windows gives, at every large window, an isomorphism
of the lift of that object with the product of the lifts, compatible with all the moves.

## Main definitions

* `LanglandsSatake.Window.Realisation.Closure`: the hypothesis.
* `LanglandsSatake.Window.Realisation.Closure.isoZero`, `.iso`: the isomorphisms at windows
  starting at `0` and at all windows.
-/

noncomputable section

universe v u v' u'

open CategoryTheory

namespace LanglandsSatake.Window

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)]

namespace Realisation

variable {W : Product S} {C : Type u'} [Category.{v'} C] (R : Realisation W C)

/-- The gap from which the products with an object are formed. -/
abbrev gap (A : C) : ℕ :=
  R.lev A + 2

/-- For any two objects an object whose lift at one window is the product of theirs. -/
structure Closure where
  /-- The object. -/
  obj : C → C → C
  lev_obj_le (A B : C) : R.lev (obj A B) ≤ R.lev A + R.lev B + 2
  /-- The isomorphism at the window. -/
  isoBase (A B : C) : R.obj 0 (R.lev A + R.lev B + 2) (obj A B) (lev_obj_le A B) ≅
    W.prod (R.obj (R.lev B + 1) (R.lev A + R.lev B + 2) A (by omega))
      (R.obj 0 (R.lev B + 1) B (by omega))

variable {R} (T : R.Closure) {A B : C} {a' a b b' c c' : ℕ}

namespace Closure

/-- The lift of the object and the product at a window starting at `0`. -/
def isoZero (hB : R.gap B ≤ b) (hA : b + R.gap A ≤ c) :
    R.obj 0 c (T.obj A B) (by have := T.lev_obj_le A B; dsimp [gap] at *; omega) ≅
      W.prod (R.obj b c A (by dsimp [gap] at *; omega)) (R.obj 0 b B (by dsimp [gap] at *; omega)) :=
  have hc₀ : R.lev A + R.lev B + 2 < c := by dsimp [gap] at *; omega
  (R.left (Nat.succ_pos _) hc₀ (T.obj A B) (T.lev_obj_le A B)).symm ≪≫
    W.wlIso _ (T.isoBase A B) ≪≫
    R.up A (by omega : R.lev B + 1 < R.lev A + R.lev B + 2) hc₀ (by omega) _ ≪≫
    (R.shift A B (Nat.succ_pos _) (by dsimp [gap] at *; omega : R.lev B + 1 < b)
      (by dsimp [gap] at *; omega : b < c) (by dsimp [gap] at *; omega) (by omega)).symm

@[reassoc]
theorem isoZero_shift (hB : R.gap B ≤ b) (hbb : b < b') (hA : b' + R.gap A ≤ c) :
    (T.isoZero (A := A) (Nat.le_trans hB hbb.le) hA).hom ≫
      (R.shift A B (by dsimp [gap] at *; omega : 0 < b) hbb (by dsimp [gap] at *; omega : b' < c)
        (by dsimp [gap] at *; omega) (by dsimp [gap] at *; omega)).hom =
      (T.isoZero hB (by omega)).hom := by
  simp only [isoZero, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  congr 3
  rw [Iso.inv_comp_eq, Iso.eq_comp_inv]
  exact R.shift_shift _ _ _ _ _ _

/-- The isomorphisms at windows starting at `0` commute with moving the top window. -/
@[reassoc]
theorem isoZero_up (hB : R.gap B ≤ b) (hA : b + R.gap A ≤ c) (hcc : c < c') :
    W.wl (R.unit c c') (T.isoZero hB hA).hom ≫
      (R.up A (by dsimp [gap] at *; omega : b < c) hcc (by dsimp [gap] at *; omega) _).hom =
      (R.left (by dsimp [gap] at *; omega : 0 < c) hcc (T.obj A B)
        (by have := T.lev_obj_le A B; dsimp [gap] at *; omega)).hom ≫
        (T.isoZero hB (by omega : b + R.gap A ≤ c')).hom := by
  have h₀ : R.lev A + R.lev B + 2 < c := by dsimp [gap] at *; omega
  have hb : R.lev B + 1 < b := by dsimp [gap] at *; omega
  have hc : b < c := by dsimp [gap] at *; omega
  have hA' : R.lev A ≤ c - b := by dsimp [gap] at *; omega
  rw [← cancel_mono (R.shift A B (Nat.succ_pos _) hb (hc.trans hcc) (by omega) (by omega)).hom]
  simp only [isoZero, Iso.trans_hom, Iso.symm_hom, Product.wlIso_hom, W.wl_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← R.shift_up (Nat.succ_pos _) hb hc hcc hA' (by omega), W.wl_inv_hom_assoc,
    R.up_up (by omega : R.lev B + 1 < R.lev A + R.lev B + 2) h₀ hcc (by omega)]
  rw [← cancel_epi (W.wl (R.unit c c')
    (R.left (Nat.succ_pos _) h₀ (T.obj A B) (T.lev_obj_le A B)).hom), W.wl_hom_inv_assoc,
    ← cancel_epi (W.assoc 0 (R.lev A + R.lev B + 2) c c' (R.unit c c')
      (R.unit (R.lev A + R.lev B + 2) c) (R.obj 0 (R.lev A + R.lev B + 2) (T.obj A B)
        (T.lev_obj_le A B))).hom,
    ← R.left_left_assoc, ← W.assoc_nat₃_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc, W.exchange_assoc]

/-- The lift of the object and the product at any window. -/
def iso (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c) :
    R.obj a c (T.obj A B) (by have := T.lev_obj_le A B; dsimp [gap] at *; omega) ≅
      W.prod (R.obj b c A (by dsimp [gap] at *; omega)) (R.obj a b B (by dsimp [gap] at *; omega)) :=
  if ha : a = 0 then by
    subst ha
    exact T.isoZero (by omega) hA
  else
    R.preimageIso (Nat.pos_of_ne_zero ha) (by dsimp [gap] at *; omega)
      (R.right (Nat.pos_of_ne_zero ha) (by dsimp [gap] at *; omega : a < c) (T.obj A B)
          (by have := T.lev_obj_le A B; dsimp [gap] at *; omega) ≪≫
        T.isoZero (Nat.le_trans (Nat.le_add_left _ a) hB) hA ≪≫
        (R.down B (Nat.pos_of_ne_zero ha) (by dsimp [gap] at *; omega : a < b)
          (by dsimp [gap] at *; omega) _).symm)

theorem iso_zero (hB : 0 + R.gap B ≤ b) (hA : b + R.gap A ≤ c) :
    T.iso (A := A) hB hA = T.isoZero (by omega) hA := by
  simp [iso]

/-- The defining equation at a window not starting at `0`. -/
@[reassoc]
theorem wr_iso_down (ha : 0 < a) (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c) :
    W.wr (T.iso hB hA).hom (R.unit 0 a) ≫
        (R.down B ha (by dsimp [gap] at *; omega : a < b) (by dsimp [gap] at *; omega) _).hom =
      (R.right ha (by dsimp [gap] at *; omega : a < c) (T.obj A B)
        (by have := T.lev_obj_le A B; dsimp [gap] at *; omega)).hom ≫
        (T.isoZero (Nat.le_trans (Nat.le_add_left _ a) hB) hA).hom := by
  simp [iso, ha.ne', preimageIso]

/-- The isomorphisms commute with moving the bottom window. -/
@[reassoc]
theorem iso_down (haa : a' < a) (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c) :
    W.wr (T.iso hB hA).hom (R.unit a' a) ≫
        (R.down B haa (by dsimp [gap] at *; omega : a < b) (by dsimp [gap] at *; omega) _).hom =
      (R.right haa (by dsimp [gap] at *; omega : a < c) (T.obj A B)
        (by have := T.lev_obj_le A B; dsimp [gap] at *; omega)).hom ≫
        (T.iso (Nat.le_trans (Nat.add_le_add_right haa.le _) hB) hA).hom := by
  rcases Nat.eq_zero_or_pos a' with rfl | ha'
  · rw [T.iso_zero]
    exact T.wr_iso_down haa hB hA
  · have hac : a < c := by dsimp [gap] at *; omega
    have hab : a < b := by dsimp [gap] at *; omega
    have hB' : R.lev B ≤ b - a := by dsimp [gap] at *; omega
    have hb : a' < b := haa.trans hab
    refine R.hom_ext ha' (haa.trans hac) ?_
    rw [← cancel_mono (R.down B ha' hb (by omega) _).hom]
    have hr := congrArg (W.wl (R.obj b c A (by dsimp [gap] at *; omega)))
      (R.right_right ha' haa hab B hB')
    simp only [W.wl_comp] at hr
    simp only [down, Iso.trans_hom, Product.wlIso_hom, W.wr_comp, Category.assoc]
    rw [W.assoc_nat₂_assoc, hr, W.assoc_pentagon_assoc, ← W.assoc_nat₃_assoc,
      W.assoc_nat₁_assoc]
    have h₁ := T.wr_iso_down ha' (Nat.le_trans (Nat.add_le_add_right haa.le _) hB) hA
    simp only [down, Iso.trans_hom, Product.wlIso_hom] at h₁
    rw [h₁, R.right_right_assoc]
    have h₂ := T.wr_iso_down (Nat.lt_trans ha' haa) hB hA
    simp only [down, Iso.trans_hom, Product.wlIso_hom] at h₂
    rw [← W.exchange_assoc, h₂]

/-- The isomorphisms commute with moving the top window. -/
@[reassoc]
theorem iso_up (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c) (hcc : c < c') :
    W.wl (R.unit c c') (T.iso hB hA).hom ≫
      (R.up A (by dsimp [gap] at *; omega : b < c) hcc (by dsimp [gap] at *; omega) _).hom =
      (R.left (by dsimp [gap] at *; omega : a < c) hcc (T.obj A B)
        (by have := T.lev_obj_le A B; dsimp [gap] at *; omega)).hom ≫
        (T.iso hB (by omega : b + R.gap A ≤ c')).hom := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [T.iso_zero, T.iso_zero]
    exact T.isoZero_up _ hA hcc
  · have hab : a < b := by dsimp [gap] at *; omega
    have hbc : b < c := by dsimp [gap] at *; omega
    refine R.hom_ext ha (hab.trans (hbc.trans hcc)) ?_
    rw [← cancel_mono (R.down B ha hab (by dsimp [gap] at *; omega) _).hom]
    simp only [W.wr_comp, Category.assoc]
    rw [T.wr_iso_down ha, R.left_right_assoc, ← T.isoZero_up _ hA hcc, ← W.wl_comp_assoc,
      ← T.wr_iso_down ha hB hA, W.wl_comp_assoc, ← W.assoc_nat₂_assoc]
    congr 1
    simp only [up, down, Iso.trans_hom, Iso.symm_hom, Product.wlIso_hom, Product.wrIso_hom,
      W.wr_comp, W.wl_comp, Category.assoc]
    rw [← cancel_epi (W.wr (W.assoc a b c c' (R.unit c c') _ (R.obj a b B _)).hom (R.unit 0 a))]
    rw [← W.wr_comp_assoc, Iso.hom_inv_id, W.wr_id, Category.id_comp, W.assoc_pentagon_assoc,
      W.assoc_nat₁_assoc, ← W.exchange, ← W.assoc_nat₃_assoc, Iso.hom_inv_id_assoc]

/-- The isomorphisms commute with moving the middle window. -/
@[reassoc]
theorem iso_shift (hB : a + R.gap B ≤ b) (hbb : b < b') (hA : b' + R.gap A ≤ c) :
    (T.iso (A := A) (Nat.le_trans hB hbb.le) hA).hom ≫
      (R.shift A B (by dsimp [gap] at *; omega : a < b) hbb
        (by dsimp [gap] at *; omega : b' < c) (by dsimp [gap] at *; omega)
        (by dsimp [gap] at *; omega)).hom =
      (T.iso hB (by omega)).hom := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [T.iso_zero, T.iso_zero]
    exact T.isoZero_shift _ hbb hA
  · have hab : a < b := by dsimp [gap] at *; omega
    have hbc : b' < c := by dsimp [gap] at *; omega
    have hA' : R.lev A ≤ c - b' := by dsimp [gap] at *; omega
    have hB' : R.lev B ≤ b - a := by dsimp [gap] at *; omega
    refine R.hom_ext ha (hab.trans (hbb.trans hbc)) ?_
    rw [← cancel_mono (R.down B ha hab (by dsimp [gap] at *; omega) _).hom]
    simp only [W.wr_comp, Category.assoc]
    rw [T.wr_iso_down ha, ← T.isoZero_shift (Nat.le_trans (Nat.le_add_left _ a) hB) hbb hA,
      ← T.wr_iso_down_assoc ha (Nat.le_trans hB hbb.le) hA]
    congr 1
    have hl := congrArg (W.wl (R.obj b' c A (by dsimp [gap] at *; omega)))
      (R.left_right ha hab hbb B (by dsimp [gap] at *; omega))
    simp only [W.wl_comp] at hl
    simp only [down, shift, Iso.trans_hom, Iso.symm_hom, Product.wlIso_hom, Product.wrIso_hom,
      W.wr_comp, Category.assoc]
    rw [← cancel_epi (W.wr (W.wl (R.obj b' c A hA')
        (R.left hab hbb B hB').hom) (R.unit 0 a)),
      ← W.wr_comp_assoc, W.wl_hom_inv, W.wr_id, Category.id_comp, W.assoc_nat₂_assoc,
      reassoc_of% hl, W.wl_hom_inv_assoc,
      ← cancel_epi (W.wr (W.assoc a b b' c (R.obj b' c A _) (R.unit b b') (R.obj a b B _)).hom
        (R.unit 0 a)), ← W.wr_comp_assoc, Iso.hom_inv_id, W.wr_id, Category.id_comp,
      W.assoc_nat₁_assoc, ← W.exchange, W.assoc_pentagon_assoc, ← W.assoc_nat₃_assoc,
      Iso.hom_inv_id_assoc]

end Closure

end Realisation

end LanglandsSatake.Window
