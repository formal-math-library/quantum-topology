import Canon.Lemmas.LanglandsSatake.Window.Product
import Mathlib.Algebra.Order.Group.Nat

/-!
# Realisations of a category along windows

A category `C` filtered by levels is realised along windows when each object of level at most
`b - a` has a lift in `S a b`, the product with the lift of the distinguished object gives back
the lift at windows starting at `0`, and one step of the transition is given there. From these
data alone one gets transition isomorphisms on both sides between all the lifts, with every
coherence between them.
-/

noncomputable section

universe v u v' u'

open CategoryTheory

namespace LanglandsSatake.Window

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)]

/-- The objects of level at most `n`. -/
abbrev Below {C : Type u'} [Category.{v'} C] (lev : C → ℕ) (n : ℕ) : Type u' :=
  ObjectProperty.FullSubcategory (fun A => lev A ≤ n : ObjectProperty C)

/-- Lifts of the objects of a filtered category to the windows, faithful after multiplying by
the distinguished object, with one step of the transition at the windows starting at `0`. -/
structure Realisation (W : Product S) (C : Type u') [Category.{v'} C] where
  /-- The level of an object. -/
  lev : C → ℕ
  /-- The distinguished object. -/
  one : C
  lev_one : lev one = 0
  /-- The lifts. -/
  L (a b : ℕ) : Below lev (b - a) ⥤ S a b
  L_bijective (c : ℕ) (hc : 0 < c) (A B : Below lev (c - 0)) :
    Function.Bijective fun f : A ⟶ B => (L 0 c).map f
  wr_bijective (a b : ℕ) (ha : 0 < a) (hab : a < b) (X Y : S a b) :
    Function.Bijective fun f : X ⟶ Y =>
      W.wr f ((L 0 a).obj ⟨one, lev_one.symm ▸ Nat.zero_le _⟩)
  /-- The lift at `(a, b)` times the distinguished object is the lift at `(0, b)`. -/
  base (a b : ℕ) (ha : 0 < a) (hab : a < b) (A : C) (hA : lev A ≤ b - a) :
    W.prod ((L a b).obj ⟨A, hA⟩) ((L 0 a).obj ⟨one, lev_one.symm ▸ Nat.zero_le _⟩) ≅
      (L 0 b).obj ⟨A, Nat.le_trans hA (Nat.sub_le_sub_left (Nat.zero_le a) b)⟩
  base_naturality (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (A B : Below lev (b - a)) (f : A ⟶ B) :
    W.wr ((L a b).map f) _ ≫ (base a b ha hab B.1 B.2).hom = (base a b ha hab A.1 A.2).hom ≫
      (L 0 b).map (ObjectProperty.homMk f.hom)
  /-- One step of the transition. -/
  step (b : ℕ) (hb : 0 < b) (A : C) (hA : lev A ≤ b - 0) :
    W.prod ((L b (b + 1)).obj ⟨one, lev_one.symm ▸ Nat.zero_le _⟩) ((L 0 b).obj ⟨A, hA⟩) ≅
      (L 0 (b + 1)).obj ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩
  step_naturality (b : ℕ) (hb : 0 < b)
    (A B : Below lev (b - 0)) (f : A ⟶ B) :
    W.wl _ ((L 0 b).map f) ≫ (step b hb B.1 B.2).hom = (step b hb A.1 A.2).hom ≫
      (L 0 (b + 1)).map (ObjectProperty.homMk f.hom)

namespace Realisation

variable {W : Product S} {C : Type u'} [Category.{v'} C] (R : Realisation W C) {a b c d : ℕ}

/-- The lift of an object. -/
abbrev obj (a b : ℕ) (A : C) (hA : R.lev A ≤ b - a) : S a b :=
  (R.L a b).obj ⟨A, hA⟩

theorem lev_one_le (n : ℕ) : R.lev R.one ≤ n :=
  by rw [R.lev_one]; exact Nat.zero_le _

/-- The lift of the distinguished object. -/
abbrev unit (a b : ℕ) : S a b :=
  R.obj a b R.one (R.lev_one_le _)

/-- The lift of a map. -/
abbrev map (a b : ℕ) {A B : C} (f : A ⟶ B) (hA : R.lev A ≤ b - a) (hB : R.lev B ≤ b - a) :
    R.obj a b A hA ⟶ R.obj a b B hB :=
  (R.L a b).map (ObjectProperty.homMk f)

/-- Two maps out of a window that agree after multiplying by the distinguished object agree. -/
theorem hom_ext (ha : 0 < a) (hab : a < b) {X Y : S a b} {f g : X ⟶ Y}
    (h : W.wr f (R.unit 0 a) = W.wr g (R.unit 0 a)) : f = g :=
  (R.wr_bijective a b ha hab X Y).1 h

/-- The preimage of a map under multiplication by the distinguished object. -/
def preimage (ha : 0 < a) (hab : a < b) {X Y : S a b}
    (f : W.prod X (R.unit 0 a) ⟶ W.prod Y (R.unit 0 a)) : X ⟶ Y :=
  ((R.wr_bijective a b ha hab X Y).2 f).choose

@[simp]
theorem wr_preimage (ha : 0 < a) (hab : a < b) {X Y : S a b}
    (f : W.prod X (R.unit 0 a) ⟶ W.prod Y (R.unit 0 a)) :
    W.wr (R.preimage ha hab f) (R.unit 0 a) = f :=
  ((R.wr_bijective a b ha hab X Y).2 f).choose_spec

/-- The preimage of an isomorphism. -/
def preimageIso (ha : 0 < a) (hab : a < b) {X Y : S a b}
    (f : W.prod X (R.unit 0 a) ≅ W.prod Y (R.unit 0 a)) : X ≅ Y where
  hom := R.preimage ha hab f.hom
  inv := R.preimage ha hab f.inv
  hom_inv_id := R.hom_ext ha hab (by simp [Product.wr])
  inv_hom_id := R.hom_ext ha hab (by simp [Product.wr])

/-- Change of the right window: `L b c A ⊗ 1 ≅ L a c A`. -/
def right (hab : a < b) (hbc : b < c) (A : C) (hA : R.lev A ≤ c - b) :
    W.prod (R.obj b c A hA) (R.unit a b) ≅
      R.obj a c A (Nat.le_trans hA (Nat.sub_le_sub_left (Nat.le_of_lt hab) c)) :=
  if ha : a = 0 then by
    subst ha
    exact R.base b c hab hbc A hA
  else
    R.preimageIso (Nat.pos_of_ne_zero ha) (hab.trans hbc)
      (W.assoc 0 a b c _ _ _ ≪≫
        W.wlIso _ (R.base a b (Nat.pos_of_ne_zero ha) hab R.one (R.lev_one_le _)) ≪≫
        R.base b c (Nat.zero_lt_of_lt hab) hbc A hA ≪≫
        (R.base a c (Nat.pos_of_ne_zero ha) (hab.trans hbc) A _).symm)

theorem right_zero (hb : 0 < b) (hbc : b < c) (A : C) (hA : R.lev A ≤ c - b) :
    R.right hb hbc A hA = R.base b c hb hbc A hA := by
  simp [right]

/-- The defining equation of the change of the right window. -/
@[reassoc]
theorem wr_right_base (ha : 0 < a) (hab : a < b) (hbc : b < c) (A : C) (hA : R.lev A ≤ c - b) :
    W.wr (R.right hab hbc A hA).hom (R.unit 0 a) ≫
        (R.base a c ha (hab.trans hbc) A (Nat.le_trans hA (Nat.sub_le_sub_left (Nat.le_of_lt hab) c))).hom =
      (W.assoc 0 a b c _ _ _).hom ≫ W.wl _ (R.base a b ha hab R.one (R.lev_one_le _)).hom ≫
        (R.base b c (Nat.zero_lt_of_lt hab) hbc A hA).hom := by
  simp [right, ha.ne', preimageIso]

/-- The changes of the right window compose. -/
@[reassoc]
theorem right_right (hab : a < b) (hbc : b < c) (hcd : c < d) (A : C) (hA : R.lev A ≤ d - c) :
    W.wr (R.right hbc hcd A hA).hom (R.unit a b) ≫
        (R.right hab (hbc.trans hcd) A (Nat.le_trans hA (Nat.sub_le_sub_left (Nat.le_of_lt hbc) d))).hom =
      (W.assoc a b c d _ _ _).hom ≫ W.wl _ (R.right hab hbc R.one (R.lev_one_le _)).hom ≫
        (R.right (hab.trans hbc) hcd A hA).hom := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [R.right_zero, R.right_zero, R.right_zero]
    exact R.wr_right_base hab hbc hcd A hA
  · have hlev := Nat.le_trans hA (Nat.sub_le_sub_left (Nat.le_of_lt (hab.trans hbc)) d)
    refine R.hom_ext ha (hab.trans (hbc.trans hcd)) ?_
    rw [← cancel_mono (R.base a d ha (hab.trans (hbc.trans hcd)) A hlev).hom]
    simp only [W.wr_comp, Category.assoc]
    rw [R.wr_right_base ha, R.wr_right_base ha, W.assoc_nat₁_assoc, ← W.exchange_assoc,
      ← R.right_zero (Nat.zero_lt_of_lt hab) (hbc.trans hcd)]
    have h := congrArg (W.wl (R.obj c d A hA)) (R.wr_right_base ha hab hbc R.one (R.lev_one_le _))
    simp only [W.wl_comp] at h
    rw [R.right_zero, R.wr_right_base (Nat.zero_lt_of_lt hab), W.assoc_nat₂_assoc,
      W.assoc_nat₃_assoc, reassoc_of% h, W.assoc_pentagon_assoc]

/-- One step of the transition, corrected so that at the distinguished object it is the base
isomorphism. -/
def stepOne (hb : 0 < b) (A : C) (hA : R.lev A ≤ b - 0) :
    W.prod (R.unit b (b + 1)) (R.obj 0 b A hA) ≅
      R.obj 0 (b + 1) A (Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)) :=
  W.wrIso (R.preimageIso hb (Nat.lt_succ_self b)
    (R.base b (b + 1) hb (Nat.lt_succ_self b) R.one (R.lev_one_le _) ≪≫
      (R.step b hb R.one (R.lev_one_le _)).symm)) _ ≪≫ R.step b hb A hA

theorem stepOne_one (hb : 0 < b) :
    R.stepOne hb R.one (R.lev_one_le _) =
      R.base b (b + 1) hb (Nat.lt_succ_self b) R.one (R.lev_one_le _) := by
  ext
  simp [stepOne, preimageIso]

@[reassoc]
theorem stepOne_naturality (hb : 0 < b) {A B : C} (f : A ⟶ B) (hA : R.lev A ≤ b - 0)
    (hB : R.lev B ≤ b - 0) :
    W.wl _ (R.map 0 b f hA hB) ≫ (R.stepOne hb B hB).hom =
      (R.stepOne hb A hA).hom ≫ R.map 0 (b + 1) f (by omega) (by omega) := by
  dsimp [stepOne]
  rw [W.exchange_assoc]
  exact congrArg (_ ≫ ·) (R.step_naturality b hb ⟨A, hA⟩ ⟨B, hB⟩ (ObjectProperty.homMk f)) |>.trans
    (Category.assoc _ _ _).symm

/-- The transitions at the windows starting at `0`. -/
def leftZero : ∀ {c : ℕ} (_hbc : b < c) (_hb : 0 < b) (A : C) (hA : R.lev A ≤ b - 0),
    (W.prod (R.unit b c) (R.obj 0 b A hA) ≅ R.obj 0 c A (by omega))
  | 0, hbc, _, _, _ => absurd hbc (Nat.not_lt_zero b)
  | c + 1, hbc, hb, A, hA =>
    if h : b < c then
      W.wrIso (R.right h (Nat.lt_succ_self c) R.one (R.lev_one_le _)).symm _ ≪≫
        W.assoc 0 b c (c + 1) _ _ _ ≪≫ W.wlIso _ (leftZero h hb A hA) ≪≫
          R.stepOne (by omega) A (by omega)
    else by
      obtain rfl : b = c := by omega
      exact R.stepOne hb A hA

theorem leftZero_succ (hb : 0 < b) (h : b < c) (A : C) (hA : R.lev A ≤ b - 0) :
    R.leftZero (Nat.lt_succ_of_lt h) hb A hA =
      W.wrIso (R.right h (Nat.lt_succ_self c) R.one (R.lev_one_le _)).symm _ ≪≫
        W.assoc 0 b c (c + 1) _ _ _ ≪≫ W.wlIso _ (R.leftZero h hb A hA) ≪≫
          R.stepOne (Nat.lt_trans hb h) A (by omega) := by
  rw [leftZero, dif_pos h]

theorem leftZero_self (hb : 0 < b) (A : C) (hA : R.lev A ≤ b - 0) :
    R.leftZero (Nat.lt_succ_self b) hb A hA = R.stepOne hb A hA := by
  rw [leftZero, dif_neg (Nat.lt_irrefl b)]

@[reassoc]
theorem leftZero_naturality (hb : 0 < b) (hbc : b < c) {A B : C} (f : A ⟶ B)
    (hA : R.lev A ≤ b - 0) (hB : R.lev B ≤ b - 0) :
    W.wl _ (R.map 0 b f hA hB) ≫ (R.leftZero hbc hb B hB).hom =
      (R.leftZero hbc hb A hA).hom ≫ R.map 0 c f (by omega) (by omega) := by
  induction c, hbc using Nat.le_induction with
  | base =>
    rw [R.leftZero_self, R.leftZero_self]
    exact R.stepOne_naturality hb f hA hB
  | succ c h ih =>
    rw [R.leftZero_succ hb h, R.leftZero_succ hb h]
    simp only [Iso.trans_hom, Product.wrIso_hom, Iso.symm_hom, Product.wlIso_hom]
    simp only [Category.assoc]
    rw [W.exchange_assoc, W.assoc_nat₃_assoc, ← Category.assoc (W.wl _ _) (W.wl _ _), ← W.wl_comp,
      ih, W.wl_comp, Category.assoc, R.stepOne_naturality]

theorem leftZero_one (hb : 0 < b) (hbc : b < c) :
    (R.leftZero hbc hb R.one (R.lev_one_le _)).hom =
      (R.base b c hb hbc R.one (R.lev_one_le _)).hom := by
  induction c, hbc using Nat.le_induction with
  | base => rw [R.leftZero_self, R.stepOne_one]
  | succ c h ih =>
    rw [R.leftZero_succ hb h]
    dsimp
    rw [R.stepOne_one, ih, ← R.wr_right_base hb h (Nat.lt_succ_self c) R.one (R.lev_one_le _),
      ← Category.assoc, ← W.wr_comp, Iso.inv_hom_id]
    simp [Product.wr]

/-- The transitions at the windows starting at `0` compose. -/
@[reassoc]
theorem leftZero_leftZero (hb : 0 < b) (hbc : b < c) (hcd : c < d) (A : C)
    (hA : R.lev A ≤ b - 0) :
    W.wr (R.right hbc hcd R.one (R.lev_one_le _)).hom (R.obj 0 b A hA) ≫
        (R.leftZero (hbc.trans hcd) hb A hA).hom =
      (W.assoc 0 b c d _ _ _).hom ≫ W.wl _ (R.leftZero hbc hb A hA).hom ≫
        (R.leftZero hcd (hb.trans hbc) A (by omega)).hom := by
  induction d, hcd using Nat.le_induction with
  | base =>
    rw [R.leftZero_succ hb hbc, R.leftZero_self]
    simp only [Iso.trans_hom, Product.wrIso_hom, Iso.symm_hom, Product.wlIso_hom]
    rw [← Category.assoc, ← W.wr_comp, Iso.hom_inv_id]
    simp [Product.wr]
  | succ d h ih =>
    rw [R.leftZero_succ hb (hbc.trans h), R.leftZero_succ (hb.trans hbc) h]
    rw [← cancel_epi (W.wr (W.wr (R.right h (Nat.lt_succ_self d) R.one (R.lev_one_le _)).hom
      (R.unit b c)) (R.obj 0 b A hA))]
    simp only [Iso.trans_hom, Product.wrIso_hom, Iso.symm_hom, Product.wlIso_hom]
    rw [← reassoc_of% (W.wr_comp (a := 0)), R.right_right hbc h (Nat.lt_succ_self d)]
    simp only [W.wr_comp, Category.assoc, W.wr_hom_inv_assoc]
    rw [W.assoc_nat₁_assoc, ← W.exchange_assoc, W.wr_hom_inv_assoc, W.assoc_nat₂_assoc]
    have h' := congrArg (W.wl (R.unit d (d + 1))) ih
    simp only [W.wl_comp] at h'
    rw [reassoc_of% h', W.assoc_pentagon_assoc, ← W.assoc_nat₃_assoc]

/-- Change of the left window: `1 ⊗ L a b A ≅ L a c A`. -/
def left (hab : a < b) (hbc : b < c) (A : C) (hA : R.lev A ≤ b - a) :
    W.prod (R.unit b c) (R.obj a b A hA) ≅
      R.obj a c A (Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_of_lt hbc) a)) :=
  if ha : a = 0 then by
    subst ha
    exact R.leftZero hbc hab A hA
  else
    R.preimageIso (Nat.pos_of_ne_zero ha) (hab.trans hbc)
      (W.assoc 0 a b c _ _ _ ≪≫ W.wlIso _ (R.base a b (Nat.pos_of_ne_zero ha) hab A hA) ≪≫
        R.leftZero hbc (Nat.zero_lt_of_lt hab) A (by omega) ≪≫
        (R.base a c (Nat.pos_of_ne_zero ha) (hab.trans hbc) A _).symm)

theorem left_zero (hb : 0 < b) (hbc : b < c) (A : C) (hA : R.lev A ≤ b - 0) :
    R.left hb hbc A hA = R.leftZero hbc hb A hA := by
  simp [left]

/-- The defining equation of the change of the left window. -/
@[reassoc]
theorem wr_left_base (ha : 0 < a) (hab : a < b) (hbc : b < c) (A : C) (hA : R.lev A ≤ b - a) :
    W.wr (R.left hab hbc A hA).hom (R.unit 0 a) ≫
        (R.base a c ha (hab.trans hbc) A
          (Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_of_lt hbc) a))).hom =
      (W.assoc 0 a b c _ _ _).hom ≫ W.wl _ (R.base a b ha hab A hA).hom ≫
        (R.leftZero hbc (Nat.zero_lt_of_lt hab) A (by omega)).hom := by
  simp [left, ha.ne', preimageIso]

/-- At the distinguished object the two changes of window agree. -/
theorem left_one (hab : a < b) (hbc : b < c) :
    (R.left hab hbc R.one (R.lev_one_le _)).hom =
      (R.right hab hbc R.one (R.lev_one_le _)).hom := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [R.left_zero, R.right_zero, R.leftZero_one]
  · refine R.hom_ext ha (hab.trans hbc) ?_
    rw [← cancel_mono (R.base a c ha (hab.trans hbc) R.one (R.lev_one_le _)).hom,
      R.wr_left_base ha, R.wr_right_base ha, R.leftZero_one]

/-- The changes of the left window compose. -/
@[reassoc]
theorem left_left (hab : a < b) (hbc : b < c) (hcd : c < d) (A : C) (hA : R.lev A ≤ b - a) :
    W.wr (R.right hbc hcd R.one (R.lev_one_le _)).hom (R.obj a b A hA) ≫
        (R.left hab (hbc.trans hcd) A hA).hom =
      (W.assoc a b c d _ _ _).hom ≫ W.wl _ (R.left hab hbc A hA).hom ≫
        (R.left (hab.trans hbc) hcd A
          (Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_of_lt hbc) a))).hom := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [R.left_zero, R.left_zero, R.left_zero]
    exact R.leftZero_leftZero hab hbc hcd A hA
  · have hlev := Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_of_lt (hbc.trans hcd)) a)
    refine R.hom_ext ha (hab.trans (hbc.trans hcd)) ?_
    rw [← cancel_mono (R.base a d ha (hab.trans (hbc.trans hcd)) A hlev).hom]
    have hl := congrArg (W.wl (R.unit c d)) (R.wr_left_base ha hab hbc A hA)
    simp only [W.wl_comp] at hl
    simp only [W.wr_comp, Category.assoc]
    rw [R.wr_left_base ha, R.wr_left_base ha, W.assoc_nat₁_assoc, ← W.exchange_assoc,
      R.leftZero_leftZero (Nat.zero_lt_of_lt hab) hbc hcd, W.assoc_nat₃_assoc,
      W.assoc_nat₂_assoc, reassoc_of% hl, W.assoc_pentagon_assoc]

/-- The changes of the left and of the right window commute. -/
@[reassoc]
theorem left_right (hab : a < b) (hbc : b < c) (hcd : c < d) (A : C) (hA : R.lev A ≤ c - b) :
    W.wr (R.left hbc hcd A hA).hom (R.unit a b) ≫
        (R.right hab (hbc.trans hcd) A
          (Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_of_lt hcd) b))).hom =
      (W.assoc a b c d _ _ _).hom ≫ W.wl _ (R.right hab hbc A hA).hom ≫
        (R.left (hab.trans hbc) hcd A
          (Nat.le_trans hA (Nat.sub_le_sub_left (Nat.le_of_lt hab) c))).hom := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [R.left_zero, R.right_zero, R.right_zero]
    exact R.wr_left_base hab hbc hcd A hA
  · have hlev : R.lev A ≤ d - a := by omega
    refine R.hom_ext ha (hab.trans (hbc.trans hcd)) ?_
    rw [← cancel_mono (R.base a d ha (hab.trans (hbc.trans hcd)) A hlev).hom]
    have hr := congrArg (W.wl (R.unit c d)) (R.wr_right_base ha hab hbc A hA)
    simp only [W.wl_comp] at hr
    simp only [W.wr_comp, Category.assoc]
    rw [R.wr_right_base ha, R.wr_left_base ha, W.assoc_nat₁_assoc, ← W.exchange_assoc,
      R.wr_left_base (Nat.zero_lt_of_lt hab), W.assoc_nat₃_assoc,
      W.assoc_nat₂_assoc, reassoc_of% hr, W.assoc_pentagon_assoc]

@[reassoc]
theorem right_naturality (hab : a < b) (hbc : b < c) {A B : C} (f : A ⟶ B)
    (hA : R.lev A ≤ c - b) (hB : R.lev B ≤ c - b) :
    W.wr (R.map b c f hA hB) (R.unit a b) ≫ (R.right hab hbc B hB).hom =
      (R.right hab hbc A hA).hom ≫
        R.map a c f (Nat.le_trans hA (Nat.sub_le_sub_left (Nat.le_of_lt hab) c))
          (Nat.le_trans hB (Nat.sub_le_sub_left (Nat.le_of_lt hab) c)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [R.right_zero, R.right_zero]
    exact R.base_naturality b c hab hbc ⟨A, hA⟩ ⟨B, hB⟩ (ObjectProperty.homMk f)
  · have hlev : R.lev B ≤ c - a := by omega
    refine R.hom_ext ha (hab.trans hbc) ?_
    rw [← cancel_mono (R.base a c ha (hab.trans hbc) B hlev).hom]
    simp only [W.wr_comp, Category.assoc]
    rw [R.wr_right_base ha, W.assoc_nat₁_assoc, ← W.exchange_assoc]
    erw [R.base_naturality b c (Nat.zero_lt_of_lt hab) hbc ⟨A, hA⟩ ⟨B, hB⟩ (ObjectProperty.homMk f),
      R.base_naturality a c ha (hab.trans hbc) ⟨A, _⟩ ⟨B, hlev⟩ (ObjectProperty.homMk f),
      R.wr_right_base_assoc ha]
    rfl

@[reassoc]
theorem left_naturality (hab : a < b) (hbc : b < c) {A B : C} (f : A ⟶ B)
    (hA : R.lev A ≤ b - a) (hB : R.lev B ≤ b - a) :
    W.wl (R.unit b c) (R.map a b f hA hB) ≫ (R.left hab hbc B hB).hom =
      (R.left hab hbc A hA).hom ≫
        R.map a c f (Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_of_lt hbc) a))
          (Nat.le_trans hB (Nat.sub_le_sub_right (Nat.le_of_lt hbc) a)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [R.left_zero, R.left_zero]
    exact R.leftZero_naturality hab hbc f hA hB
  · have hlev : R.lev B ≤ c - a := by omega
    refine R.hom_ext ha (hab.trans hbc) ?_
    rw [← cancel_mono (R.base a c ha (hab.trans hbc) B hlev).hom]
    simp only [W.wr_comp, Category.assoc]
    rw [R.wr_left_base ha, W.assoc_nat₂_assoc]
    have hb := congrArg (W.wl (R.unit b c))
      (R.base_naturality a b ha hab ⟨A, hA⟩ ⟨B, hB⟩ (ObjectProperty.homMk f))
    simp only [W.wl_comp] at hb
    erw [reassoc_of% hb, R.leftZero_naturality (Nat.zero_lt_of_lt hab) hbc f,
      R.base_naturality a c ha (hab.trans hbc) ⟨A, _⟩ ⟨B, hlev⟩ (ObjectProperty.homMk f),
      R.wr_left_base_assoc ha]
    rfl

end Realisation

end LanglandsSatake.Window
