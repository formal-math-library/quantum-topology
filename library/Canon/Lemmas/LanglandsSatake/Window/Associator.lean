import Canon.Lemmas.LanglandsSatake.Window.Tensor

/-!
# The associator of a closed realisation

At a window `a < b < c < d` the lifts of both bracketings of three objects are the product of
their lifts. The comparison is the lift of one map between the two objects, the same at all
windows with large gaps: the comparisons commute with the moves of each window.

## Main definitions

* `LanglandsSatake.Window.Realisation.Closure.associator`, with
  `LanglandsSatake.Window.Realisation.Closure.iso_associator`.
-/

noncomputable section

universe v u v' u'

open CategoryTheory

namespace LanglandsSatake.Window

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)]

namespace Realisation.Closure

variable {W : Product S} {C : Type u'} [Category.{v'} C] {R : Realisation W C} (T : R.Closure)
  {A B D : C} {a a' b b' c c' d d' : ℕ}

theorem gap_obj_le (hA : b + R.gap B ≤ c) (hA' : c + R.gap A ≤ d) :
    b + R.gap (T.obj A B) ≤ d := by
  have := T.lev_obj_le A B
  dsimp [gap] at *
  omega

/-- The lift of `(A B) D` as the product of three lifts. -/
def leftBracket (hD : a + R.gap D ≤ b) (hB : b + R.gap B ≤ c) (hA : c + R.gap A ≤ d) :
    R.obj a d (T.obj (T.obj A B) D) (T.lev_obj_le_sub hD (T.gap_obj_le hB hA)) ≅
      W.prod (R.obj c d A (R.lev_le_sub hA))
        (W.prod (R.obj b c B (R.lev_le_sub hB)) (R.obj a b D (R.lev_le_sub hD))) :=
  T.iso hD (T.gap_obj_le hB hA) ≪≫ W.wrIso (T.iso hB hA) _ ≪≫ W.assoc a b c d _ _ _

/-- The lift of `A (B D)` as the product of three lifts. -/
def rightBracket (hD : a + R.gap D ≤ b) (hB : b + R.gap B ≤ c) (hA : c + R.gap A ≤ d) :
    R.obj a d (T.obj A (T.obj B D)) (T.lev_obj_le_sub (T.gap_obj_le hD hB) hA) ≅
      W.prod (R.obj c d A (R.lev_le_sub hA))
        (W.prod (R.obj b c B (R.lev_le_sub hB)) (R.obj a b D (R.lev_le_sub hD))) :=
  T.iso (T.gap_obj_le hD hB) hA ≪≫ W.wlIso _ (T.iso hD hB)

/-- The move of the second window of a threefold product. -/
def shiftThree (hcc : c < c') (hbc : b < c) (hcd : c' < d) (hB : R.lev B ≤ c - b)
    (hA : R.lev A ≤ d - c') (Z : S a b) :
    W.prod (R.obj c' d A hA) (W.prod
        (R.obj b c' B (Nat.le_trans hB (Nat.sub_le_sub_right (Nat.le_of_lt hcc) b))) Z) ≅
      W.prod (R.obj c d A (Nat.le_trans hA (Nat.sub_le_sub_left (Nat.le_of_lt hcc) d)))
        (W.prod (R.obj b c B hB) Z) :=
  W.wlIso _ (R.up B hbc hcc hB Z).symm ≪≫ (W.assoc a c c' d _ _ _).symm ≪≫
    W.wrIso (R.right hcc hcd A hA) _

variable (hD : a + R.gap D ≤ b) (hB : b + R.gap B ≤ c) (hA : c + R.gap A ≤ d)

@[reassoc]
theorem rightBracket_up (hdd : d < d') :
    W.wl (R.unit d d') (T.rightBracket hD hB hA).hom ≫
        (R.up A (R.lt_of_gap_le hA) hdd (R.lev_le_sub hA) _).hom =
      (R.left ((R.lt_of_gap_le hD).trans ((R.lt_of_gap_le hB).trans (R.lt_of_gap_le hA))) hdd
        (T.obj A (T.obj B D)) (T.lev_obj_le_sub (T.gap_obj_le hD hB) hA)).hom ≫
        (T.rightBracket hD hB (hA.trans hdd.le)).hom := by
  simp only [rightBracket, Iso.trans_hom, Product.wlIso_hom, W.wl_comp, Category.assoc]
  rw [← T.iso_up_assoc (T.gap_obj_le hD hB) hA hdd]
  congr 1
  simp only [up, Iso.trans_hom, Iso.symm_hom, Product.wrIso_hom, Category.assoc]
  rw [← cancel_epi (W.assoc a c d d' _ _ _).hom, ← W.assoc_nat₃_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc, W.exchange]

@[reassoc]
theorem leftBracket_up (hdd : d < d') :
    W.wl (R.unit d d') (T.leftBracket hD hB hA).hom ≫
        (R.up A (R.lt_of_gap_le hA) hdd (R.lev_le_sub hA) _).hom =
      (R.left ((R.lt_of_gap_le hD).trans ((R.lt_of_gap_le hB).trans (R.lt_of_gap_le hA))) hdd
        (T.obj (T.obj A B) D) (T.lev_obj_le_sub hD (T.gap_obj_le hB hA))).hom ≫
        (T.leftBracket hD hB (hA.trans hdd.le)).hom := by
  simp only [leftBracket, Iso.trans_hom, Product.wrIso_hom, W.wl_comp, Category.assoc]
  rw [← T.iso_up_assoc hD (T.gap_obj_le hB hA) hdd]
  congr 1
  simp only [up, Iso.trans_hom, Iso.symm_hom, Product.wrIso_hom, Category.assoc]
  rw [← W.wr_comp_assoc (R.left _ hdd (T.obj A B) _).hom, ← T.iso_up hB hA hdd]
  simp only [up, Iso.trans_hom, Iso.symm_hom, Product.wrIso_hom, W.wr_comp, Category.assoc]
  rw [← cancel_epi (W.assoc a b d d' _ _ _).hom, Iso.hom_inv_id_assoc, ← W.assoc_nat₂_assoc,
    W.assoc_nat₁]
  congr 1
  rw [← cancel_epi (W.wr (W.assoc b c d d' (R.unit d d') _ _).hom (R.obj a b D _)),
    ← W.wr_comp_assoc (W.assoc b c d d' _ _ _).hom, Iso.hom_inv_id, W.wr_id, Category.id_comp,
    W.assoc_pentagon_assoc, Iso.hom_inv_id_assoc]

@[reassoc]
theorem rightBracket_shift₂ (hcc : c < c') (hA' : c' + R.gap A ≤ d) :
    (T.rightBracket hD (hB.trans hcc.le) hA').hom ≫
        (shiftThree (R := R) hcc (R.lt_of_gap_le hB) (R.lt_of_gap_le hA') (R.lev_le_sub hB)
          (R.lev_le_sub hA') _).hom =
      (T.rightBracket hD hB hA).hom := by
  have hac : a < c := (R.lt_of_gap_le hD).trans (R.lt_of_gap_le hB)
  have h := T.iso_up hD hB hcc
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h
  simp only [rightBracket, shiftThree, Iso.trans_hom, Iso.symm_hom, Product.wlIso_hom,
    Product.wrIso_hom, Category.assoc]
  rw [← W.wl_comp_assoc, ← h, ← T.iso_shift_assoc (T.gap_obj_le hD hB) hcc hA']
  simp only [shift, Iso.trans_hom, Iso.symm_hom, Product.wlIso_hom, Product.wrIso_hom, W.wl_comp,
    Category.assoc]
  congr 2
  rw [← cancel_epi (W.assoc a c c' d _ _ _).hom, ← W.assoc_nat₃_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc, W.exchange]

@[reassoc]
theorem leftBracket_shift₂ (hcc : c < c') (hA' : c' + R.gap A ≤ d) :
    (T.leftBracket hD (hB.trans hcc.le) hA').hom ≫
        (shiftThree (R := R) hcc (R.lt_of_gap_le hB) (R.lt_of_gap_le hA') (R.lev_le_sub hB)
          (R.lev_le_sub hA') _).hom =
      (T.leftBracket hD hB hA).hom := by
  simp only [leftBracket, shiftThree, up, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, Product.wlIso_hom, Product.wrIso_hom, Product.wrIso_inv, W.wl_comp,
    Category.assoc]
  rw [← T.iso_shift hB hcc hA']
  simp only [shift, Iso.trans_hom, Iso.symm_hom, Product.wlIso_hom, Product.wrIso_hom, W.wr_comp,
    Category.assoc]
  rw [← W.assoc_nat₂_assoc, W.assoc_nat₁]
  congr 3
  rw [← cancel_epi (W.wr (W.assoc b c c' d _ _ _).hom (R.obj a b D _)),
    ← W.wr_comp_assoc (W.assoc b c c' d _ _ _).hom, Iso.hom_inv_id, W.wr_id, Category.id_comp,
    W.assoc_pentagon_assoc, Iso.hom_inv_id_assoc]

@[reassoc]
theorem rightBracket_shift₁ (hbb : b < b') (hB' : b' + R.gap B ≤ c) :
    (T.rightBracket (hD.trans hbb.le) hB' hA).hom ≫
        W.wl (R.obj c d A (R.lev_le_sub hA)) (R.shift B D (R.lt_of_gap_le hD) hbb
          (R.lt_of_gap_le hB') (R.lev_le_sub hB') (R.lev_le_sub hD)).hom =
      (T.rightBracket hD hB hA).hom := by
  simp only [rightBracket, Iso.trans_hom, Product.wlIso_hom, Category.assoc]
  rw [← W.wl_comp, T.iso_shift hD hbb hB']

@[reassoc]
theorem leftBracket_shift₁ (hbb : b < b') (hB' : b' + R.gap B ≤ c) :
    (T.leftBracket (hD.trans hbb.le) hB' hA).hom ≫
        W.wl (R.obj c d A (R.lev_le_sub hA)) (R.shift B D (R.lt_of_gap_le hD) hbb
          (R.lt_of_gap_le hB') (R.lev_le_sub hB') (R.lev_le_sub hD)).hom =
      (T.leftBracket hD hB hA).hom := by
  simp only [leftBracket, Iso.trans_hom, Product.wrIso_hom, Category.assoc]
  rw [← T.iso_shift hD hbb (T.gap_obj_le hB' hA)]
  simp only [shift, Iso.trans_hom, Iso.symm_hom, Product.wlIso_hom, Product.wrIso_hom, W.wl_comp,
    Category.assoc]
  congr 1
  rw [← W.wr_comp_assoc (R.right hbb _ (T.obj A B) _).hom, ← T.iso_down hbb hB' hA]
  simp only [down, Iso.trans_hom, Product.wlIso_hom, W.wr_comp, Category.assoc]
  rw [← W.assoc_nat₃_assoc, ← W.exchange_assoc, W.assoc_nat₂]
  congr 1
  rw [← cancel_epi (W.assoc a b b' d _ _ _).hom, Iso.hom_inv_id_assoc, ← W.assoc_nat₁_assoc]
  congr 1
  rw [← W.assoc_pentagon_assoc, W.wl_hom_inv_assoc]

/-- The move of the bottom window of a threefold product. -/
def downThree (haa : a' < a) :
    W.prod (W.prod (R.obj c d A (R.lev_le_sub hA)) (W.prod (R.obj b c B (R.lev_le_sub hB))
        (R.obj a b D (R.lev_le_sub hD)))) (R.unit a' a) ≅
      W.prod (R.obj c d A (R.lev_le_sub hA)) (W.prod (R.obj b c B (R.lev_le_sub hB))
        (R.obj a' b D (Nat.le_trans (R.lev_le_sub hD) (Nat.sub_le_sub_left haa.le b)))) :=
  W.assoc a' a c d _ _ _ ≪≫ W.wlIso _ (R.down D haa (R.lt_of_gap_le hD) (R.lev_le_sub hD) _)

@[reassoc]
theorem rightBracket_down (haa : a' < a) :
    W.wr (T.rightBracket hD hB hA).hom (R.unit a' a) ≫ (downThree (R := R) hD hB hA haa).hom =
      (R.right haa ((R.lt_of_gap_le hD).trans ((R.lt_of_gap_le hB).trans (R.lt_of_gap_le hA)))
        (T.obj A (T.obj B D)) (T.lev_obj_le_sub (T.gap_obj_le hD hB) hA)).hom ≫
        (T.rightBracket ((Nat.add_le_add_right haa.le _).trans hD) hB hA).hom := by
  simp only [rightBracket, downThree, Iso.trans_hom, Product.wlIso_hom, W.wr_comp, Category.assoc]
  rw [W.assoc_nat₂_assoc, ← W.wl_comp, T.iso_down haa hD hB, W.wl_comp,
    ← T.iso_down_assoc haa (T.gap_obj_le hD hB) hA]
  simp only [down, Iso.trans_hom, Product.wlIso_hom, Category.assoc]

@[reassoc]
theorem leftBracket_down (haa : a' < a) :
    W.wr (T.leftBracket hD hB hA).hom (R.unit a' a) ≫ (downThree (R := R) hD hB hA haa).hom =
      (R.right haa ((R.lt_of_gap_le hD).trans ((R.lt_of_gap_le hB).trans (R.lt_of_gap_le hA)))
        (T.obj (T.obj A B) D) (T.lev_obj_le_sub hD (T.gap_obj_le hB hA))).hom ≫
        (T.leftBracket ((Nat.add_le_add_right haa.le _).trans hD) hB hA).hom := by
  simp only [leftBracket, downThree, Iso.trans_hom, Product.wrIso_hom, Product.wlIso_hom,
    W.wr_comp, Category.assoc]
  rw [← T.iso_down_assoc haa hD (T.gap_obj_le hB hA)]
  simp only [down, Iso.trans_hom, Product.wlIso_hom, W.wl_comp, Category.assoc]
  rw [W.assoc_pentagon_assoc, W.assoc_nat₁_assoc, ← W.assoc_nat₃, W.exchange_assoc]

/-- A map agrees with the comparison of the two bracketings at a window. -/
def AssociatesAt (h : T.obj (T.obj A B) D ⟶ T.obj A (T.obj B D)) : Prop :=
  R.map a d h (T.lev_obj_le_sub hD (T.gap_obj_le hB hA))
      (T.lev_obj_le_sub (T.gap_obj_le hD hB) hA) ≫ (T.rightBracket hD hB hA).hom =
    (T.leftBracket hD hB hA).hom

variable {T hD hB hA} {h : T.obj (T.obj A B) D ⟶ T.obj A (T.obj B D)}

theorem AssociatesAt.up (H : T.AssociatesAt hD hB hA h) (hdd : d < d') :
    T.AssociatesAt hD hB (hA.trans hdd.le) h := by
  have had : a < d := (R.lt_of_gap_le hD).trans ((R.lt_of_gap_le hB).trans (R.lt_of_gap_le hA))
  unfold AssociatesAt at H ⊢
  rw [← cancel_epi (R.left had hdd (T.obj (T.obj A B) D)
      (T.lev_obj_le_sub hD (T.gap_obj_le hB hA))).hom,
    ← R.left_naturality_assoc had hdd h _ (T.lev_obj_le_sub (T.gap_obj_le hD hB) hA),
    ← T.rightBracket_up hD hB hA hdd, ← W.wl_comp_assoc, H, T.leftBracket_up hD hB hA hdd]

theorem AssociatesAt.shift₂ (H : T.AssociatesAt hD hB hA h) (hcc : c < c')
    (hA' : c' + R.gap A ≤ d) : T.AssociatesAt hD (hB.trans hcc.le) hA' h := by
  unfold AssociatesAt at H ⊢
  rw [← cancel_mono (shiftThree (R := R) hcc (R.lt_of_gap_le hB) (R.lt_of_gap_le hA')
    (R.lev_le_sub hB) (R.lev_le_sub hA') _).hom, Category.assoc,
    T.rightBracket_shift₂ hD hB hA hcc hA', H, T.leftBracket_shift₂ hD hB hA hcc hA']

theorem AssociatesAt.shift₁ (H : T.AssociatesAt hD hB hA h) (hbb : b < b')
    (hB' : b' + R.gap B ≤ c) : T.AssociatesAt (hD.trans hbb.le) hB' hA h := by
  unfold AssociatesAt at H ⊢
  rw [← cancel_mono (W.wl (R.obj c d A (R.lev_le_sub hA)) (R.shift B D (R.lt_of_gap_le hD) hbb
    (R.lt_of_gap_le hB') (R.lev_le_sub hB') (R.lev_le_sub hD)).hom), Category.assoc,
    T.rightBracket_shift₁ hD hB hA hbb hB', H, T.leftBracket_shift₁ hD hB hA hbb hB']

theorem associatesAt_of_down (haa : a' < a) (ha : 0 = a')
    (H : T.AssociatesAt ((Nat.add_le_add_right haa.le _).trans hD) hB hA h) :
    T.AssociatesAt hD hB hA h := by
  subst ha
  have had : a < d := (R.lt_of_gap_le hD).trans ((R.lt_of_gap_le hB).trans (R.lt_of_gap_le hA))
  unfold AssociatesAt at H ⊢
  refine R.hom_ext haa had ?_
  rw [← cancel_mono (downThree (R := R) hD hB hA haa).hom]
  simp only [W.wr_comp, Category.assoc]
  rw [T.rightBracket_down hD hB hA haa, R.right_naturality_assoc haa had h _
    (T.lev_obj_le_sub (T.gap_obj_le hD hB) hA), H, T.leftBracket_down hD hB hA haa]

variable (T A B D)

theorem existsUnique_isIso_associates (hD : 0 + R.gap D ≤ b) (hB : b + R.gap B ≤ c)
    (hA : c + R.gap A ≤ d) : ∃ e : T.obj (T.obj A B) D ≅ T.obj A (T.obj B D),
      T.AssociatesAt hD hB hA e.hom := by
  have hd : 0 < d := (R.lt_of_gap_le hD).trans ((R.lt_of_gap_le hB).trans (R.lt_of_gap_le hA))
  let e := T.leftBracket hD hB hA ≪≫ (T.rightBracket hD hB hA).symm
  obtain ⟨f, hf⟩ := R.exists_map_eq hd _ _ e.hom
  obtain ⟨g, hg⟩ := R.exists_map_eq hd _ _ e.inv
  refine ⟨⟨f, g, R.map_injective hd (T.lev_obj_le_sub hD (T.gap_obj_le hB hA))
    (T.lev_obj_le_sub hD (T.gap_obj_le hB hA)) ?_,
    R.map_injective hd (T.lev_obj_le_sub (T.gap_obj_le hD hB) hA)
    (T.lev_obj_le_sub (T.gap_obj_le hD hB) hA) ?_⟩, ?_⟩
  · rw [R.map_comp f g _ (T.lev_obj_le_sub (T.gap_obj_le hD hB) hA), hf, hg, R.map_id,
      Iso.hom_inv_id]
  · rw [R.map_comp g f _ (T.lev_obj_le_sub hD (T.gap_obj_le hB hA)), hg, hf, R.map_id,
      Iso.inv_hom_id]
  · unfold AssociatesAt
    rw [hf]
    simp [e]

/-- The associator. -/
def associator : T.obj (T.obj A B) D ≅ T.obj A (T.obj B D) :=
  (T.existsUnique_isIso_associates A B D (b := R.gap D) (c := R.gap D + R.gap B)
    (d := R.gap D + R.gap B + R.gap A) (Nat.zero_add _).le le_rfl le_rfl).choose

variable {A B D}

theorem associatesAt_associator (hD : a + R.gap D ≤ b) (hB : b + R.gap B ≤ c)
    (hA : c + R.gap A ≤ d) : T.AssociatesAt hD hB hA (T.associator A B D).hom := by
  suffices H : ∀ {b c d : ℕ} (hD : 0 + R.gap D ≤ b) (hB : b + R.gap B ≤ c)
      (hA : c + R.gap A ≤ d), T.AssociatesAt hD hB hA (T.associator A B D).hom by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact H hD hB hA
    · exact associatesAt_of_down ha rfl (H _ hB hA)
  intro b c d hD hB hA
  have hb₀ : R.gap D ≤ b := (Nat.zero_add _).ge.trans hD
  have hc₀ : R.gap D + R.gap B ≤ c := (Nat.add_le_add_right hb₀ _).trans hB
  have hA₀ : R.gap D + R.gap B + R.gap A ≤ d := (Nat.add_le_add_right hc₀ _).trans hA
  have h₀ : T.AssociatesAt (A := A) (B := B) (D := D) (a := 0) (b := R.gap D)
      (c := R.gap D + R.gap B) (d := R.gap D + R.gap B + R.gap A) (Nat.zero_add _).le le_rfl le_rfl
      (T.associator A B D).hom :=
    (T.existsUnique_isIso_associates A B D _ _ _).choose_spec
  have h₁ : T.AssociatesAt (A := A) (B := B) (D := D) (a := 0) (b := R.gap D)
      (c := R.gap D + R.gap B) (d := d) (Nat.zero_add _).le le_rfl hA₀
      (T.associator A B D).hom := by
    rcases hA₀.eq_or_lt with e | e
    · subst e; exact h₀
    · exact h₀.up e
  have h₂ : T.AssociatesAt (A := A) (B := B) (D := D) (a := 0) (b := R.gap D)
      (c := c) (d := d) (Nat.zero_add _).le hc₀ hA (T.associator A B D).hom := by
    rcases hc₀.eq_or_lt with e | e
    · subst e; exact h₁
    · exact h₁.shift₂ e hA
  rcases hb₀.eq_or_lt with e | e
  · subst e; exact h₂
  · exact h₂.shift₁ e hB

/-- **The associator is the comparison of the bracketings at every window.** -/
@[reassoc]
theorem iso_associator (hD : a + R.gap D ≤ b) (hB : b + R.gap B ≤ c) (hA : c + R.gap A ≤ d) :
    R.map a d (T.associator A B D).hom (T.lev_obj_le_sub hD (T.gap_obj_le hB hA))
        (T.lev_obj_le_sub (T.gap_obj_le hD hB) hA) ≫ (T.rightBracket hD hB hA).hom =
      (T.leftBracket hD hB hA).hom :=
  T.associatesAt_associator hD hB hA

end Realisation.Closure

end LanglandsSatake.Window
