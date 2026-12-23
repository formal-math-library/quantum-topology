import Canon.Lemmas.LanglandsSatake.Window.Associator

/-!
# The unitors of a closed realisation

The products with the distinguished object are the objects themselves: at every window the
comparison is the change of the left or of the right window, and it is the lift of one map.

## Main definitions

* `LanglandsSatake.Window.Realisation.Closure.rightUnitor`,
  `LanglandsSatake.Window.Realisation.Closure.leftUnitor`.
-/

noncomputable section

universe v u v' u'

open CategoryTheory

namespace LanglandsSatake.Window

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)]

namespace Realisation.Closure

variable {W : Product S} {C : Type u'} [Category.{v'} C] {R : Realisation W C} (T : R.Closure)
  {A : C} {a a' b b' c c' : ℕ}

theorem exists_iso_map_eq {A B : C} (hc : 0 < c) (hA : R.lev A ≤ c - 0) (hB : R.lev B ≤ c - 0)
    (e : R.obj 0 c A hA ≅ R.obj 0 c B hB) : ∃ i : A ≅ B, R.map 0 c i.hom hA hB = e.hom := by
  obtain ⟨f, hf⟩ := R.exists_map_eq hc _ _ e.hom
  obtain ⟨g, hg⟩ := R.exists_map_eq hc _ _ e.inv
  refine ⟨⟨f, g, R.map_injective hc hA hA ?_, R.map_injective hc hB hB ?_⟩, hf⟩
  · rw [R.map_comp f g _ hB, hf, hg, R.map_id, Iso.hom_inv_id]
  · rw [R.map_comp g f _ hA, hg, hf, R.map_id, Iso.inv_hom_id]

theorem lev_le_of_gap (hB : a + R.gap R.one ≤ b) (hA : b + R.gap A ≤ c) : R.lev A ≤ c - a := by
  dsimp [gap] at *
  omega

/-- A map agrees with the right transition at a window. -/
def RightUnitAt (hB : a + R.gap R.one ≤ b) (hA : b + R.gap A ≤ c)
    (h : T.obj A R.one ⟶ A) : Prop :=
  R.map a c h (T.lev_obj_le_sub hB hA) (lev_le_of_gap hB hA) =
    (T.iso hB hA).hom ≫
      (R.right (R.lt_of_gap_le hB) (R.lt_of_gap_le hA) A (R.lev_le_sub hA)).hom

/-- A map agrees with the left transition at a window. -/
def LeftUnitAt (hB : a + R.gap A ≤ b) (hA : b + R.gap R.one ≤ c) (h : T.obj R.one A ⟶ A) : Prop :=
  R.map a c h (T.lev_obj_le_sub hB hA)
      (Nat.le_trans (R.lev_le_sub hB) (Nat.sub_le_sub_right (R.lt_of_gap_le hA).le a)) =
    (T.iso hB hA).hom ≫
      (R.left (R.lt_of_gap_le hB) (R.lt_of_gap_le hA) A (R.lev_le_sub hB)).hom

variable {T}

theorem RightUnitAt.up {hB : a + R.gap R.one ≤ b} {hA : b + R.gap A ≤ c} {h : T.obj A R.one ⟶ A}
    (H : T.RightUnitAt hB hA h) (hcc : c < c') : T.RightUnitAt hB (hA.trans hcc.le) h := by
  have hab := R.lt_of_gap_le hB
  have hbc := R.lt_of_gap_le hA
  unfold RightUnitAt at H ⊢
  rw [← cancel_epi (R.left (hab.trans hbc) hcc (T.obj A R.one) (T.lev_obj_le_sub hB hA)).hom,
    ← R.left_naturality (hab.trans hbc) hcc h _ (lev_le_of_gap hB hA), H,
    ← T.iso_up_assoc hB hA hcc, W.wl_comp, Category.assoc]
  congr 1
  simp only [Realisation.up, Iso.trans_hom, Iso.symm_hom, Product.wrIso_hom, Category.assoc]
  rw [R.left_right hab hbc hcc A, Iso.inv_hom_id_assoc]

theorem RightUnitAt.shift {hB : a + R.gap R.one ≤ b} {hA : b + R.gap A ≤ c}
    {h : T.obj A R.one ⟶ A} (H : T.RightUnitAt hB hA h) (hbb : b < b')
    (hA' : b' + R.gap A ≤ c) : T.RightUnitAt (hB.trans hbb.le) hA' h := by
  have hab := R.lt_of_gap_le hB
  unfold RightUnitAt at H ⊢
  rw [H, ← T.iso_shift hB hbb hA', Category.assoc]
  congr 1
  simp only [Realisation.shift, Iso.trans_hom, Iso.symm_hom, Product.wlIso_hom,
    Product.wrIso_hom, Category.assoc]
  rw [R.right_right hab hbb (R.lt_of_gap_le hA') A, ← R.left_one hab hbb,
    Iso.inv_hom_id_assoc, W.wl_inv_hom_assoc]

theorem rightUnitAt_of_down {hB : a + R.gap R.one ≤ b} {hA : b + R.gap A ≤ c}
    {h : T.obj A R.one ⟶ A} (haa : a' < a) (ha : 0 = a')
    (H : T.RightUnitAt ((Nat.add_le_add_right haa.le _).trans hB) hA h) :
    T.RightUnitAt hB hA h := by
  subst ha
  have hab := R.lt_of_gap_le hB
  have hbc := R.lt_of_gap_le hA
  unfold RightUnitAt at H ⊢
  refine R.hom_ext haa (hab.trans hbc) ?_
  rw [← cancel_mono (R.right haa (hab.trans hbc) A (lev_le_of_gap hB hA)).hom,
    R.right_naturality haa (hab.trans hbc) h _ (lev_le_of_gap hB hA), H,
    ← T.iso_down_assoc haa hB hA, W.wr_comp, Category.assoc]
  congr 1
  simp only [Realisation.down, Iso.trans_hom, Product.wlIso_hom, Category.assoc]
  rw [R.right_right haa hab hbc A]

theorem LeftUnitAt.up {hB : a + R.gap A ≤ b} {hA : b + R.gap R.one ≤ c} {h : T.obj R.one A ⟶ A}
    (H : T.LeftUnitAt hB hA h) (hcc : c < c') : T.LeftUnitAt hB (hA.trans hcc.le) h := by
  have hab := R.lt_of_gap_le hB
  have hbc := R.lt_of_gap_le hA
  have hlev : R.lev A ≤ c - a :=
    Nat.le_trans (R.lev_le_sub hB) (Nat.sub_le_sub_right hbc.le a)
  unfold LeftUnitAt at H ⊢
  rw [← cancel_epi (R.left (hab.trans hbc) hcc (T.obj R.one A) (T.lev_obj_le_sub hB hA)).hom,
    ← R.left_naturality (hab.trans hbc) hcc h _ hlev, H, ← T.iso_up_assoc hB hA hcc, W.wl_comp,
    Category.assoc]
  congr 1
  simp only [Realisation.up, Iso.trans_hom, Iso.symm_hom, Product.wrIso_hom, Category.assoc]
  rw [R.left_one hbc hcc, R.left_left hab hbc hcc A, Iso.inv_hom_id_assoc]

theorem LeftUnitAt.shift {hB : a + R.gap A ≤ b} {hA : b + R.gap R.one ≤ c}
    {h : T.obj R.one A ⟶ A} (H : T.LeftUnitAt hB hA h) (hbb : b < b')
    (hA' : b' + R.gap R.one ≤ c) : T.LeftUnitAt (hB.trans hbb.le) hA' h := by
  have hab := R.lt_of_gap_le hB
  unfold LeftUnitAt at H ⊢
  rw [H, ← T.iso_shift hB hbb hA', Category.assoc]
  congr 1
  simp only [Realisation.shift, Iso.trans_hom, Iso.symm_hom, Product.wlIso_hom,
    Product.wrIso_hom, Category.assoc]
  rw [R.left_left hab hbb (R.lt_of_gap_le hA') A, Iso.inv_hom_id_assoc, W.wl_inv_hom_assoc]

theorem leftUnitAt_of_down {hB : a + R.gap A ≤ b} {hA : b + R.gap R.one ≤ c}
    {h : T.obj R.one A ⟶ A} (haa : a' < a) (ha : 0 = a')
    (H : T.LeftUnitAt ((Nat.add_le_add_right haa.le _).trans hB) hA h) :
    T.LeftUnitAt hB hA h := by
  subst ha
  have hab := R.lt_of_gap_le hB
  have hbc := R.lt_of_gap_le hA
  have hlev : R.lev A ≤ c - a :=
    Nat.le_trans (R.lev_le_sub hB) (Nat.sub_le_sub_right hbc.le a)
  unfold LeftUnitAt at H ⊢
  refine R.hom_ext haa (hab.trans hbc) ?_
  rw [← cancel_mono (R.right haa (hab.trans hbc) A hlev).hom,
    R.right_naturality haa (hab.trans hbc) h _ hlev, H, ← T.iso_down_assoc haa hB hA, W.wr_comp,
    Category.assoc]
  congr 1
  simp only [Realisation.down, Iso.trans_hom, Product.wlIso_hom, Category.assoc]
  rw [R.left_right haa hab hbc A]

variable (T) (A)

theorem exists_rightUnitor :
    ∃ i : T.obj A R.one ≅ A,
      T.RightUnitAt (a := 0) (Nat.zero_add (R.gap R.one)).le le_rfl i.hom := by
  have hB : 0 + R.gap R.one ≤ R.gap R.one := (Nat.zero_add _).le
  obtain ⟨i, hi⟩ := exists_iso_map_eq ((R.lt_of_gap_le hB).trans (R.lt_of_gap_le (A := A) le_rfl))
    (T.lev_obj_le_sub (A := A) hB le_rfl) (lev_le_of_gap (A := A) hB le_rfl)
    (T.iso hB le_rfl ≪≫ R.right (R.lt_of_gap_le hB) (R.lt_of_gap_le le_rfl) A (R.lev_le_sub le_rfl))
  exact ⟨i, hi⟩

theorem exists_leftUnitor :
    ∃ i : T.obj R.one A ≅ A,
      T.LeftUnitAt (a := 0) (Nat.zero_add (R.gap A)).le le_rfl i.hom := by
  have hB : 0 + R.gap A ≤ R.gap A := (Nat.zero_add _).le
  have hb : R.gap A < R.gap A + R.gap R.one := R.lt_of_gap_le le_rfl
  obtain ⟨i, hi⟩ := exists_iso_map_eq ((R.lt_of_gap_le hB).trans hb)
    (T.lev_obj_le_sub (A := R.one) hB le_rfl)
    (Nat.le_trans (R.lev_le_sub hB) (Nat.sub_le_sub_right hb.le 0))
    (T.iso hB le_rfl ≪≫ R.left (R.lt_of_gap_le hB) hb A (R.lev_le_sub hB))
  exact ⟨i, hi⟩

/-- The right unitor. -/
def rightUnitor : T.obj A R.one ≅ A :=
  (T.exists_rightUnitor A).choose

/-- The left unitor. -/
def leftUnitor : T.obj R.one A ≅ A :=
  (T.exists_leftUnitor A).choose

variable {A}

theorem rightUnitAt_rightUnitor (hB : a + R.gap R.one ≤ b) (hA : b + R.gap A ≤ c) :
    T.RightUnitAt hB hA (T.rightUnitor A).hom := by
  suffices H : ∀ {b c : ℕ} (hB : 0 + R.gap R.one ≤ b) (hA : b + R.gap A ≤ c),
      T.RightUnitAt hB hA (T.rightUnitor A).hom by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact H hB hA
    · exact rightUnitAt_of_down ha rfl (H _ hA)
  intro b c hB hA
  have hb₀ : R.gap R.one ≤ b := (Nat.zero_add _).ge.trans hB
  have hA₀ : R.gap R.one + R.gap A ≤ c := (Nat.add_le_add_right hb₀ _).trans hA
  have h₁ : T.RightUnitAt (a := 0) (Nat.zero_add _).le hA₀ (T.rightUnitor A).hom := by
    rcases hA₀.eq_or_lt with e | e
    · subst e; exact (T.exists_rightUnitor A).choose_spec
    · exact RightUnitAt.up (T.exists_rightUnitor A).choose_spec e
  rcases hb₀.eq_or_lt with e | e
  · subst e; exact h₁
  · exact h₁.shift e hA

theorem leftUnitAt_leftUnitor (hB : a + R.gap A ≤ b) (hA : b + R.gap R.one ≤ c) :
    T.LeftUnitAt hB hA (T.leftUnitor A).hom := by
  suffices H : ∀ {b c : ℕ} (hB : 0 + R.gap A ≤ b) (hA : b + R.gap R.one ≤ c),
      T.LeftUnitAt hB hA (T.leftUnitor A).hom by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact H hB hA
    · exact leftUnitAt_of_down ha rfl (H _ hA)
  intro b c hB hA
  have hb₀ : R.gap A ≤ b := (Nat.zero_add _).ge.trans hB
  have hA₀ : R.gap A + R.gap R.one ≤ c := (Nat.add_le_add_right hb₀ _).trans hA
  have h₁ : T.LeftUnitAt (a := 0) (Nat.zero_add _).le hA₀ (T.leftUnitor A).hom := by
    rcases hA₀.eq_or_lt with e | e
    · subst e; exact (T.exists_leftUnitor A).choose_spec
    · exact LeftUnitAt.up (T.exists_leftUnitor A).choose_spec e
  rcases hb₀.eq_or_lt with e | e
  · subst e; exact h₁
  · exact h₁.shift e hA

end Realisation.Closure

end LanglandsSatake.Window
