import Canon.Lemmas.LanglandsSatake.Window.Representative

/-!
# The product functor of a closed realisation

For maps `f : A ⟶ A'` and `g : B ⟶ B'` there is exactly one map between the objects representing
the two products that agrees with `f ⊗ g` at one large window; it agrees with it at all of them,
so the products form a functor.

## Main definitions

* `LanglandsSatake.Window.Realisation.Closure.tensorHom`, with
  `LanglandsSatake.Window.Realisation.Closure.iso_naturality`.
-/

noncomputable section

universe v u v' u'

open CategoryTheory

namespace LanglandsSatake.Window

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)]

namespace Realisation

variable {W : Product S} {C : Type u'} [Category.{v'} C] (R : Realisation W C) {a b c : ℕ}

theorem lev_le_sub {A : C} (h : b + R.gap A ≤ c) : R.lev A ≤ c - b := by
  dsimp [gap] at h; omega

theorem lt_of_gap_le {A : C} (h : b + R.gap A ≤ c) : b < c := by
  dsimp [gap] at h; omega

theorem map_injective (hc : 0 < c) {A B : C} (hA : R.lev A ≤ c - 0) (hB : R.lev B ≤ c - 0)
    {f g : A ⟶ B} (h : R.map 0 c f hA hB = R.map 0 c g hA hB) : f = g :=
  congrArg InducedCategory.Hom.hom ((R.L_bijective c hc ⟨A, hA⟩ ⟨B, hB⟩).1 h)

theorem exists_map_eq (hc : 0 < c) {A B : C} (hA : R.lev A ≤ c - 0) (hB : R.lev B ≤ c - 0)
    (p : R.obj 0 c A hA ⟶ R.obj 0 c B hB) : ∃ f : A ⟶ B, R.map 0 c f hA hB = p := by
  obtain ⟨f, hf⟩ := (R.L_bijective c hc ⟨A, hA⟩ ⟨B, hB⟩).2 p
  exact ⟨f.hom, hf⟩

theorem map_id {A : C} (hA : R.lev A ≤ b - a) : R.map a b (𝟙 A) hA hA = 𝟙 _ :=
  (R.L a b).map_id ⟨A, hA⟩

@[reassoc]
theorem map_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (hA : R.lev A ≤ b - a)
    (hB : R.lev B ≤ b - a) (hD : R.lev D ≤ b - a) :
    R.map a b (f ≫ g) hA hD = R.map a b f hA hB ≫ R.map a b g hB hD :=
  (R.L a b).map_comp (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) (Z := ⟨D, hD⟩) (ObjectProperty.homMk f)
    (ObjectProperty.homMk g)

namespace Closure

variable {R} (T : R.Closure) {A A' A'' B B' B'' : C} {a' b' c' : ℕ}

theorem lev_obj_le_sub (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c) :
    R.lev (T.obj A B) ≤ c - a := by
  have := T.lev_obj_le A B
  dsimp [gap] at *
  omega

/-- A map agrees with `f ⊗ g` at a window. -/
def NaturalAt (f : A ⟶ A') (g : B ⟶ B') (h : T.obj A B ⟶ T.obj A' B') (hB : a + R.gap B ≤ b)
    (hA : b + R.gap A ≤ c) (hB' : a + R.gap B' ≤ b) (hA' : b + R.gap A' ≤ c) : Prop :=
  R.map a c h (T.lev_obj_le_sub hB hA) (T.lev_obj_le_sub hB' hA') ≫ (T.iso hB' hA').hom =
    (T.iso hB hA).hom ≫ W.wr (R.map b c f (R.lev_le_sub hA) (R.lev_le_sub hA')) _ ≫
      W.wl _ (R.map a b g (R.lev_le_sub hB) (R.lev_le_sub hB'))

variable {T} {f : A ⟶ A'} {g : B ⟶ B'} {h : T.obj A B ⟶ T.obj A' B'} {hB : a + R.gap B ≤ b}
  {hA : b + R.gap A ≤ c} {hB' : a + R.gap B' ≤ b} {hA' : b + R.gap A' ≤ c}

theorem NaturalAt.up (H : T.NaturalAt f g h hB hA hB' hA') (hcc : c < c') :
    T.NaturalAt f g h hB (hA.trans hcc.le) hB' (hA'.trans hcc.le) := by
  have hbc : b < c := R.lt_of_gap_le hA
  have hab : a < b := R.lt_of_gap_le hB
  unfold NaturalAt at H ⊢
  have H' := congrArg (W.wl (R.unit c c')) H
  rw [W.wl_comp, W.wl_comp] at H'
  rw [← cancel_epi (R.left (hab.trans hbc) hcc (T.obj A B) (T.lev_obj_le_sub hB hA)).hom,
    ← R.left_naturality_assoc (hab.trans hbc) hcc h _ (T.lev_obj_le_sub hB' hA'),
    ← T.iso_up hB' hA' hcc, reassoc_of% H', R.up_naturality hbc hcc f _ (R.lev_le_sub hA'),
    T.iso_up_assoc hB hA hcc]

theorem NaturalAt.shift (hbb : b < b') (hA₁ : b' + R.gap A ≤ c) (hA₁' : b' + R.gap A' ≤ c)
    (H : T.NaturalAt f g h hB hA hB' hA') :
    T.NaturalAt f g h (hB.trans hbb.le) hA₁ (hB'.trans hbb.le) hA₁' := by
  have hab : a < b := R.lt_of_gap_le hB
  unfold NaturalAt at H ⊢
  rw [← cancel_mono (R.shift A' B' hab hbb (R.lt_of_gap_le hA₁) (R.lev_le_sub hA₁')
    (R.lev_le_sub hB')).hom]
  simp only [Category.assoc]
  rw [T.iso_shift hB' hbb hA₁', H,
    ← Category.assoc (W.wr (R.map b' c f _ _) _) (W.wl _ _),
    R.shift_naturality hab hbb (R.lt_of_gap_le hA₁) f g _ (R.lev_le_sub hA₁') _ (R.lev_le_sub hB'),
    T.iso_shift_assoc hB hbb hA₁]

theorem naturalAt_of_down (haa : a' < a) (ha : 0 = a')
    (H : T.NaturalAt (a := a') f g h ((Nat.add_le_add_right haa.le _).trans hB) hA
      ((Nat.add_le_add_right haa.le _).trans hB') hA') :
    T.NaturalAt f g h hB hA hB' hA' := by
  subst ha
  have hab : a < b := R.lt_of_gap_le hB
  have hac : a < c := hab.trans (R.lt_of_gap_le hA)
  unfold NaturalAt at H ⊢
  refine R.hom_ext haa hac ?_
  rw [← cancel_mono (R.down B' haa hab (R.lev_le_sub hB') _).hom]
  simp only [W.wr_comp, Category.assoc]
  rw [T.iso_down haa, R.right_naturality_assoc haa hac h _ (T.lev_obj_le_sub hB' hA'), H,
    ← W.wr_comp_assoc (W.wr _ _) (W.wl _ _),
    R.down_naturality haa hab _ g (R.lev_le_sub hB) (R.lev_le_sub hB'), T.iso_down_assoc haa]

variable (T f g)

/-- The window at which the product of two maps is defined. -/
abbrev homBottom (B B' : C) : ℕ :=
  max (R.gap B) (R.gap B')

theorem existsUnique_naturalAt (hB : 0 + R.gap B ≤ b) (hA : b + R.gap A ≤ c)
    (hB' : 0 + R.gap B' ≤ b) (hA' : b + R.gap A' ≤ c) :
    ∃! h, T.NaturalAt f g h hB hA hB' hA' := by
  have hc : 0 < c := (R.lt_of_gap_le hB).trans (R.lt_of_gap_le hA)
  obtain ⟨h, hh⟩ := R.exists_map_eq hc (T.lev_obj_le_sub hB hA) (T.lev_obj_le_sub hB' hA')
    (((T.iso hB hA).hom ≫ W.wr (R.map b c f (R.lev_le_sub hA) (R.lev_le_sub hA')) _ ≫
      W.wl _ (R.map 0 b g (R.lev_le_sub hB) (R.lev_le_sub hB'))) ≫ (T.iso hB' hA').inv)
  refine ⟨h, ?_, fun h' hh' => R.map_injective hc (T.lev_obj_le_sub hB hA)
    (T.lev_obj_le_sub hB' hA') ?_⟩
  · dsimp only
    unfold NaturalAt
    rw [hh]
    simp
  · unfold NaturalAt at hh'
    rw [← cancel_mono (T.iso hB' hA').hom, hh', hh]
    simp

/-- The product of two maps. -/
def tensorHom : T.obj A B ⟶ T.obj A' B' :=
  (T.existsUnique_naturalAt f g
    (b := homBottom (R := R) B B') (c := homBottom (R := R) B B' + max (R.gap A) (R.gap A'))
    (by simp) (by simp) (by simp) (by simp)).choose

theorem iso_naturalityAt (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c)
    (hB' : a + R.gap B' ≤ b) (hA' : b + R.gap A' ≤ c) :
    T.NaturalAt f g (T.tensorHom f g) hB hA hB' hA' := by
  suffices H : ∀ {b c : ℕ} (hB : 0 + R.gap B ≤ b) (hA : b + R.gap A ≤ c)
      (hB' : 0 + R.gap B' ≤ b) (hA' : b + R.gap A' ≤ c),
      T.NaturalAt f g (T.tensorHom f g) hB hA hB' hA' by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact H hB hA hB' hA'
    · exact naturalAt_of_down ha rfl (H _ hA _ hA')
  intro b c hB hA hB' hA'
  have hb₀ : homBottom (R := R) B B' ≤ b := by dsimp [homBottom, gap] at *; omega
  have h₀ : T.NaturalAt f g (T.tensorHom f g) (a := 0) (b := homBottom (R := R) B B')
      (c := homBottom (R := R) B B' + max (R.gap A) (R.gap A'))
      (by simp) (by simp) (by simp) (by simp) :=
    (T.existsUnique_naturalAt f g _ _ _ _).choose_spec.1
  have h₁ : T.NaturalAt f g (T.tensorHom f g) (a := 0) (b := homBottom (R := R) B B') (c := c)
      (by simp) (Nat.le_trans (Nat.add_le_add_right hb₀ _) hA) (by simp)
      (Nat.le_trans (Nat.add_le_add_right hb₀ _) hA') := by
    rcases (show homBottom (R := R) B B' + max (R.gap A) (R.gap A') ≤ c by
      dsimp [homBottom, gap] at *; omega).eq_or_lt with e | e
    · subst e; exact h₀
    · exact h₀.up e
  rcases hb₀.eq_or_lt with e | e
  · subst e; exact h₁
  · exact h₁.shift e hA hA'

/-- The isomorphisms are natural. -/
@[reassoc]
theorem iso_naturality (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c)
    (hB' : a + R.gap B' ≤ b) (hA' : b + R.gap A' ≤ c) :
    R.map a c (T.tensorHom f g) (T.lev_obj_le_sub hB hA) (T.lev_obj_le_sub hB' hA') ≫
        (T.iso hB' hA').hom =
      (T.iso hB hA).hom ≫ W.wr (R.map b c f (R.lev_le_sub hA) (R.lev_le_sub hA')) _ ≫
        W.wl _ (R.map a b g (R.lev_le_sub hB) (R.lev_le_sub hB')) :=
  T.iso_naturalityAt f g hB hA hB' hA'

theorem tensorHom_id : T.tensorHom (𝟙 A) (𝟙 B) = 𝟙 (T.obj A B) := by
  have hB : 0 + R.gap B ≤ R.gap B := (Nat.zero_add _).le
  have hA : R.gap B + R.gap A ≤ R.gap B + R.gap A := le_rfl
  refine R.map_injective ((R.lt_of_gap_le hB).trans (R.lt_of_gap_le hA))
    (T.lev_obj_le_sub hB hA) (T.lev_obj_le_sub hB hA) ?_
  rw [← cancel_mono (T.iso hB hA).hom, T.iso_naturality _ _ hB hA hB hA]
  simp only [R.map_id, W.wr_id, W.wl_id, Category.id_comp, Category.comp_id]

theorem tensorHom_comp (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    T.tensorHom (f ≫ f') (g ≫ g') = T.tensorHom f g ≫ T.tensorHom f' g' := by
  obtain ⟨b, hb⟩ : ∃ b, b = R.gap B + R.gap B' + R.gap B'' := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = b + (R.gap A + R.gap A' + R.gap A'') := ⟨_, rfl⟩
  have hB : 0 + R.gap B ≤ b := by omega
  have hB' : 0 + R.gap B' ≤ b := by omega
  have hB'' : 0 + R.gap B'' ≤ b := by omega
  have hA : b + R.gap A ≤ c := by omega
  have hA' : b + R.gap A' ≤ c := by omega
  have hA'' : b + R.gap A'' ≤ c := by omega
  refine R.map_injective ((R.lt_of_gap_le hB).trans (R.lt_of_gap_le hA))
    (T.lev_obj_le_sub hB hA) (T.lev_obj_le_sub hB'' hA'') ?_
  rw [← cancel_mono (T.iso hB'' hA'').hom,
    R.map_comp _ _ _ (T.lev_obj_le_sub hB' hA'), Category.assoc, T.iso_naturality _ _ hB' hA',
    T.iso_naturality_assoc f g hB hA hB' hA', T.iso_naturality _ _ hB hA hB'' hA'',
    R.map_comp f f' _ (R.lev_le_sub hA'), R.map_comp g g' _ (R.lev_le_sub hB'), W.wr_comp,
    W.wl_comp, Category.assoc, W.exchange_assoc]

end Closure

end Realisation

end LanglandsSatake.Window
