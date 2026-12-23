import Canon.Lemmas.LatticeConjectures.Modular.Matching

/-!
# Interleavings of two words of points

An interleaving of two words gives a morphism between their objects in a braided category, in
which the strands of the left word pass over those of the right one; with the reversed braiding
they pass under. Cups of two words followed by an interleaving are the cups of the union, when the
union has no crossing.

## Main definitions

* `LatticeConjectures.Modular.IsShuffle`: the morphism of an interleaving.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace LatticeConjectures.Modular

variable {α : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- `IsShuffle obj l r w h`: the word `w` interleaves the words `l` and `r`, and `h` is the braid
that carries `l` beside `r` to `w`, the points of `l` passing over. -/
inductive IsShuffle (obj : α → C) :
    (l r w : List α) → (wordObj obj l ⊗ wordObj obj r ⟶ wordObj obj w) → Prop
  | nil : IsShuffle obj [] [] [] (λ_ (𝟙_ C)).hom
  | left (x : α) {l r w : List α} {h : wordObj obj l ⊗ wordObj obj r ⟶ wordObj obj w} :
      IsShuffle obj l r w h → IsShuffle obj (x :: l) r (x :: w) ((α_ _ _ _).hom ≫ obj x ◁ h)
  | right (x : α) {l r w : List α} {h : wordObj obj l ⊗ wordObj obj r ⟶ wordObj obj w} :
      IsShuffle obj l r w h → IsShuffle obj l (x :: r) (x :: w)
        ((α_ (wordObj obj l) (obj x) (wordObj obj r)).inv ≫
          (β_ (wordObj obj l) (obj x)).hom ▷ wordObj obj r ≫ (α_ _ _ _).hom ≫ obj x ◁ h)

/-- A new first point of the left word goes in front of an interleaving of two parts. -/
theorem shuffle_left_step {X L L₁ L₂ R R₁ R₂ W W₁ W₂ : C} (a : L ⟶ L₁ ⊗ L₂) (b : R ⟶ R₁ ⊗ R₂)
    (s₁ : L₁ ⊗ R₁ ⟶ W₁) (s₂ : L₂ ⊗ R₂ ⟶ W₂) (c : W₁ ⊗ W₂ ⟶ W) :
    (α_ X L R).hom ≫ X ◁ ((a ⊗ₘ b) ≫ tensorμ L₁ L₂ R₁ R₂ ≫ (s₁ ⊗ₘ s₂) ≫ c) =
      ((X ◁ a ≫ (α_ X L₁ L₂).inv) ⊗ₘ b) ≫ tensorμ (X ⊗ L₁) L₂ R₁ R₂ ≫
        (((α_ X L₁ R₁).hom ≫ X ◁ s₁) ⊗ₘ s₂) ≫ (α_ X W₁ W₂).hom ≫ X ◁ c := by
  simp only [tensorμ, tensorHom_def]
  monoidal

/-- A new first point of the right word passes under the left one. -/
theorem shuffle_right_step {X L L₁ L₂ R R₁ R₂ W W₁ W₂ : C} (a : L ⟶ L₁ ⊗ L₂) (b : R ⟶ R₁ ⊗ R₂)
    (s₁ : L₁ ⊗ R₁ ⟶ W₁) (s₂ : L₂ ⊗ R₂ ⟶ W₂) (c : W₁ ⊗ W₂ ⟶ W) :
    (α_ L X R).inv ≫ (β_ L X).hom ▷ R ≫ (α_ X L R).hom ≫
        X ◁ ((a ⊗ₘ b) ≫ tensorμ L₁ L₂ R₁ R₂ ≫ (s₁ ⊗ₘ s₂) ≫ c) =
      (a ⊗ₘ (X ◁ b ≫ (α_ X R₁ R₂).inv)) ≫ tensorμ L₁ L₂ (X ⊗ R₁) R₂ ≫
        (((α_ L₁ X R₁).inv ≫ (β_ L₁ X).hom ▷ R₁ ≫ (α_ X L₁ R₁).hom ≫ X ◁ s₁) ⊗ₘ s₂) ≫
          (α_ X W₁ W₂).hom ≫ X ◁ c := by
  simp only [tensorμ, tensorHom_def, BraidedCategory.braiding_tensor_right_hom]
  calc
    _ = 𝟙 _ ⊗≫ ((β_ L X).hom ≫ X ◁ a) ▷ R ⊗≫ X ◁ (L₁ ⊗ L₂) ◁ b ⊗≫
        X ◁ L₁ ◁ (β_ L₂ R₁).hom ▷ R₂ ⊗≫ X ◁ (s₁ ▷ (L₂ ⊗ R₂) ≫ W₁ ◁ s₂) ⊗≫ X ◁ c := by
      monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (X ⊗ R) ⊗≫
        ((β_ (L₁ ⊗ L₂) X).hom ▷ R ≫ (X ⊗ L₁ ⊗ L₂) ◁ b) ⊗≫
        X ◁ L₁ ◁ (β_ L₂ R₁).hom ▷ R₂ ⊗≫ X ◁ (s₁ ▷ (L₂ ⊗ R₂) ≫ W₁ ◁ s₂) ⊗≫ X ◁ c := by
      rw [← BraidedCategory.braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (X ⊗ R) ⊗≫ (L₁ ⊗ L₂ ⊗ X) ◁ b ⊗≫ L₁ ◁ (β_ L₂ X).hom ▷ (R₁ ⊗ R₂) ⊗≫
        ((β_ L₁ X).hom ▷ ((L₂ ⊗ R₁) ⊗ R₂) ≫ (X ⊗ L₁) ◁ (β_ L₂ R₁).hom ▷ R₂) ⊗≫
        X ◁ (s₁ ▷ (L₂ ⊗ R₂) ≫ W₁ ◁ s₂) ⊗≫ X ◁ c := by
      rw [← whisker_exchange, BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

variable {obj : α → C}

/-- Two interleavings side by side. -/
def shuffleJoin {l₁ l₂ r₁ r₂ w₁ w₂ : List α}
    (h₁ : wordObj obj l₁ ⊗ wordObj obj r₁ ⟶ wordObj obj w₁)
    (h₂ : wordObj obj l₂ ⊗ wordObj obj r₂ ⟶ wordObj obj w₂) :
    wordObj obj (l₁ ++ l₂) ⊗ wordObj obj (r₁ ++ r₂) ⟶ wordObj obj (w₁ ++ w₂) :=
  ((appendIso obj l₁ l₂).hom ⊗ₘ (appendIso obj r₁ r₂).hom) ≫
    tensorμ (wordObj obj l₁) (wordObj obj l₂) (wordObj obj r₁) (wordObj obj r₂) ≫
      (h₁ ⊗ₘ h₂) ≫ (appendIso obj w₁ w₂).inv

/-- The empty interleaving beside another one changes nothing. -/
theorem shuffleJoin_nil {l r w : List α}
    (h : wordObj obj l ⊗ wordObj obj r ⟶ wordObj obj w) :
    shuffleJoin (l₁ := []) (r₁ := []) (w₁ := []) (λ_ (𝟙_ C)).hom h = h := by
  change ((λ_ (wordObj obj l)).inv ⊗ₘ (λ_ (wordObj obj r)).inv) ≫
    tensorμ (𝟙_ C) (wordObj obj l) (𝟙_ C) (wordObj obj r) ≫
      ((λ_ (𝟙_ C)).hom ⊗ₘ h) ≫ (λ_ (wordObj obj w)).hom = h
  simp only [tensorμ, tensorHom_def, braiding_tensorUnit_right]
  monoidal

/-- A first left point commutes with joining interleavings. -/
theorem shuffleJoin_left {x : α} {l₁ l₂ r₁ r₂ w₁ w₂ : List α}
    (h₁ : wordObj obj l₁ ⊗ wordObj obj r₁ ⟶ wordObj obj w₁)
    (h₂ : wordObj obj l₂ ⊗ wordObj obj r₂ ⟶ wordObj obj w₂) :
    (α_ _ _ _).hom ≫ obj x ◁ shuffleJoin h₁ h₂ =
      shuffleJoin (l₁ := x :: l₁) (w₁ := x :: w₁) ((α_ _ _ _).hom ≫ obj x ◁ h₁) h₂ :=
  shuffle_left_step (appendIso obj l₁ l₂).hom (appendIso obj r₁ r₂).hom h₁ h₂
    (appendIso obj w₁ w₂).inv

/-- A first right point commutes with joining interleavings. -/
theorem shuffleJoin_right {x : α} {l₁ l₂ r₁ r₂ w₁ w₂ : List α}
    (h₁ : wordObj obj l₁ ⊗ wordObj obj r₁ ⟶ wordObj obj w₁)
    (h₂ : wordObj obj l₂ ⊗ wordObj obj r₂ ⟶ wordObj obj w₂) :
    (α_ (wordObj obj (l₁ ++ l₂)) (obj x) (wordObj obj (r₁ ++ r₂))).inv ≫
        (β_ (wordObj obj (l₁ ++ l₂)) (obj x)).hom ▷ wordObj obj (r₁ ++ r₂) ≫ (α_ _ _ _).hom ≫
          obj x ◁ shuffleJoin h₁ h₂ =
      shuffleJoin (r₁ := x :: r₁) (w₁ := x :: w₁)
        ((α_ (wordObj obj l₁) (obj x) (wordObj obj r₁)).inv ≫
          (β_ (wordObj obj l₁) (obj x)).hom ▷ wordObj obj r₁ ≫ (α_ _ _ _).hom ≫ obj x ◁ h₁) h₂ :=
  shuffle_right_step (appendIso obj l₁ l₂).hom (appendIso obj r₁ r₂).hom h₁ h₂
    (appendIso obj w₁ w₂).inv

/-- Interleavings side by side form an interleaving of the concatenations. -/
theorem IsShuffle.append {l₁ r₁ w₁ : List α}
    {h₁ : wordObj obj l₁ ⊗ wordObj obj r₁ ⟶ wordObj obj w₁} (s₁ : IsShuffle obj l₁ r₁ w₁ h₁)
    {l₂ r₂ w₂ : List α} {h₂ : wordObj obj l₂ ⊗ wordObj obj r₂ ⟶ wordObj obj w₂}
    (s₂ : IsShuffle obj l₂ r₂ w₂ h₂) :
    IsShuffle obj (l₁ ++ l₂) (r₁ ++ r₂) (w₁ ++ w₂) (shuffleJoin h₁ h₂) := by
  induction s₁ with
  | nil => rw [shuffleJoin_nil]; exact s₂
  | left x _ ih => rw [← shuffleJoin_left]; exact ih.left x
  | right x _ ih => rw [← shuffleJoin_right]; exact ih.right x

/-- An interleaving of a concatenation is two interleavings side by side. -/
theorem IsShuffle.split : ∀ {w₁ w₂ l r : List α}
    {h : wordObj obj l ⊗ wordObj obj r ⟶ wordObj obj (w₁ ++ w₂)},
    IsShuffle obj l r (w₁ ++ w₂) h →
      ∀ (Q : ∀ m n, (wordObj obj m ⊗ wordObj obj n ⟶ wordObj obj (w₁ ++ w₂)) → Prop),
        (∀ l₁ r₁ h₁ l₂ r₂ h₂, IsShuffle obj l₁ r₁ w₁ h₁ → IsShuffle obj l₂ r₂ w₂ h₂ →
          Q (l₁ ++ l₂) (r₁ ++ r₂) (shuffleJoin h₁ h₂)) →
        Q l r h := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ l r h hs Q hQ
    have := hQ [] [] _ _ _ _ .nil hs
    rw [shuffleJoin_nil] at this
    exact this
  | cons x w₁ ih =>
    intro w₂ l r h hs Q hQ
    cases hs with
    | left _ hs =>
      refine ih hs (fun m n k => Q (x :: m) n ((α_ _ _ _).hom ≫ obj x ◁ k))
        fun l₁ r₁ h₁ l₂ r₂ h₂ s₁ s₂ => ?_
      have := hQ _ _ _ _ _ _ (s₁.left x) s₂
      rw [← shuffleJoin_left] at this
      exact this
    | right _ hs =>
      refine ih hs (fun m n k => Q m (x :: n) ((α_ (wordObj obj m) (obj x) (wordObj obj n)).inv ≫
          (β_ (wordObj obj m) (obj x)).hom ▷ wordObj obj n ≫ (α_ _ _ _).hom ≫ obj x ◁ k))
        fun l₁ r₁ h₁ l₂ r₂ h₂ s₁ s₂ => ?_
      have := hQ _ _ _ _ _ _ (s₁.right x) s₂
      rw [← shuffleJoin_right] at this
      exact this

/-- An interleaving has the points of the two words. -/
theorem IsShuffle.mem_iff {l r w : List α} {h : wordObj obj l ⊗ wordObj obj r ⟶ wordObj obj w}
    (s : IsShuffle obj l r w h) : ∀ x, x ∈ w ↔ x ∈ l ∨ x ∈ r := by
  induction s with
  | nil => simp
  | left x _ ih => intro y; simp [ih, or_assoc]
  | right x _ ih => intro y; simp [ih, or_left_comm]

/-- Two words that interleave to a word without repetitions have no common point. -/
theorem IsShuffle.disjoint {l r w : List α} {h : wordObj obj l ⊗ wordObj obj r ⟶ wordObj obj w}
    (s : IsShuffle obj l r w h) : w.Nodup → ∀ x ∈ l, x ∉ r := by
  induction s with
  | nil => simp
  | left x s ih =>
    intro hw y hy hr
    obtain ⟨hx, hw⟩ := List.nodup_cons.1 hw
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx ((s.mem_iff _).2 (Or.inr hr))
    · exact ih hw y hy hr
  | right x s ih =>
    intro hw y hy hr
    obtain ⟨hx, hw⟩ := List.nodup_cons.1 hw
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hx ((s.mem_iff _).2 (Or.inl hy))
    · exact ih hw y hy hr

/-- Every selection of points gives an interleaving. -/
theorem exists_isShuffle_filter (p : α → Bool) (w : List α) :
    ∃ h, IsShuffle obj (w.filter p) (w.filter fun x => !p x) w h := by
  induction w with
  | nil => exact ⟨_, .nil⟩
  | cons x w ih =>
    obtain ⟨h, hs⟩ := ih
    cases hp : p x
    · rw [List.filter_cons_of_neg (by simp [hp]), List.filter_cons_of_pos (by simp [hp])]
      exact ⟨_, hs.right x⟩
    · rw [List.filter_cons_of_pos (by simp [hp]), List.filter_cons_of_neg (by simp [hp])]
      exact ⟨_, hs.left x⟩

/-! ### Cups of a union -/

omit [BraidedCategory C] in
/-- A cup beside a morphism from the unit of a word on its right. -/
theorem cup_tensor_right {A B L R : C} (η : 𝟙_ C ⟶ A ⊗ B) (k : B ⟶ L) (g : 𝟙_ C ⟶ R) :
    (λ_ (𝟙_ C)).inv ≫ ((η ≫ A ◁ k) ⊗ₘ g) ≫ (α_ A L R).hom =
      η ≫ A ◁ ((ρ_ B).inv ≫ (k ⊗ₘ g)) := by
  simp only [tensorHom_def]
  monoidal

/-- A cup beside a morphism from the unit that passes over its first point. -/
theorem cup_tensor_left {A B L R : C} (f : 𝟙_ C ⟶ L) (η : 𝟙_ C ⟶ A ⊗ B) (k : B ⟶ R) :
    (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ (η ≫ A ◁ k)) ≫ (α_ L A R).inv ≫ (β_ L A).hom ▷ R ≫
        (α_ A L R).hom =
      η ≫ A ◁ ((λ_ B).inv ≫ (f ⊗ₘ k)) := by
  calc
    _ = η ⊗≫ A ◁ k ⊗≫ (f ▷ A ≫ (β_ L A).hom) ▷ R ⊗≫ 𝟙 _ := by
      simp only [tensorHom_def']; monoidal
    _ = η ⊗≫ A ◁ k ⊗≫ A ◁ f ▷ R ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]; monoidal
    _ = _ := by simp only [tensorHom_def']; monoidal

/-- A morphism from the unit passes over a point without trace. -/
theorem pass_over {B L R : C} (f : 𝟙_ C ⟶ L) (g : 𝟙_ C ⟶ R) :
    (f ⊗ₘ ((ρ_ B).inv ≫ B ◁ g)) ≫ (α_ L B R).inv ≫ (β_ L B).hom ▷ R ≫ (α_ B L R).hom =
      (λ_ B).hom ≫ (ρ_ B).inv ≫ B ◁ ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) := by
  calc
    _ = 𝟙 _ ⊗≫ B ◁ g ⊗≫ (f ▷ B ≫ (β_ L B).hom) ▷ R ⊗≫ 𝟙 _ := by
      simp only [tensorHom_def']; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ g ⊗≫ B ◁ f ▷ R ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]; monoidal
    _ = _ := by simp only [tensorHom_def']; monoidal

/-- Cups of two words followed by interleavings of their parts, an arch in the left word. -/
theorem union_left {A B L L₁ L₂ R R₁ R₂ U V W : C} (η : 𝟙_ C ⟶ A ⊗ B)
    (a : L ≅ L₁ ⊗ (B ⊗ L₂)) (b : R ≅ R₁ ⊗ R₂) (c : W ≅ U ⊗ (B ⊗ V))
    (f₁ : 𝟙_ C ⟶ L₁) (f₂ : 𝟙_ C ⟶ L₂) (g₁ : 𝟙_ C ⟶ R₁) (g₂ : 𝟙_ C ⟶ R₂)
    (s₁ : L₁ ⊗ R₁ ⟶ U) (s₂ : L₂ ⊗ R₂ ⟶ V) :
    (λ_ (𝟙_ C)).inv ≫
        ((η ≫ A ◁ ((λ_ B).inv ≫ (f₁ ⊗ₘ ((ρ_ B).inv ≫ B ◁ f₂)) ≫ a.inv)) ⊗ₘ
          ((λ_ (𝟙_ C)).inv ≫ (g₁ ⊗ₘ g₂) ≫ b.inv)) ≫
        (α_ A L R).hom ≫
        A ◁ ((a.hom ⊗ₘ b.hom) ≫ tensorμ L₁ (B ⊗ L₂) R₁ R₂ ≫
          (s₁ ⊗ₘ ((α_ B L₂ R₂).hom ≫ B ◁ s₂)) ≫ c.inv) =
      η ≫ A ◁ ((λ_ B).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (f₁ ⊗ₘ g₁) ≫ s₁) ⊗ₘ
        ((ρ_ B).inv ≫ B ◁ ((λ_ (𝟙_ C)).inv ≫ (f₂ ⊗ₘ g₂) ≫ s₂))) ≫ c.inv) := by
  rw [reassoc_of% cup_tensor_right, ← whiskerLeft_comp]
  refine congrArg (fun k => η ≫ A ◁ k) ?_
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id, Category.comp_id,
    Category.comp_id, ← tensorHom_comp_tensorHom_assoc, tensorμ_natural_assoc]
  simp only [tensorμ, tensorHom_def, braiding_tensorUnit_right]
  calc
    _ = 𝟙 _ ⊗≫ (f₁ ▷ 𝟙_ C ≫ L₁ ◁ g₁) ▷ B ⊗≫
        ((L₁ ⊗ R₁) ◁ B ◁ ((λ_ (𝟙_ C)).inv ≫ f₂ ▷ 𝟙_ C ≫ L₂ ◁ g₂) ≫ s₁ ▷ (B ⊗ L₂ ⊗ R₂)) ⊗≫
          U ◁ B ◁ s₂ ⊗≫ c.inv := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Cups of two words followed by interleavings of their parts, an arch in the right word. -/
theorem union_right {A B L L₁ L₂ R R₁ R₂ U V W : C} (η : 𝟙_ C ⟶ A ⊗ B)
    (a : L ≅ L₁ ⊗ L₂) (b : R ≅ R₁ ⊗ (B ⊗ R₂)) (c : W ≅ U ⊗ (B ⊗ V))
    (f₁ : 𝟙_ C ⟶ L₁) (f₂ : 𝟙_ C ⟶ L₂) (g₁ : 𝟙_ C ⟶ R₁) (g₂ : 𝟙_ C ⟶ R₂)
    (s₁ : L₁ ⊗ R₁ ⟶ U) (s₂ : L₂ ⊗ R₂ ⟶ V) :
    (λ_ (𝟙_ C)).inv ≫
        (((λ_ (𝟙_ C)).inv ≫ (f₁ ⊗ₘ f₂) ≫ a.inv) ⊗ₘ
          (η ≫ A ◁ ((λ_ B).inv ≫ (g₁ ⊗ₘ ((ρ_ B).inv ≫ B ◁ g₂)) ≫ b.inv))) ≫
        (α_ L A R).inv ≫ (β_ L A).hom ▷ R ≫ (α_ A L R).hom ≫
        A ◁ ((a.hom ⊗ₘ b.hom) ≫ tensorμ L₁ L₂ R₁ (B ⊗ R₂) ≫
          (s₁ ⊗ₘ ((α_ L₂ B R₂).inv ≫ (β_ L₂ B).hom ▷ R₂ ≫ (α_ B L₂ R₂).hom ≫ B ◁ s₂)) ≫
            c.inv) =
      η ≫ A ◁ ((λ_ B).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (f₁ ⊗ₘ g₁) ≫ s₁) ⊗ₘ
        ((ρ_ B).inv ≫ B ◁ ((λ_ (𝟙_ C)).inv ≫ (f₂ ⊗ₘ g₂) ≫ s₂))) ≫ c.inv) := by
  rw [reassoc_of% cup_tensor_left, ← whiskerLeft_comp]
  refine congrArg (fun k => η ≫ A ◁ k) ?_
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id, Category.comp_id,
    Category.comp_id, ← tensorHom_comp_tensorHom_assoc, tensorμ_natural_assoc]
  simp only [tensorμ, braiding_tensorUnit_right]
  calc
    _ = 𝟙 _ ⊗≫ (f₁ ⊗ₘ g₁) ▷ (𝟙_ C ⊗ B) ⊗≫
        ((L₁ ⊗ R₁) ◁ (f₂ ⊗ₘ ((ρ_ B).inv ≫ B ◁ g₂)) ≫ s₁ ▷ (L₂ ⊗ B ⊗ R₂)) ⊗≫
          U ◁ ((α_ L₂ B R₂).inv ≫ (β_ L₂ B).hom ▷ R₂ ≫ (α_ B L₂ R₂).hom ≫ B ◁ s₂) ⊗≫ c.inv := by
      simp only [tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (f₁ ⊗ₘ g₁) ▷ (𝟙_ C ⊗ B) ⊗≫ s₁ ▷ (𝟙_ C ⊗ B) ⊗≫
          U ◁ (((f₂ ⊗ₘ ((ρ_ B).inv ≫ B ◁ g₂)) ≫ (α_ L₂ B R₂).inv ≫ (β_ L₂ B).hom ▷ R₂ ≫
            (α_ B L₂ R₂).hom) ≫ B ◁ s₂) ⊗≫ c.inv := by
      rw [whisker_exchange]; simp only [tensorHom_def]; monoidal
    _ = _ := by
      rw [pass_over]; simp only [tensorHom_def]; monoidal

variable {σ : α → α} {cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a)}

/-- **Stack and shuffle.** When an interleaving of two words that the matching preserves has no
crossing, its cups are the cups of the two words, side by side, followed by the interleaving. -/
theorem IsCups.exists_stack (hσ : Function.Involutive σ) {w : List α} {k : 𝟙_ C ⟶ wordObj obj w}
    (hk : IsCups σ cup w k) :
    w.Nodup → ∀ {l r : List α} {h : wordObj obj l ⊗ wordObj obj r ⟶ wordObj obj w},
      IsShuffle obj l r w h → (∀ x ∈ l, σ x ∈ l) → (∀ x ∈ r, σ x ∈ r) →
      ∃ f g, IsCups σ cup l f ∧ IsCups σ cup r g ∧ (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ h = k := by
  induction hk with
  | nil =>
    intro _ l r h s _ _
    cases s
    refine ⟨_, _, .nil, .nil, ?_⟩
    change (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C)
    monoidal
  | @arch a u v k₁ k₂ hk₁ hk₂ ih₁ ih₂ =>
    intro hw l r h s hl hr
    obtain ⟨ha, huv⟩ := List.nodup_cons.1 hw
    obtain ⟨hu, hbv, hdisj⟩ := List.nodup_append.1 huv
    obtain ⟨hb, hv⟩ := List.nodup_cons.1 hbv
    have hsd := s.disjoint hw
    have hclosed : ∀ {l' r' u' : List α}
        {h' : wordObj obj l' ⊗ wordObj obj r' ⟶ wordObj obj u'},
        IsShuffle obj l' r' u' h' → (∀ x ∈ u', σ x ∈ u') → (∀ x ∈ l', x ∈ l) →
        (∀ x ∈ r', x ∈ r) → (∀ x ∈ l', σ x ∈ l') ∧ ∀ x ∈ r', σ x ∈ r' :=
      fun {l' r' _ _} s' hu' hl' hr' =>
      ⟨fun x hx => ((s'.mem_iff _).1 (hu' x ((s'.mem_iff x).2 (Or.inl hx)))).resolve_right
          fun h' => hsd _ (hl x (hl' x hx)) (hr' _ h'),
        fun x hx => ((s'.mem_iff _).1 (hu' x ((s'.mem_iff x).2 (Or.inr hx)))).resolve_left
          fun h' => hsd _ (hl' _ h') (hr x (hr' x hx))⟩
    cases s with
    | left _ s =>
      refine s.split (fun m n K => (∀ x ∈ a :: m, σ x ∈ a :: m) → (∀ x ∈ n, σ x ∈ n) →
          (∀ x ∈ a :: m, x ∉ n) →
          (∀ x, x ∈ a :: m ↔ x ∈ a :: _) → (∀ x, x ∈ n ↔ x ∈ r) →
          ∃ f g, IsCups σ cup (a :: m) f ∧ IsCups σ cup n g ∧
            (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ (α_ _ _ _).hom ≫ obj a ◁ K = archHom σ cup a k₁ k₂)
        (fun l₁ r₁ h₁ l₂ r₂ h₂ s₁ s₂ hm hn hd hml hnr => ?_) hl hr hsd (fun x => Iff.rfl)
        (fun x => Iff.rfl)
      cases s₂ with
      | right _ s₂ =>
        exact absurd (List.mem_append_right r₁ List.mem_cons_self)
          (hd _ (hm a List.mem_cons_self))
      | @left _ l₂ r₂ _ h₂ s₂ =>
        obtain ⟨c₁, c₂⟩ := hclosed s₁ (hk₁.mem_partner hσ)
          (fun x hx => (hml x).1 (by simp [hx])) (fun x hx => (hnr x).1 (by simp [hx]))
        obtain ⟨c₃, c₄⟩ := hclosed s₂ (hk₂.mem_partner hσ)
          (fun x hx => (hml x).1 (by simp [hx])) (fun x hx => (hnr x).1 (by simp [hx]))
        obtain ⟨f₁, g₁, hf₁, hg₁, rfl⟩ := ih₁ hu s₁ c₁ c₂
        obtain ⟨f₂, g₂, hf₂, hg₂, rfl⟩ := ih₂ hv s₂ c₃ c₄
        refine ⟨_, _, IsCups.arch a hf₁ hf₂, hg₁.join hg₂, ?_⟩
        rw [archHom_eq, archHom_eq, join_eq]
        exact union_left (cup a) (appendIso obj l₁ (σ a :: l₂)) (appendIso obj r₁ r₂)
          (appendIso obj u (σ a :: v)) f₁ f₂ g₁ g₂ h₁ h₂
    | right _ s =>
      refine s.split (fun m n K => (∀ x ∈ m, σ x ∈ m) → (∀ x ∈ a :: n, σ x ∈ a :: n) →
          (∀ x ∈ m, x ∉ a :: n) →
          (∀ x, x ∈ m ↔ x ∈ l) → (∀ x, x ∈ a :: n ↔ x ∈ a :: _) →
          ∃ f g, IsCups σ cup m f ∧ IsCups σ cup (a :: n) g ∧
            (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ (α_ (wordObj obj m) (obj a) (wordObj obj n)).inv ≫
              (β_ (wordObj obj m) (obj a)).hom ▷ wordObj obj n ≫ (α_ _ _ _).hom ≫ obj a ◁ K =
                archHom σ cup a k₁ k₂)
        (fun l₁ r₁ h₁ l₂ r₂ h₂ s₁ s₂ hm hn hd hml hnr => ?_) hl hr hsd (fun x => Iff.rfl)
        (fun x => Iff.rfl)
      cases s₂ with
      | left _ s₂ =>
        exact absurd (hn a List.mem_cons_self)
          (hd _ (List.mem_append_right l₁ List.mem_cons_self))
      | @right _ l₂ r₂ _ h₂ s₂ =>
        obtain ⟨c₁, c₂⟩ := hclosed s₁ (hk₁.mem_partner hσ)
          (fun x hx => (hml x).1 (by simp [hx])) (fun x hx => (hnr x).1 (by simp [hx]))
        obtain ⟨c₃, c₄⟩ := hclosed s₂ (hk₂.mem_partner hσ)
          (fun x hx => (hml x).1 (by simp [hx])) (fun x hx => (hnr x).1 (by simp [hx]))
        obtain ⟨f₁, g₁, hf₁, hg₁, rfl⟩ := ih₁ hu s₁ c₁ c₂
        obtain ⟨f₂, g₂, hf₂, hg₂, rfl⟩ := ih₂ hv s₂ c₃ c₄
        refine ⟨_, _, hf₁.join hf₂, IsCups.arch a hg₁ hg₂, ?_⟩
        rw [archHom_eq, archHom_eq, join_eq]
        exact union_right (cup a) (appendIso obj l₁ l₂) (appendIso obj r₁ (σ a :: r₂))
          (appendIso obj u (σ a :: v)) f₁ f₂ g₁ g₂ h₁ h₂

/-- **Stack and shuffle**, for given cups of the two words. -/
theorem IsCups.stack_comp_shuffle (hσ : Function.Involutive σ) {l r w : List α}
    {f : 𝟙_ C ⟶ wordObj obj l} {g : 𝟙_ C ⟶ wordObj obj r} {k : 𝟙_ C ⟶ wordObj obj w}
    {h : wordObj obj l ⊗ wordObj obj r ⟶ wordObj obj w} (hl : l.Nodup) (hr : r.Nodup)
    (hw : w.Nodup) (hf : IsCups σ cup l f) (hg : IsCups σ cup r g) (hk : IsCups σ cup w k)
    (hs : IsShuffle obj l r w h) : (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ h = k := by
  obtain ⟨f', g', hf', hg', rfl⟩ :=
    hk.exists_stack hσ hw hs (hf.mem_partner hσ) (hg.mem_partner hσ)
  rw [IsCups.unique hl hf hf', IsCups.unique hr hg hg']

end LatticeConjectures.Modular
