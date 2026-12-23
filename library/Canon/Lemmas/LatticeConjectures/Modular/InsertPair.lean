import Canon.Lemmas.LatticeConjectures.Modular.Shuffle
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# A pair of points inserted into cups

Two single points inserted one after the other into a word are one interleaving of a word of two
points, so a pair created at the left and inserted into cups gives the cups of the longer word,
with the twist of the pair if its points change places.

## Main results

* `LatticeConjectures.Modular.IsShuffle.unique`
* `LatticeConjectures.Modular.IsShuffle.single_prefix`,
  `LatticeConjectures.Modular.IsShuffle.single_suffix`: a single point inserted further inside.
* `LatticeConjectures.Modular.IsShuffle.single_single`: two points inserted one after the other.
* `LatticeConjectures.Modular.IsCups.insert_singles`: a pair inserted into cups.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace LatticeConjectures.Modular

variable {α : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {obj : α → C}

/-- A word without repetitions has at most one interleaving of two given words. -/
theorem IsShuffle.unique {l r w : List α} {h h' : wordObj obj l ⊗ wordObj obj r ⟶ wordObj obj w}
    (s : IsShuffle obj l r w h) (hw : w.Nodup) (s' : IsShuffle obj l r w h') : h' = h := by
  induction s with
  | nil => cases s'; rfl
  | left x s ih =>
    cases s' with
    | left _ s' => rw [ih (List.nodup_cons.1 hw).2 s']
    | right _ s' =>
      exact absurd ((s.mem_iff x).2 (Or.inr List.mem_cons_self)) (List.nodup_cons.1 hw).1
  | right x s ih =>
    cases s' with
    | left _ s' =>
      exact absurd ((s.mem_iff x).2 (Or.inl List.mem_cons_self)) (List.nodup_cons.1 hw).1
    | right _ s' => rw [ih (List.nodup_cons.1 hw).2 s']

/-- An interleaving with the empty word is that word, and its morphism the unitor. -/
theorem IsShuffle.eq_of_nil {l r w : List α} {h : wordObj obj l ⊗ wordObj obj r ⟶ wordObj obj w}
    (s : IsShuffle obj l r w h) : l = [] →
      ∃ e : r = w, ∀ e' : l = [], (eqToHom (congrArg (wordObj obj) e'.symm) ▷ wordObj obj r) ≫ h =
        (λ_ (wordObj obj r)).hom ≫ eqToHom (congrArg (wordObj obj) e) := by
  induction s with
  | nil => exact fun _ => ⟨rfl, fun _ => by simp; rfl⟩
  | left x _ _ => simp
  | @right x l r w h s ih =>
    intro hl
    subst hl
    obtain ⟨rfl, ih⟩ := ih rfl
    refine ⟨rfl, fun _ => ?_⟩
    have ih := ih rfl
    simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id] at ih ⊢
    rw [ih]
    change (α_ (𝟙_ C) (obj x) (wordObj obj r)).inv ≫ (β_ (𝟙_ C) (obj x)).hom ▷ wordObj obj r ≫
      (α_ (obj x) (𝟙_ C) (wordObj obj r)).hom ≫ obj x ◁ (λ_ (wordObj obj r)).hom = _
    rw [braiding_tensorUnit_left]
    monoidal

/-- A single point inserted behind a prefix passes over the prefix. -/
theorem IsShuffle.single_prefix {k : α} {v v' : List α}
    {h : wordObj obj [k] ⊗ wordObj obj v ⟶ wordObj obj v'} (s : IsShuffle obj [k] v v' h) :
    ∀ P : List α, IsShuffle obj [k] (P ++ v) (P ++ v')
      (wordObj obj [k] ◁ (appendIso obj P v).hom ≫ (α_ _ _ _).inv ≫
        (β_ (wordObj obj [k]) (wordObj obj P)).hom ▷ wordObj obj v ≫ (α_ _ _ _).hom ≫
          wordObj obj P ◁ h ≫ (appendIso obj P v').inv)
  | [] => by
    change IsShuffle obj [k] v v' _
    convert s using 1
    change wordObj obj [k] ◁ (λ_ (wordObj obj v)).inv ≫ (α_ _ _ _).inv ≫
      (β_ (wordObj obj [k]) (𝟙_ C)).hom ▷ wordObj obj v ≫ (α_ _ _ _).hom ≫
        𝟙_ C ◁ h ≫ (λ_ (wordObj obj v')).hom = h
    rw [braiding_tensorUnit_right, leftUnitor_naturality]
    monoidal
  | p :: P => by
    change IsShuffle obj [k] (p :: (P ++ v)) (p :: (P ++ v')) _
    convert (s.single_prefix P).right p using 1
    change wordObj obj [k] ◁ (obj p ◁ (appendIso obj P v).hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫
      (β_ (wordObj obj [k]) (obj p ⊗ wordObj obj P)).hom ▷ wordObj obj v ≫ (α_ _ _ _).hom ≫
        (obj p ⊗ wordObj obj P) ◁ h ≫ (α_ _ _ _).hom ≫ obj p ◁ (appendIso obj P v').inv =
      (α_ (wordObj obj [k]) (obj p) (wordObj obj (P ++ v))).inv ≫
        (β_ (wordObj obj [k]) (obj p)).hom ▷ wordObj obj (P ++ v) ≫ (α_ _ _ _).hom ≫ obj p ◁ _
    rw [BraidedCategory.braiding_tensor_right_hom]
    calc _ = 𝟙 _ ⊗≫ ((wordObj obj [k] ⊗ obj p) ◁ (appendIso obj P v).hom ≫
          (β_ (wordObj obj [k]) (obj p)).hom ▷ (wordObj obj P ⊗ wordObj obj v)) ⊗≫
          obj p ◁ ((β_ (wordObj obj [k]) (wordObj obj P)).hom ▷ wordObj obj v) ⊗≫
            obj p ◁ (wordObj obj P ◁ h ≫ (appendIso obj P v').inv) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal

/-- A word interleaves with the empty word in one way. -/
theorem isShuffle_nil : ∀ S : List α, IsShuffle obj [] S S (λ_ (wordObj obj S)).hom
  | [] => .nil
  | x :: S => by
    convert (isShuffle_nil S).right x using 1
    change (λ_ (obj x ⊗ wordObj obj S)).hom = (α_ (𝟙_ C) (obj x) (wordObj obj S)).inv ≫
      (β_ (𝟙_ C) (obj x)).hom ▷ wordObj obj S ≫ (α_ _ _ _).hom ≫
        obj x ◁ (λ_ (wordObj obj S)).hom
    rw [braiding_tensorUnit_left]
    monoidal

/-- A single point inserted in front of more points. -/
theorem IsShuffle.single_suffix {k : α} {v v' : List α}
    {h : wordObj obj [k] ⊗ wordObj obj v ⟶ wordObj obj v'} (s : IsShuffle obj [k] v v' h)
    (S : List α) : IsShuffle obj [k] (v ++ S) (v' ++ S)
      (wordObj obj [k] ◁ (appendIso obj v S).hom ≫ (α_ _ _ _).inv ≫ h ▷ wordObj obj S ≫
        (appendIso obj v' S).inv) := by
  refine (congrArg (IsShuffle obj [k] (v ++ S) (v' ++ S)) ?_).mp (s.append (isShuffle_nil S))
  change ((obj k ◁ (λ_ (𝟙_ C)).inv ≫ (α_ _ _ _).inv) ⊗ₘ (appendIso obj v S).hom) ≫
    tensorμ (obj k ⊗ 𝟙_ C) (𝟙_ C) (wordObj obj v) (wordObj obj S) ≫
      (h ⊗ₘ (λ_ (wordObj obj S)).hom) ≫ (appendIso obj v' S).inv = _
  simp only [tensorμ, tensorHom_def', braiding_tensorUnit_left]
  monoidal

/-- The morphism that joins two single points to a word of two. -/
def pairWord (a b : α) : wordObj obj [a] ⊗ wordObj obj [b] ⟶ wordObj obj [a, b] :=
  (α_ (obj a) (𝟙_ C) (wordObj obj [b])).hom ≫ obj a ◁ (λ_ (wordObj obj [b])).hom

/-- Two single points inserted one after the other, the later one passing over: one interleaving
of the two, or that of the two exchanged after their crossing. -/
theorem IsShuffle.single_single {y z : α} : ∀ {w w₁ w₂ : List α}
    {h₁ : wordObj obj [y] ⊗ wordObj obj w ⟶ wordObj obj w₁}
    {h₂ : wordObj obj [z] ⊗ wordObj obj w₁ ⟶ wordObj obj w₂},
    IsShuffle obj [y] w w₁ h₁ → IsShuffle obj [z] w₁ w₂ h₂ →
      (∃ h, IsShuffle obj [z, y] w w₂ h ∧
        (α_ _ _ _).hom ≫ wordObj obj [z] ◁ h₁ ≫ h₂ = pairWord z y ▷ wordObj obj w ≫ h) ∨
      ∃ h, IsShuffle obj [y, z] w w₂ h ∧
        (α_ _ _ _).hom ≫ wordObj obj [z] ◁ h₁ ≫ h₂ =
          ((β_ (wordObj obj [z]) (wordObj obj [y])).hom ≫ pairWord y z) ▷ wordObj obj w ≫ h := by
  intro w w₁ w₂
  induction w₂ generalizing w w₁ with
  | nil => intro _ _ _ s₂; cases s₂
  | cons x w₂ ih =>
    intro h₁ h₂ s₁ s₂
    cases s₂ with
    | @left _ l₀ r₀ w₀ h₀ s₂ =>
      obtain ⟨rfl, he⟩ := s₂.eq_of_nil rfl
      have he := he rfl
      simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id] at he
      subst he
      refine Or.inl ⟨_, s₁.left z, ?_⟩
      simp only [pairWord]
      monoidal
    | @right _ l₀ w₁' w₂' h₂' s₂ =>
      cases s₁ with
      | @left _ l₀ r₀ w₀ h₀ s₁ =>
        obtain ⟨rfl, he⟩ := s₁.eq_of_nil rfl
        have he := he rfl
        simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id] at he
        subst he
        refine Or.inr ⟨_, s₂.left y, ?_⟩
        change (α_ _ _ _).hom ≫ wordObj obj [z] ◁ ((α_ (obj y) (𝟙_ C) (wordObj obj w)).hom ≫
          obj y ◁ (λ_ (wordObj obj w)).hom) ≫
            (α_ (wordObj obj [z]) (obj y) (wordObj obj w)).inv ≫
              (β_ (wordObj obj [z]) (obj y)).hom ▷ wordObj obj w ≫ (α_ _ _ _).hom ≫ obj y ◁ h₂' =
          ((β_ (wordObj obj [z]) (obj y ⊗ 𝟙_ C)).hom ≫
            (α_ (obj y) (𝟙_ C) (wordObj obj [z])).hom ≫ obj y ◁ (λ_ (wordObj obj [z])).hom) ▷
              wordObj obj w ≫ (α_ _ _ _).hom ≫ obj y ◁ h₂'
        rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right]
        monoidal
      | @right _ l₀ r₀ w₀ h₀ s₁ =>
        have step : ∀ {W : C} (P : wordObj obj [z] ⊗ wordObj obj [y] ⟶ W)
            (h : W ⊗ wordObj obj r₀ ⟶ wordObj obj w₂),
            (α_ _ _ _).hom ≫ wordObj obj [z] ◁ h₀ ≫ h₂' = P ▷ wordObj obj r₀ ≫ h →
            (α_ (wordObj obj [z]) (wordObj obj [y]) (obj x ⊗ wordObj obj r₀)).hom ≫
              wordObj obj [z] ◁ ((α_ _ _ _).inv ≫
                (β_ (wordObj obj [y]) (obj x)).hom ▷ wordObj obj r₀ ≫ (α_ _ _ _).hom ≫
                  obj x ◁ h₀) ≫
              (α_ _ _ _).inv ≫ (β_ (wordObj obj [z]) (obj x)).hom ▷ wordObj obj w₁' ≫
                (α_ _ _ _).hom ≫ obj x ◁ h₂' =
            P ▷ (obj x ⊗ wordObj obj r₀) ≫ (α_ W (obj x) (wordObj obj r₀)).inv ≫
              (β_ W (obj x)).hom ▷ wordObj obj r₀ ≫ (α_ _ _ _).hom ≫ obj x ◁ h := by
          intro W P h hP
          calc _ = 𝟙 _ ⊗≫ wordObj obj [z] ◁ (β_ (wordObj obj [y]) (obj x)).hom ▷ wordObj obj r₀ ⊗≫
                ((wordObj obj [z] ⊗ obj x) ◁ h₀ ≫
                  (β_ (wordObj obj [z]) (obj x)).hom ▷ wordObj obj w₁') ⊗≫
                  obj x ◁ h₂' ⊗≫ 𝟙 _ := by monoidal
            _ = 𝟙 _ ⊗≫ (β_ (wordObj obj [z] ⊗ wordObj obj [y]) (obj x)).hom ▷ wordObj obj r₀ ⊗≫
                obj x ◁ ((α_ _ _ _).hom ≫ wordObj obj [z] ◁ h₀ ≫ h₂') := by
              rw [whisker_exchange, BraidedCategory.braiding_tensor_left_hom]
              monoidal
            _ = 𝟙 _ ⊗≫ ((β_ (wordObj obj [z] ⊗ wordObj obj [y]) (obj x)).hom ≫
                obj x ◁ P) ▷ wordObj obj r₀ ⊗≫ obj x ◁ h := by
              rw [hP]
              monoidal
            _ = _ := by
              rw [← BraidedCategory.braiding_naturality_left]
              monoidal
        rcases ih s₁ s₂ with ⟨h, s, e⟩ | ⟨h, s, e⟩
        · exact Or.inl ⟨_, s.right x, step _ h e⟩
        · exact Or.inr ⟨_, s.right x, step _ h e⟩

omit [MonoidalCategory C] [BraidedCategory C] in
/-- Points of two in the order of an interleaving. -/
theorem idxOf_lt_of_sublist [DecidableEq α] {a b : α} : ∀ {w : List α}, w.Nodup →
    List.Sublist [a, b] w → w.idxOf a < w.idxOf b
  | [], _, h => by cases h
  | x :: w, hw, h => by
    obtain ⟨hx, hw⟩ := List.nodup_cons.1 hw
    cases h with
    | cons _ h =>
      have hab : a ∈ w ∧ b ∈ w := ⟨h.subset (by simp), h.subset (by simp)⟩
      rw [List.idxOf_cons_ne _ (by rintro rfl; exact hx hab.1),
        List.idxOf_cons_ne _ (by rintro rfl; exact hx hab.2)]
      exact Nat.succ_lt_succ (idxOf_lt_of_sublist hw h)
    | cons_cons _ h =>
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (by
        rintro rfl; exact hx (List.singleton_sublist.1 h))]
      exact Nat.succ_pos _

/-- The words of an interleaving are parts of it in the same order. -/
theorem IsShuffle.sublist {l r w : List α} {h : wordObj obj l ⊗ wordObj obj r ⟶ wordObj obj w}
    (s : IsShuffle obj l r w h) : List.Sublist l w ∧ List.Sublist r w := by
  induction s with
  | nil => exact ⟨List.Sublist.refl _, List.Sublist.refl _⟩
  | left x _ ih => exact ⟨ih.1.cons_cons x, ih.2.cons x⟩
  | right x _ ih => exact ⟨ih.1.cons x, ih.2.cons_cons x⟩

section Pair

variable [Preadditive C] {R : Type*} [Semiring R] [Linear R C] [MonoidalPreadditive C]
  [MonoidalLinear R C] [DecidableEq α] {σ : α → α} {cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a)}

/-- **A pair inserted into cups.** The pair of `z`, created at the left, its second point inserted
first, gives the cups of the longer word, times the scalar of the exchange of the pair if the
second point comes first there. -/
theorem IsCups.insert_singles (hσ : Function.Involutive σ) {z : α} {w w₁ w₂ : List α} {c : R}
    (hc : cup z ≫ (β_ (obj z) (obj (σ z))).hom =
      c • (cup (σ z) ≫ obj (σ z) ◁ eqToHom (congrArg obj (hσ z))))
    {h₁ : wordObj obj [σ z] ⊗ wordObj obj w ⟶ wordObj obj w₁}
    {h₂ : wordObj obj [z] ⊗ wordObj obj w₁ ⟶ wordObj obj w₂}
    (s₁ : IsShuffle obj [σ z] w w₁ h₁) (s₂ : IsShuffle obj [z] w₁ w₂ h₂) (hw : w₂.Nodup)
    {f : 𝟙_ C ⟶ wordObj obj w} {k : 𝟙_ C ⟶ wordObj obj w₂}
    (hf : IsCups σ cup w f) (hk : IsCups σ cup w₂ k) :
    (λ_ (𝟙_ C)).inv ≫ ((cup z ≫ ((ρ_ (obj z)).inv ⊗ₘ (ρ_ (obj (σ z))).inv)) ⊗ₘ f) ≫
        (α_ (wordObj obj [z]) (wordObj obj [σ z]) (wordObj obj w)).hom ≫
          wordObj obj [z] ◁ h₁ ≫ h₂ =
      (if w₂.idxOf (σ z) < w₂.idxOf z then c else 1) • k := by
  have hfw : w.Nodup := ((s₁.sublist).2.trans (s₂.sublist).2).nodup hw
  rcases s₁.single_single s₂ with ⟨h, s, e⟩ | ⟨h, s, e⟩
  · have hlt := idxOf_lt_of_sublist hw s.sublist.1
    rw [e, if_neg (by omega), one_smul,
      ← IsCups.stack_comp_shuffle hσ (s.sublist.1.nodup hw) hfw hw
        (IsCups.arch (l₁ := []) (l₂ := []) z .nil .nil) hf hk s, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, archHom_nil]
    congr 3
    change (cup z ≫ ((ρ_ (obj z)).inv ⊗ₘ (ρ_ (obj (σ z))).inv)) ≫ (α_ (obj z) (𝟙_ C) _).hom ≫
        obj z ◁ (λ_ (obj (σ z) ⊗ 𝟙_ C)).hom =
      𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv ≫ cup z ▷ 𝟙_ C ≫ (α_ _ _ _).hom
    simp only [tensorHom_def]
    monoidal
  · have hlt := idxOf_lt_of_sublist hw s.sublist.1
    have hpair : (cup z ≫ ((ρ_ (obj z)).inv ⊗ₘ (ρ_ (obj (σ z))).inv)) ≫
        (β_ (wordObj obj [z]) (wordObj obj [σ z])).hom ≫ pairWord (σ z) z =
        c • (cup (σ z) ≫ obj (σ z) ◁ eqToHom (congrArg obj (hσ z)) ≫
          obj (σ z) ◁ (ρ_ (obj z)).inv) := by
      change (cup z ≫ ((ρ_ (obj z)).inv ⊗ₘ (ρ_ (obj (σ z))).inv)) ≫
          (β_ (obj z ⊗ 𝟙_ C) (obj (σ z) ⊗ 𝟙_ C)).hom ≫ (α_ (obj (σ z)) (𝟙_ C) _).hom ≫
            obj (σ z) ◁ (λ_ (obj z ⊗ 𝟙_ C)).hom = _
      rw [Category.assoc, BraidedCategory.braiding_naturality_assoc, reassoc_of% hc,
        Linear.smul_comp]
      congr 1
      simp only [tensorHom_def, Category.assoc]
      monoidal
    have hσz : σ (σ z) = z := hσ z
    obtain ⟨g, hg, hge⟩ : ∃ g, IsCups σ cup [σ z, z] g ∧ g = cup (σ z) ≫
        obj (σ z) ◁ eqToHom (congrArg obj (hσ z)) ≫ obj (σ z) ◁ (ρ_ (obj z)).inv := by
      have key : ∀ (t : α) (ht : σ (σ z) = t), ∃ g, IsCups σ cup [σ z, t] g ∧ g = cup (σ z) ≫
          obj (σ z) ◁ eqToHom (congrArg obj ht) ≫ obj (σ z) ◁ (ρ_ (obj t)).inv := by
        rintro t rfl
        refine ⟨_, IsCups.arch (l₁ := []) (l₂ := []) (σ z) .nil .nil, ?_⟩
        change cup (σ z) ≫ obj (σ z) ◁ ((ρ_ (obj (σ (σ z)))).inv ≫ obj (σ (σ z)) ◁ 𝟙 (𝟙_ C) ≫
          (λ_ (obj (σ (σ z)) ⊗ 𝟙_ C)).inv ≫ 𝟙 (𝟙_ C) ▷ (obj (σ (σ z)) ⊗ 𝟙_ C) ≫
            (λ_ (obj (σ (σ z)) ⊗ 𝟙_ C)).hom) = _
        simp
      exact key z (hσ z)
    rw [e, if_pos hlt, ← IsCups.stack_comp_shuffle hσ (s.sublist.1.nodup hw) hfw hw hg hf hk s,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, hpair, hge]
    simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

end Pair

end LatticeConjectures.Modular
