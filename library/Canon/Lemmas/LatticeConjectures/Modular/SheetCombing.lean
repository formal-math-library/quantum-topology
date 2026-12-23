import Canon.Lemmas.LatticeConjectures.Modular.Combing

/-!
# Merging combed words of two sheets

A word in two sheets is read as the bottom word followed by the top one; a point of the top sheet
passes over, one of the bottom sheet under. Two combed words of two sheets, the later one on the
left, merged by the tensorator and an interleaving in each sheet, are the combing of all their
points into the merged word.

## Main results

* `LatticeConjectures.Modular.IsShuffle.exists_insertion`: a point inserted before interleaving
  may be inserted after it.
* `LatticeConjectures.Modular.IsCombing.merge`: the merge is a combing.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open Autonomous (crossMap crossMap_tensor_right crossMap_unit_right)

universe w v u

namespace LatticeConjectures.Modular

variable {α : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {obj : α → C}

/-- An insertion in the first of two words. -/
def insertLeft {x : α} {P P' : List α} (i : wordObj obj (x :: P) ⟶ wordObj obj P') (Q : List α) :
    wordObj obj (x :: (P ++ Q)) ⟶ wordObj obj (P' ++ Q) :=
  obj x ◁ (appendIso obj P Q).hom ≫ (α_ _ _ _).inv ≫ i ▷ wordObj obj Q ≫ (appendIso obj P' Q).inv

/-- An insertion in the second of two words: the point passes the whole first one. -/
def insertRight (o : Bool) {x : α} (P : List α) {Q Q' : List α}
    (i : wordObj obj (x :: Q) ⟶ wordObj obj Q') :
    wordObj obj (x :: (P ++ Q)) ⟶ wordObj obj (P ++ Q') :=
  obj x ◁ (appendIso obj P Q).hom ≫ (α_ _ _ _).inv ≫
    crossMap o (obj x) (wordObj obj P) ▷ wordObj obj Q ≫ (α_ _ _ _).hom ≫ wordObj obj P ◁ i ≫
      (appendIso obj P Q').inv

/-- Passing a first point, then inserting in the first word. -/
theorem insertLeft_cons (o : Bool) {x a : α} {P P' : List α}
    (i : wordObj obj (x :: P) ⟶ wordObj obj P') (Q : List α) :
    insertLeft (P := a :: P) (P' := a :: P') (swapFront obj o x a P ≫ obj a ◁ i) Q =
      swapFront obj o x a (P ++ Q) ≫ obj a ◁ insertLeft i Q := by
  simp only [insertLeft, swapFront, appendIso_cons_hom, appendIso_cons_inv,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc]
  monoidal

omit [BraidedCategory C] in
/-- Inserting at the front of the first word. -/
theorem insertLeft_id (x : α) (P Q : List α) :
    insertLeft (P := P) (P' := x :: P) (𝟙 (wordObj obj (x :: P))) Q = 𝟙 _ := by
  simp only [insertLeft, appendIso_cons_inv]
  erw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id]
  rfl

/-- Passing a first point, then inserting in the second word. -/
theorem insertRight_cons (o : Bool) {x a : α} (P : List α) {Q Q' : List α}
    (i : wordObj obj (x :: Q) ⟶ wordObj obj Q') :
    insertRight o (a :: P) i = swapFront obj o x a (P ++ Q) ≫ obj a ◁ insertRight o P i := by
  simp only [insertRight, swapFront, appendIso_cons_hom, appendIso_cons_inv,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc]
  erw [crossMap_tensor_right]
  monoidal

/-- Inserting after the empty word. -/
theorem insertRight_nil (o : Bool) {x : α} {Q Q' : List α}
    (i : wordObj obj (x :: Q) ⟶ wordObj obj Q') : insertRight o [] i = i := by
  simp only [insertRight, appendIso_nil_hom, appendIso_nil_inv]
  erw [crossMap_unit_right]
  calc _ = 𝟙 _ ≫ i := by monoidal
    _ = i := Category.id_comp i

/-- An insertion in the first word is an insertion. -/
theorem IsInsertion.left {o : Bool} {x : α} {P P' : List α}
    {i : wordObj obj (x :: P) ⟶ wordObj obj P'} (h : IsInsertion obj o x P P' i) (Q : List α) :
    IsInsertion obj o x (P ++ Q) (P' ++ Q) (insertLeft i Q) := by
  induction h with
  | head P => rw [insertLeft_id]; exact .head _
  | cons a _ ih => rw [insertLeft_cons]; exact ih.cons a

/-- An insertion in the second word is an insertion. -/
theorem IsInsertion.right {o : Bool} {x : α} : ∀ (P : List α) {Q Q' : List α}
    {i : wordObj obj (x :: Q) ⟶ wordObj obj Q'}, IsInsertion obj o x Q Q' i →
    IsInsertion obj o x (P ++ Q) (P ++ Q') (insertRight o P i)
  | [], _, _, _, h => by rw [insertRight_nil]; exact h
  | a :: P, _, _, _, h => by rw [insertRight_cons]; exact (right P h).cons a

/-- An insertion into two words is one into the first or one into the second. -/
theorem IsInsertion.append_cases {o : Bool} {x : α} : ∀ {P Q w : List α}
    {g : wordObj obj (x :: w) ⟶ wordObj obj (P ++ Q)}, IsInsertion obj o x w (P ++ Q) g →
    (∃ (P₀ : List α) (i : wordObj obj (x :: P₀) ⟶ wordObj obj P) (e : P₀ ++ Q = w),
      IsInsertion obj o x P₀ P i ∧ g = eqToHom (by rw [e]) ≫ insertLeft i Q) ∨
    ∃ (Q₀ : List α) (i : wordObj obj (x :: Q₀) ⟶ wordObj obj Q) (e : P ++ Q₀ = w),
      IsInsertion obj o x Q₀ Q i ∧ g = eqToHom (by rw [e]) ≫ insertRight o P i
  | [], Q, w, g, h => Or.inr ⟨w, g, rfl, h, by
      rw [insertRight_nil, eqToHom_refl]; exact (Category.id_comp g).symm⟩
  | a :: P, Q, w, g, h => by
    cases h with
    | head => exact Or.inl ⟨P, _, rfl, .head _, by
        rw [insertLeft_id, eqToHom_refl]; exact (Category.id_comp _).symm⟩
    | cons _ h =>
      rcases append_cases h with ⟨P₀, i, e, hi, rfl⟩ | ⟨Q₀, i, e, hi, rfl⟩
      · subst e
        refine Or.inl ⟨a :: P₀, _, rfl, hi.cons a, ?_⟩
        rw [insertLeft_cons, eqToHom_refl, eqToHom_refl, Category.id_comp]
        exact (Category.id_comp _).symm
      · subst e
        refine Or.inr ⟨Q₀, i, rfl, hi, ?_⟩
        rw [insertRight_cons, eqToHom_refl, eqToHom_refl, Category.id_comp]
        exact (Category.id_comp _).symm

omit [BraidedCategory C] in
/-- An insertion under a first left point. -/
theorem insert_left_step {X A L L₀ R W W₀ : C} (c : X ⊗ A ⟶ A ⊗ X) {i : X ⊗ L₀ ⟶ L}
    {h : L ⊗ R ⟶ W} {h₀ : L₀ ⊗ R ⟶ W₀} {j : X ⊗ W₀ ⟶ W}
    (e : i ▷ R ≫ h = (α_ X L₀ R).hom ≫ X ◁ h₀ ≫ j) :
    (((α_ X A L₀).inv ≫ c ▷ L₀ ≫ (α_ A X L₀).hom) ≫ A ◁ i) ▷ R ≫ (α_ A L R).hom ≫ A ◁ h =
      (α_ X (A ⊗ L₀) R).hom ≫ X ◁ ((α_ A L₀ R).hom ≫ A ◁ h₀) ≫
        ((α_ X A W₀).inv ≫ c ▷ W₀ ≫ (α_ A X W₀).hom) ≫ A ◁ j := by
  calc _ = ((α_ X A L₀).inv ▷ R) ⊗≫ c ▷ (L₀ ⊗ R) ⊗≫ A ◁ (i ▷ R ≫ h) := by monoidal
    _ = 𝟙 _ ⊗≫ (c ▷ (L₀ ⊗ R) ≫ (A ⊗ X) ◁ h₀) ⊗≫ A ◁ j := by rw [e]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- An insertion under a first right point. -/
theorem insert_right_step {X A L L₀ R W W₀ : C} {i : X ⊗ L₀ ⟶ L}
    {h : L ⊗ R ⟶ W} {h₀ : L₀ ⊗ R ⟶ W₀} {j : X ⊗ W₀ ⟶ W}
    (e : i ▷ R ≫ h = (α_ X L₀ R).hom ≫ X ◁ h₀ ≫ j) :
    i ▷ (A ⊗ R) ≫ (α_ L A R).inv ≫ (β_ L A).hom ▷ R ≫ (α_ A L R).hom ≫ A ◁ h =
      (α_ X L₀ (A ⊗ R)).hom ≫
        X ◁ ((α_ L₀ A R).inv ≫ (β_ L₀ A).hom ▷ R ≫ (α_ A L₀ R).hom ≫ A ◁ h₀) ≫
        ((α_ X A W₀).inv ≫ (β_ X A).hom ▷ W₀ ≫ (α_ A X W₀).hom) ≫ A ◁ j := by
  calc _ = 𝟙 _ ⊗≫ (i ▷ A ≫ (β_ L A).hom) ▷ R ⊗≫ A ◁ h := by monoidal
    _ = 𝟙 _ ⊗≫ (β_ (X ⊗ L₀) A).hom ▷ R ⊗≫ A ◁ (i ▷ R ≫ h) := by
      rw [BraidedCategory.braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (β_ L₀ A).hom ▷ R ⊗≫
        ((β_ X A).hom ▷ (L₀ ⊗ R) ≫ (A ⊗ X) ◁ h₀) ⊗≫ A ◁ j := by
      rw [e, BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- **Inserting and interleaving.** A point inserted in the left word, over, may be inserted in
the interleaved word instead. -/
theorem IsShuffle.exists_insertion {l r w : List α}
    {h : wordObj obj l ⊗ wordObj obj r ⟶ wordObj obj w} (s : IsShuffle obj l r w h) :
    ∀ {x : α} {l₀ : List α} {i : wordObj obj (x :: l₀) ⟶ wordObj obj l},
      IsInsertion obj true x l₀ l i →
      ∃ (w₀ : List α) (h₀ : wordObj obj l₀ ⊗ wordObj obj r ⟶ wordObj obj w₀)
        (j : wordObj obj (x :: w₀) ⟶ wordObj obj w),
        IsShuffle obj l₀ r w₀ h₀ ∧ IsInsertion obj true x w₀ w j ∧
          i ▷ wordObj obj r ≫ h = (α_ _ _ _).hom ≫ obj x ◁ h₀ ≫ j := by
  induction s with
  | nil => intro x l₀ i hi; cases hi
  | @left a l r w h s ih =>
    intro x l₀ i hi
    cases hi with
    | head =>
      refine ⟨w, h, _, s, .head _, ?_⟩
      erw [id_whiskerRight, Category.id_comp, Category.comp_id]
    | @cons _ l₁ _ i hi =>
      obtain ⟨w₀, h₀, j, hs, hj, e⟩ := ih hi
      exact ⟨_, _, _, hs.left a, hj.cons a, insert_left_step (crossMap true (obj x) (obj a)) e⟩
  | @right a l r w h s ih =>
    intro x l₀ i hi
    obtain ⟨w₀, h₀, j, hs, hj, e⟩ := ih hi
    exact ⟨_, _, _, hs.right a, hj.cons a, insert_right_step e⟩

/-- Under in one braiding is over in the reversed one. -/
theorem isInsertion_reverseBraiding_iff {x : α} {w w' : List α}
    {g : wordObj obj (x :: w) ⟶ wordObj obj w'} :
    @IsInsertion α C _ _ (reverseBraiding C) obj true x w w' g ↔
      IsInsertion obj false x w w' g := by
  constructor <;> intro h
  · induction h with
    | head => exact .head _
    | cons a _ ih => exact ih.cons a
  · induction h with
    | head => exact @IsInsertion.head α C _ _ (reverseBraiding C) obj true x _
    | cons a _ ih => exact @IsInsertion.cons α C _ _ (reverseBraiding C) obj true x a _ _ _ ih

/-- An interleaving with the empty word. -/
theorem IsShuffle.of_nil_left {l r w : List α}
    {h : wordObj obj l ⊗ wordObj obj r ⟶ wordObj obj w} (s : IsShuffle obj l r w h) :
    l = [] → w = r ∧ h ≍ (λ_ (wordObj obj r)).hom := by
  induction s with
  | nil => exact fun _ => ⟨rfl, HEq.rfl⟩
  | left => exact fun e => absurd e (List.cons_ne_nil _ _)
  | @right x l r w h _ ih =>
    intro e
    obtain ⟨rfl, e'⟩ := ih e
    subst e
    cases e'
    refine ⟨rfl, heq_of_eq ?_⟩
    change (α_ (𝟙_ C) (obj x) (wordObj obj w)).inv ≫ (β_ (𝟙_ C) (obj x)).hom ▷ _ ≫
      (α_ _ _ _).hom ≫ obj x ◁ (λ_ (wordObj obj w)).hom = (λ_ (obj x ⊗ wordObj obj w)).hom
    rw [braiding_tensorUnit_left]
    monoidal

/-- A new first point of the first sheet. -/
theorem merge_left_step {X L P T R Rb Rt S S₀ Wb Wt : C} (a : L ⟶ P ⊗ T) (b : R ⟶ Rb ⊗ Rt)
    {i : X ⊗ P ⟶ S} {hb : S ⊗ Rb ⟶ Wb} {ht : T ⊗ Rt ⟶ Wt} {h₀ : P ⊗ Rb ⟶ S₀}
    {j : X ⊗ S₀ ⟶ Wb} (e : i ▷ Rb ≫ hb = (α_ X P Rb).hom ≫ X ◁ h₀ ≫ j) :
    ((X ◁ a ≫ (α_ X P T).inv ≫ i ▷ T) ⊗ₘ b) ≫ tensorμ S T Rb Rt ≫ (hb ⊗ₘ ht) =
      (α_ X L R).hom ≫ X ◁ ((a ⊗ₘ b) ≫ tensorμ P T Rb Rt ≫ (h₀ ⊗ₘ ht)) ≫
        (α_ X S₀ Wt).inv ≫ j ▷ Wt := by
  have h := shuffle_left_step (X := X) a b h₀ ht (𝟙 (S₀ ⊗ Wt))
  simp only [whiskerLeft_id, Category.comp_id] at h
  calc _ = ((X ◁ a ≫ (α_ X P T).inv) ⊗ₘ b) ≫ ((i ⊗ₘ 𝟙 T) ⊗ₘ (𝟙 Rb ⊗ₘ 𝟙 Rt)) ≫
        tensorμ S T Rb Rt ≫ (hb ⊗ₘ ht) := by
        rw [id_tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc, Category.comp_id,
          tensorHom_id]
    _ = ((X ◁ a ≫ (α_ X P T).inv) ⊗ₘ b) ≫ tensorμ (X ⊗ P) T Rb Rt ≫
        (((α_ X P Rb).hom ≫ X ◁ h₀) ⊗ₘ ht) ≫ j ▷ Wt := by
      rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom, id_tensorHom_id, Category.id_comp,
        tensorHom_id, e, ← tensorHom_id j, tensorHom_comp_tensorHom, Category.assoc,
        Category.comp_id]
    _ = _ := by rw [reassoc_of% h]; simp

/-- A new first point of the second sheet passes over the first sheet. -/
theorem merge_right_step {X L P T R Rb Rt S S₀ Wb Wt : C} (a : L ⟶ P ⊗ T) (b : R ⟶ Rb ⊗ Rt)
    {i : X ⊗ T ⟶ S} {hb : P ⊗ Rb ⟶ Wb} {ht : S ⊗ Rt ⟶ Wt} {h₀ : T ⊗ Rt ⟶ S₀}
    {j : X ⊗ S₀ ⟶ Wt} (e : i ▷ Rt ≫ ht = (α_ X T Rt).hom ≫ X ◁ h₀ ≫ j) :
    ((X ◁ a ≫ (α_ X P T).inv ≫ (β_ X P).hom ▷ T ≫ (α_ P X T).hom ≫ P ◁ i) ⊗ₘ b) ≫
        tensorμ P S Rb Rt ≫ (hb ⊗ₘ ht) =
      (α_ X L R).hom ≫ X ◁ ((a ⊗ₘ b) ≫ tensorμ P T Rb Rt ≫ (hb ⊗ₘ h₀)) ≫
        (α_ X Wb S₀).inv ≫ (β_ X Wb).hom ▷ S₀ ≫ (α_ Wb X S₀).hom ≫ Wb ◁ j := by
  symm
  calc _ = ((X ◁ a) ⊗ₘ b) ⊗≫ X ◁ P ◁ (β_ T Rb).hom ▷ Rt ⊗≫ X ◁ hb ▷ (T ⊗ Rt) ⊗≫
        ((X ⊗ Wb) ◁ h₀ ≫ (β_ X Wb).hom ▷ S₀) ⊗≫ Wb ◁ j := by
        simp only [tensorμ, tensorHom_def]; monoidal
    _ = ((X ◁ a) ⊗ₘ b) ⊗≫ X ◁ P ◁ (β_ T Rb).hom ▷ Rt ⊗≫
        (X ◁ hb ≫ (β_ X Wb).hom) ▷ (T ⊗ Rt) ⊗≫ Wb ◁ ((α_ X T Rt).hom ≫ X ◁ h₀ ≫ j) := by
      rw [whisker_exchange]; monoidal
    _ = ((X ◁ a) ⊗ₘ b) ⊗≫ X ◁ P ◁ (β_ T Rb).hom ▷ Rt ⊗≫ (β_ X (P ⊗ Rb)).hom ▷ (T ⊗ Rt) ⊗≫
        (hb ▷ ((X ⊗ T) ⊗ Rt) ≫ Wb ◁ (i ▷ Rt)) ⊗≫ Wb ◁ ht := by
      rw [BraidedCategory.braiding_naturality_right, ← e]; monoidal
    _ = ((X ◁ a) ⊗ₘ b) ⊗≫ ((X ⊗ P) ◁ (β_ T Rb).hom ≫ (β_ X P).hom ▷ (Rb ⊗ T)) ▷ Rt ⊗≫
        P ◁ (β_ X Rb).hom ▷ (T ⊗ Rt) ⊗≫ (P ⊗ Rb) ◁ i ▷ Rt ⊗≫ hb ▷ (S ⊗ Rt) ⊗≫ Wb ◁ ht := by
      rw [← whisker_exchange hb, BraidedCategory.braiding_tensor_right_hom]; monoidal
    _ = ((X ◁ a) ⊗ₘ b) ⊗≫ (β_ X P).hom ▷ (T ⊗ Rb ⊗ Rt) ⊗≫
        P ◁ ((β_ (X ⊗ T) Rb).hom ≫ Rb ◁ i) ▷ Rt ⊗≫ hb ▷ (S ⊗ Rt) ⊗≫ Wb ◁ ht := by
      rw [whisker_exchange, BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = (X ◁ a) ▷ R ⊗≫ (((X ⊗ P) ⊗ T) ◁ b ≫
          ((β_ X P).hom ▷ T ⊗≫ P ◁ i) ▷ (Rb ⊗ Rt)) ⊗≫
        P ◁ (β_ S Rb).hom ▷ Rt ⊗≫ hb ▷ (S ⊗ Rt) ⊗≫ Wb ◁ ht := by
      rw [← BraidedCategory.braiding_naturality_left, tensorHom_def]; monoidal
    _ = _ := by
      rw [whisker_exchange]; simp only [tensorμ, tensorHom_def]; monoidal

/-- The objects of two sheets of two combed words merged. -/
def mergeCombed {l r lb lt rb rt wb wt : List α} (f : wordObj obj l ⟶ wordObj obj (lb ++ lt))
    (g : wordObj obj r ⟶ wordObj obj (rb ++ rt))
    (hb : wordObj obj lb ⊗ wordObj obj rb ⟶ wordObj obj wb)
    (ht : wordObj obj lt ⊗ wordObj obj rt ⟶ wordObj obj wt) :
    wordObj obj (l ++ r) ⟶ wordObj obj (wb ++ wt) :=
  (appendIso obj l r).hom ≫
    ((f ≫ (appendIso obj lb lt).hom) ⊗ₘ (g ≫ (appendIso obj rb rt).hom)) ≫
      tensorμ (wordObj obj lb) (wordObj obj lt) (wordObj obj rb) (wordObj obj rt) ≫
        (hb ⊗ₘ ht) ≫ (appendIso obj wb wt).inv

variable {over : α → Bool}

/-- **Merging two combed words is combing all points.** The points of the left word are the later
ones. -/
theorem IsCombing.merge {l lw : List α} {f : wordObj obj l ⟶ wordObj obj lw}
    (hf : IsCombing obj over l lw f) {r rb rt : List α}
    {g : wordObj obj r ⟶ wordObj obj (rb ++ rt)} (hg : IsCombing obj over r (rb ++ rt) g) :
    ∀ {lb lt : List α} (e : lw = lb ++ lt) {wb wt : List α}
      {hb : wordObj obj lb ⊗ wordObj obj rb ⟶ wordObj obj wb}
      {ht : wordObj obj lt ⊗ wordObj obj rt ⟶ wordObj obj wt},
      (∀ x ∈ lb, over x = false) → (∀ x ∈ lt, over x = true) →
      @IsShuffle α C _ _ (reverseBraiding C) obj lb rb wb hb → IsShuffle obj lt rt wt ht →
      IsCombing obj over (l ++ r) (wb ++ wt)
        (mergeCombed (f ≫ eqToHom (by rw [e])) g hb ht) := by
  induction hf with
  | nil =>
    intro lb lt e wb wt hb ht _ _ sb st
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm
    obtain ⟨rfl, e₁⟩ := @IsShuffle.of_nil_left α C _ _ (reverseBraiding C) obj _ _ _ _ sb rfl
    obtain ⟨rfl, e₂⟩ := st.of_nil_left rfl
    cases e₁
    cases e₂
    have h : mergeCombed (l := []) (lb := []) (lt := []) (wb := wb) (wt := wt)
        (𝟙 (wordObj obj []) ≫ eqToHom rfl) g (λ_ (wordObj obj wb)).hom
        (λ_ (wordObj obj wt)).hom = g := by
      simp only [mergeCombed, appendIso_nil_hom, eqToHom_refl, Category.comp_id]
      change (λ_ (wordObj obj r)).inv ≫
        ((𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv) ⊗ₘ (g ≫ (appendIso obj wb wt).hom)) ≫
          tensorμ (𝟙_ C) (𝟙_ C) (wordObj obj wb) (wordObj obj wt) ≫
            ((λ_ (wordObj obj wb)).hom ⊗ₘ (λ_ (wordObj obj wt)).hom) ≫
              (appendIso obj wb wt).inv = g
      simp only [tensorμ, tensorHom_def, braiding_tensorUnit_left]
      calc _ = g ≫ (appendIso obj wb wt).hom ≫ (appendIso obj wb wt).inv := by monoidal
        _ = g := by simp
    exact h.symm ▸ hg
  | @cons x l w' w f i hf hi ih =>
    intro lb lt e wb wt hb ht hob hot sb st
    subst e
    rw [eqToHom_refl, Category.comp_id]
    rcases hi.append_cases with ⟨P, i', e', hi', rfl⟩ | ⟨P, i', e', hi', rfl⟩
    · subst e'
      have ho : over x = false := hob x hi'.mem
      obtain ⟨wb₀, hb₀, j, sb₀, hj, e⟩ := @IsShuffle.exists_insertion α C _ _ (reverseBraiding C)
        obj _ _ _ _ sb x P i' (isInsertion_reverseBraiding_iff.2 (ho ▸ hi'))
      have h := ih rfl (fun y hy => hob y (hi'.sublist.subset hy)) hot sb₀ st
      rw [eqToHom_refl, Category.comp_id] at h
      have hj' := (isInsertion_reverseBraiding_iff.1 hj).left wt
      rw [← ho] at hj'
      have key : mergeCombed (l := x :: l) (obj x ◁ f ≫ insertLeft i' lt) g hb ht =
          obj x ◁ mergeCombed f g hb₀ ht ≫ insertLeft j wt := by
        have h1 : (obj x ◁ f ≫ insertLeft i' lt) ≫ (appendIso obj lb lt).hom =
            obj x ◁ (f ≫ (appendIso obj P lt).hom) ≫ (α_ _ _ _).inv ≫ i' ▷ wordObj obj lt := by
          simp [insertLeft]
        have h2 := merge_left_step (ht := ht) (f ≫ (appendIso obj P lt).hom)
          (g ≫ (appendIso obj rb rt).hom) e
        simp only [mergeCombed, appendIso_cons_hom, Category.assoc] at h1 h2 ⊢
        erw [h1, reassoc_of% h2]
        simp [insertLeft]
      rw [eqToHom_refl, Category.id_comp, key]
      exact h.cons x hj'
    · subst e'
      have ho : over x = true := hot x hi'.mem
      obtain ⟨wt₀, ht₀, j, st₀, hj, e⟩ := st.exists_insertion (ho ▸ hi')
      have h := ih rfl hob (fun y hy => hot y (hi'.sublist.subset hy)) sb st₀
      rw [eqToHom_refl, Category.comp_id] at h
      have hj' := hj.right wb
      have key : mergeCombed (l := x :: l) (obj x ◁ f ≫ insertRight (over x) lb i') g hb ht =
          obj x ◁ mergeCombed f g hb ht₀ ≫ insertRight true wb j := by
        have h1 : (obj x ◁ f ≫ insertRight (over x) lb i') ≫ (appendIso obj lb lt).hom =
            obj x ◁ (f ≫ (appendIso obj lb P).hom) ≫ (α_ _ _ _).inv ≫
              (β_ (obj x) (wordObj obj lb)).hom ▷ wordObj obj P ≫ (α_ _ _ _).hom ≫
                wordObj obj lb ◁ i' := by
          simp [insertRight, ho, crossMap]
        have h2 := merge_right_step (hb := hb) (f ≫ (appendIso obj lb P).hom)
          (g ≫ (appendIso obj rb rt).hom) e
        simp only [mergeCombed, appendIso_cons_hom, Category.assoc] at h1 h2 ⊢
        erw [h1, reassoc_of% h2]
        simp [insertRight, crossMap]
      rw [eqToHom_refl, Category.id_comp, key]
      refine h.cons x ?_
      rw [ho]
      exact hj'

end LatticeConjectures.Modular
