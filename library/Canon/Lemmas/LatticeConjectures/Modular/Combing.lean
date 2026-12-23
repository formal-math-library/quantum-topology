import Canon.Lemmas.Autonomous.ListCross
import Canon.Lemmas.LatticeConjectures.Modular.Shuffle

/-!
# Combing points that appear one after another into a word

Points that come one after another are put at their places in a word: a new point passes every
point in front of its place, over all of them or under all of them, as it is of the kind `over`
or not. Points listed in another order give the same combing up to crossings, and which of two
points is higher depends on their places and kinds alone: the one further to the right of two
that pass over, the one further to the left of two that pass under.

## Main definitions

* `LatticeConjectures.Modular.IsInsertion`: a point taken from the front to its place.
* `LatticeConjectures.Modular.IsCombing`: the combing of a list, the latest point first.

## Main results

* `LatticeConjectures.Modular.IsCombing.unique`: the combing of a list is unique.
* `LatticeConjectures.Modular.IsInsertion.exists_swap`: two points in either order.
* `LatticeConjectures.Modular.IsCombing.exists_move`: the latest point may come earlier.
-/

open CategoryTheory MonoidalCategory
open Autonomous (crossMap crossMap_naturality_right crossMap_tensor_right)

universe w v u

namespace LatticeConjectures.Modular

variable {α : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Exchanging back with the other one higher undoes an exchange. -/
@[reassoc (attr := simp)]
theorem crossMap_comp (o : Bool) (x y : C) : crossMap (!o) x y ≫ crossMap o y x = 𝟙 _ := by
  cases o <;> simp [crossMap]

/-- Three objects may be exchanged in either order when one of them is over or under both others:
`y` here. -/
theorem crossMap_three (o o' : Bool) (x y a : C) :
    (α_ x y a).hom ≫ x ◁ crossMap o y a ≫ (α_ x a y).inv ≫ crossMap o' x a ▷ y ≫
        (α_ a x y).hom ≫ a ◁ crossMap (!o) x y =
      crossMap (!o) x y ▷ a ≫ (α_ y x a).hom ≫ y ◁ crossMap o' x a ≫ (α_ y a x).inv ≫
        crossMap o y a ▷ x ≫ (α_ a y x).hom := by
  have h := crossMap_naturality_right o y (crossMap o' x a)
  rw [crossMap_tensor_right, crossMap_tensor_right] at h
  symm
  have hR : y ◁ crossMap o' x a ≫ (α_ y a x).inv ≫ crossMap o y a ▷ x ≫ (α_ a y x).hom =
      (α_ y x a).inv ≫ crossMap o y x ▷ a ≫ (α_ x y a).hom ≫ x ◁ crossMap o y a ≫
        (α_ x a y).inv ≫ crossMap o' x a ▷ y ≫ (α_ a x y).hom ≫ a ◁ crossMap (!o) x y := by
    have e : a ◁ crossMap o y x ≫ a ◁ crossMap (!o) x y = 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp]
      simpa using congrArg (a ◁ ·) (crossMap_comp (!o) y x)
    calc _ = (y ◁ crossMap o' x a ≫ (α_ y a x).inv ≫ crossMap o y a ▷ x ≫ (α_ a y x).hom ≫
          a ◁ crossMap o y x ≫ (α_ a x y).inv) ≫ (α_ a x y).hom ≫ a ◁ crossMap (!o) x y := by
          simp [e]
      _ = _ := by rw [h]; simp [Category.assoc]
  rw [hR, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, crossMap_comp, id_whiskerRight,
    Category.id_comp]

variable (obj : α → C)

/-- The exchange of the two points in front of a word. -/
def swapFront (o : Bool) (x y : α) (l : List α) :
    wordObj obj (x :: y :: l) ⟶ wordObj obj (y :: x :: l) :=
  (α_ _ _ _).inv ≫ crossMap o (obj x) (obj y) ▷ _ ≫ (α_ _ _ _).hom

/-- `IsInsertion obj o x w w' g`: the word `w'` is `w` with `x` somewhere in it, and `g` takes `x`
from the front to that place, over the points it passes when `o`. -/
inductive IsInsertion (o : Bool) (x : α) :
    (w w' : List α) → (wordObj obj (x :: w) ⟶ wordObj obj w') → Prop
  | head (w : List α) : IsInsertion o x w (x :: w) (𝟙 _)
  | cons (a : α) {w w' : List α} {g : wordObj obj (x :: w) ⟶ wordObj obj w'} :
      IsInsertion o x w w' g →
        IsInsertion o x (a :: w) (a :: w') (swapFront obj o x a w ≫ obj a ◁ g)

/-- `IsCombing obj over l w f`: the word `w` consists of the points of `l`, and `f` puts them at
their places one after another, the last one of `l` first, each over or under as `over` says. -/
inductive IsCombing (over : α → Bool) :
    (l w : List α) → (wordObj obj l ⟶ wordObj obj w) → Prop
  | nil : IsCombing over [] [] (𝟙 _)
  | cons (x : α) {l w w' : List α} {f : wordObj obj l ⟶ wordObj obj w}
      {g : wordObj obj (x :: w) ⟶ wordObj obj w'} :
      IsCombing over l w f → IsInsertion obj (over x) x w w' g →
        IsCombing over (x :: l) w' (obj x ◁ f ≫ g)

/-- The front point taken behind all others, over or under each as `c` says. -/
def passFront (c : α → Bool) (x : α) :
    ∀ l : List α, wordObj obj (x :: l) ⟶ wordObj obj (l ++ [x])
  | [] => 𝟙 _
  | a :: l => swapFront obj (c a) x a l ≫ obj a ◁ passFront c x l

variable {obj}

/-- The exchange of two points in front is natural in the rest. -/
@[reassoc]
theorem swapFront_naturality (o : Bool) (x y : α) {l l' : List α}
    (f : wordObj obj l ⟶ wordObj obj l') :
    obj x ◁ obj y ◁ f ≫ swapFront obj o x y l' = swapFront obj o x y l ≫ obj y ◁ obj x ◁ f := by
  rw [swapFront, swapFront, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right, Category.assoc, Category.assoc]

/-- Exchanging twice. -/
@[reassoc (attr := simp)]
theorem swapFront_comp (o : Bool) (x y : α) (l : List α) :
    swapFront obj (!o) x y l ≫ swapFront obj o y x l = 𝟙 _ := by
  simp [swapFront, ← comp_whiskerRight_assoc]

/-- Three points in front may be exchanged in either order. -/
theorem swapFront_three {o o' b : Bool} (hb : b = !o ∨ b = o') (x y a : α) (l : List α) :
    obj x ◁ swapFront obj o y a l ≫ swapFront obj o' x a (y :: l) ≫
        obj a ◁ swapFront obj b x y l =
      swapFront obj b x y (a :: l) ≫ obj y ◁ swapFront obj o' x a l ≫
        swapFront obj o y a (x :: l) := by
  have h : (α_ (obj x) (obj y) (obj a)).hom ≫ obj x ◁ crossMap o (obj y) (obj a) ≫
      (α_ _ _ _).inv ≫ crossMap o' (obj x) (obj a) ▷ obj y ≫ (α_ _ _ _).hom ≫
        obj a ◁ crossMap b (obj x) (obj y) =
      crossMap b (obj x) (obj y) ▷ obj a ≫ (α_ _ _ _).hom ≫
        obj y ◁ crossMap o' (obj x) (obj a) ≫ (α_ _ _ _).inv ≫
          crossMap o (obj y) (obj a) ▷ obj x ≫ (α_ _ _ _).hom := by
    rcases hb with rfl | rfl
    · exact crossMap_three o o' _ _ _
    · have h := crossMap_naturality_right b (obj x) (crossMap o (obj y) (obj a))
      rw [crossMap_tensor_right, crossMap_tensor_right] at h
      simp only [Category.assoc] at h
      have h' := congrArg
        (fun m => (α_ (obj x) (obj y) (obj a)).hom ≫ m ≫ (α_ (obj a) (obj y) (obj x)).hom) h
      simpa [Category.assoc] using h'
  simp only [swapFront, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h₁ := congrArg (fun m => m ▷ wordObj obj l) h
  calc _ = (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
        ((α_ (obj x) (obj y) (obj a)).hom ≫ obj x ◁ crossMap o (obj y) (obj a) ≫
          (α_ _ _ _).inv ≫ crossMap o' (obj x) (obj a) ▷ obj y ≫ (α_ _ _ _).hom ≫
            obj a ◁ crossMap b (obj x) (obj y)) ▷ wordObj obj l ≫
        (α_ _ _ _).hom ≫ obj a ◁ (α_ _ _ _).hom := by monoidal
    _ = _ := by rw [h]; monoidal

variable {over : α → Bool}

/-- The point of an insertion is in the word. -/
theorem IsInsertion.mem {o : Bool} {x : α} {w w' : List α}
    {g : wordObj obj (x :: w) ⟶ wordObj obj w'} (h : IsInsertion obj o x w w' g) : x ∈ w' := by
  induction h with
  | head => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

/-- **Two points in either order.** Putting `y` first and `x` then is exchanging them and putting
`x` first: where `x` is left of `y` it is over when `y` passes under, and where it is right when it
passes over itself. -/
theorem IsInsertion.exists_swap {x y : α} {w w₁ w₂ : List α}
    {g : wordObj obj (y :: w) ⟶ wordObj obj w₁} {f : wordObj obj (x :: w₁) ⟶ wordObj obj w₂}
    (hg : IsInsertion obj (over y) y w w₁ g) (hf : IsInsertion obj (over x) x w₁ w₂ f) :
    ∃ (b : Bool) (w₁' : List α) (g' : wordObj obj (x :: w) ⟶ wordObj obj w₁')
      (f' : wordObj obj (y :: w₁') ⟶ wordObj obj w₂),
      IsInsertion obj (over x) x w w₁' g' ∧ IsInsertion obj (over y) y w₁' w₂ f' ∧
        obj x ◁ g ≫ f = swapFront obj b x y w ≫ obj y ◁ g' ≫ f' ∧
        (b = !over y ∧ [x, y].Sublist w₂ ∨ b = over x ∧ [y, x].Sublist w₂) := by
  induction hg generalizing w₂ with
  | head w =>
    cases hf with
    | head =>
      refine ⟨!over y, _, _, _, .head w, .cons x (.head w), ?_, Or.inl ⟨rfl, by simp⟩⟩
      simp only [MonoidalCategory.whiskerLeft_id]
      erw [Category.comp_id, Category.id_comp, swapFront_comp_assoc]
    | cons _ h =>
      refine ⟨over x, _, _, _, h, .head _, ?_, Or.inr ⟨rfl,
        List.Sublist.cons_cons _ (List.singleton_sublist.2 h.mem)⟩⟩
      simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp]
      erw [Category.comp_id]
  | @cons a w w₁ g hg ih =>
    cases hf with
    | head =>
      refine ⟨!over y, _, _, _, .head _, .cons x (.cons a hg), ?_, Or.inl ⟨rfl,
        List.Sublist.cons_cons _ (List.singleton_sublist.2 (List.mem_cons_of_mem _ hg.mem))⟩⟩
      simp only [MonoidalCategory.whiskerLeft_id]
      erw [Category.comp_id, Category.id_comp, swapFront_comp_assoc]
    | cons _ h =>
      obtain ⟨b, w₁', g', f', hg', hf', e, hb⟩ := ih h
      refine ⟨b, _, _, _, .cons a hg', .cons a hf', ?_, hb.imp (fun h => ⟨h.1, h.2.cons a⟩)
        fun h => ⟨h.1, h.2.cons a⟩⟩
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [swapFront_naturality_assoc, ← MonoidalCategory.whiskerLeft_comp, e,
        MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
        swapFront_naturality_assoc,
        reassoc_of% (swapFront_three (hb.imp And.left And.left) x y a w)]

/-- An insertion adds the point to the points of the word. -/
theorem IsInsertion.perm {o : Bool} {x : α} {w w' : List α}
    {g : wordObj obj (x :: w) ⟶ wordObj obj w'} (h : IsInsertion obj o x w w' g) :
    (x :: w).Perm w' := by
  induction h with
  | head => exact List.Perm.refl _
  | @cons a w w' _ _ ih => exact (List.Perm.swap a x w).trans (ih.cons a)

/-- The points of an insertion keep their order. -/
theorem IsInsertion.sublist {o : Bool} {x : α} {w w' : List α}
    {g : wordObj obj (x :: w) ⟶ wordObj obj w'} (h : IsInsertion obj o x w w' g) :
    w.Sublist w' := by
  induction h with
  | head w => exact List.sublist_cons_self _ _
  | cons a _ ih => exact ih.cons_cons a

/-- An insertion at a chosen place. -/
theorem IsInsertion.exists_of_append (o : Bool) (x : α) : ∀ P Q : List α,
    ∃ g, IsInsertion obj o x (P ++ Q) (P ++ x :: Q) g
  | [], Q => ⟨_, .head Q⟩
  | a :: P, Q => let ⟨_, h⟩ := exists_of_append o x P Q; ⟨_, h.cons a⟩

/-- Every order of the points of a word can be combed into it. -/
theorem IsCombing.exists_of_perm : ∀ {l w : List α}, l.Perm w → ∃ f, IsCombing obj over l w f
  | [], w, h => by
    obtain rfl := List.nil_perm.1 h
    exact ⟨_, .nil⟩
  | x :: l, w, h => by
    obtain ⟨P, Q, rfl⟩ := List.append_of_mem (h.subset List.mem_cons_self)
    obtain ⟨f, hf⟩ := exists_of_perm (List.perm_cons x |>.1 (h.trans List.perm_middle))
    obtain ⟨g, hg⟩ := IsInsertion.exists_of_append (obj := obj) (over x) x P Q
    exact ⟨_, hf.cons x hg⟩

/-- An insertion into a word without the point is unique. -/
theorem IsInsertion.unique_aux {o : Bool} {x : α} {w w' : List α}
    {g : wordObj obj (x :: w) ⟶ wordObj obj w'} (h : IsInsertion obj o x w w' g) :
    x ∉ w → ∀ {v v'} {g' : wordObj obj (x :: v) ⟶ wordObj obj v'},
      IsInsertion obj o x v v' g' → v' = w' → x ∉ v → v = w ∧ g' ≍ g := by
  induction h with
  | head w =>
    intro _ v v' g' h' e hv
    cases h' with
    | head =>
      obtain rfl := (List.cons.inj e).2
      exact ⟨rfl, HEq.rfl⟩
    | cons a h'' => exact absurd ((List.cons.inj e).1 ▸ List.mem_cons_self) hv
  | @cons a w w' g _ ih =>
    intro hx v v' g' h' e hv
    cases h' with
    | head => exact absurd ((List.cons.inj e).1.symm ▸ List.mem_cons_self) hx
    | cons c h'' =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      obtain ⟨rfl, hg⟩ := ih (fun h => hx (List.mem_cons_of_mem _ h)) h'' rfl
        fun h => hv (List.mem_cons_of_mem _ h)
      cases hg
      exact ⟨rfl, HEq.rfl⟩

/-- A combing into a word without repetitions is unique. -/
theorem IsCombing.unique {l w : List α} {f f' : wordObj obj l ⟶ wordObj obj w}
    (h : IsCombing obj over l w f) (hw : w.Nodup) (h' : IsCombing obj over l w f') : f' = f := by
  induction h with
  | nil => cases h'; rfl
  | @cons x l w₀ w f g hf hg ih =>
    cases h' with
    | @cons _ _ v _ f₁ g₁ hf' hg' =>
      have hnd := (List.nodup_cons.1 (hg.perm.nodup_iff.2 hw))
      have hnd' := (List.nodup_cons.1 (hg'.perm.nodup_iff.2 hw))
      obtain ⟨rfl, e⟩ := hg.unique_aux hnd.1 hg' rfl hnd'.1
      cases e
      rw [ih hnd.2 hf']

/-- **Two points in front of a combing in either order.** -/
theorem IsCombing.exists_swap {x y : α} {l w : List α}
    {f : wordObj obj (x :: y :: l) ⟶ wordObj obj w} (h : IsCombing obj over (x :: y :: l) w f) :
    ∃ (b : Bool) (g : wordObj obj (y :: x :: l) ⟶ wordObj obj w),
      IsCombing obj over (y :: x :: l) w g ∧ f = swapFront obj b x y l ≫ g ∧
        (b = !over y ∧ [x, y].Sublist w ∨ b = over x ∧ [y, x].Sublist w) := by
  cases h with
  | cons _ h hx =>
    cases h with
    | cons _ h hy =>
      obtain ⟨b, w', g', f', hg', hf', e, hb⟩ := hy.exists_swap hx
      refine ⟨b, _, (h.cons x hg').cons y hf', ?_, hb⟩
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, e, swapFront_naturality_assoc,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The latest point may come first.** A combing is the latest point passed under or over all
others, by their places and kinds, followed by the combing in which it comes first. -/
theorem IsCombing.exists_move (c : α → Bool) (x : α) : ∀ {l w : List α}
    {f : wordObj obj (x :: l) ⟶ wordObj obj w}, IsCombing obj over (x :: l) w f →
    (∀ a ∈ l, ([x, a].Sublist w → c a = !over a) ∧ ([a, x].Sublist w → c a = over x)) →
    ∃ g, IsCombing obj over (l ++ [x]) w g ∧ f = passFront obj c x l ≫ g
  | [], w, f, h, _ => ⟨f, h, (Category.id_comp f).symm⟩
  | a :: l, w, f, h, hc => by
    obtain ⟨b, g, hg, rfl, hb⟩ := h.exists_swap
    have hcb : c a = b := by
      rcases hb with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
      exacts [(hc a List.mem_cons_self).1 hs, (hc a List.mem_cons_self).2 hs]
    cases hg with
    | cons _ h₀ ha =>
      obtain ⟨g₀, hg₀, e⟩ := exists_move c x h₀ fun z hz =>
        ⟨fun hs => (hc z (List.mem_cons_of_mem _ hz)).1 (hs.trans ha.sublist),
          fun hs => (hc z (List.mem_cons_of_mem _ hz)).2 (hs.trans ha.sublist)⟩
      refine ⟨_, hg₀.cons a ha, ?_⟩
      rw [e, passFront, hcb, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]

end LatticeConjectures.Modular
