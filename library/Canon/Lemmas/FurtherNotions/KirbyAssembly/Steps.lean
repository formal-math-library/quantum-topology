/-
The steps between normal forms of Kirby tangles, one by one.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Realises

/-!
# Steps between normal forms and relative 2-handlebodies

Normal forms of Kirby tangles that are joined by a step are realised by 2-equivalent relative
2-handlebodies if this holds for each sort of steps.  All steps but one change only the tangle just
above the last handle or the last two handles on the right.

## Main definitions

* `FurtherNotions.KirbyHandles.NormalForm.Alike`: two normal forms are realised by 2-equivalent relative
  2-handlebodies.

## Main results

* `FurtherNotions.KirbyHandles.NormalForm.alike_of_step`: it is enough to treat the steps one by one.
-/

open CategoryTheory MonoidalCategory
open FurtherNotions.AdjoinedStates FurtherNotions.RelativeHandlebody

namespace FurtherNotions.KirbyHandles.NormalForm

open Undotted

variable {a b s t : ℕ}

/-- The row of the states of a list with one more state, followed by a morphism `T`, is the form
with these states and the morphism `T`. -/
theorem row_state_post (l : List ℕ) {n : ℕ}
    (T : withStates legs (bundle a) l ⊗ legs n ⟶ bundle b) :
    ((row a l).state n).post T = ⟨n :: l, T⟩ :=
  congrArg (Form.mk _) ((congrArg (· ≫ T) (id_whiskerRight _ _)).trans (Category.id_comp T))

/-- The row of the states of a list with two more states, followed by a morphism `T`, is the form
with these states and the morphism `T`. -/
theorem row_state_state_post (l : List ℕ) {m n : ℕ}
    (T : (withStates legs (bundle a) l ⊗ legs m) ⊗ legs n ⟶ bundle b) :
    (((row a l).state m).state n).post T = ⟨n :: m :: l, T⟩ := by
  have h : (row a l).state m = row a (m :: l) := congrArg (Form.mk _) (id_whiskerRight _ _)
  exact (congrArg (fun x => (Form.state x n).post T) h).trans (row_state_post (m :: l) T)

/-- The normal forms `x` and `y` are realised by 2-equivalent relative 2-handlebodies. -/
def Alike (x y : NormalForm (2 * s) (2 * t)) : Prop :=
  ∃ W W' : Handlebody s t, x.Realises W ∧ y.Realises W' ∧ W.TwoEquivalent W'

/-- If the relative 2-handlebodies that realise one normal form are 2-equivalent, so are those that
realise two normal forms which are alike. -/
theorem Alike.twoEquivalent
    (unique : ∀ {x : NormalForm (2 * s) (2 * t)} {W W' : Handlebody s t},
      x.Realises W → x.Realises W' → W.TwoEquivalent W')
    {x y : NormalForm (2 * s) (2 * t)} (h : Alike x y) {W W' : Handlebody s t}
    (hW : x.Realises W) (hW' : y.Realises W') : W.TwoEquivalent W' := by
  obtain ⟨V, V', hV, hV', e⟩ := h
  exact ((unique hW hV).trans _ _ _ e).trans _ _ _ (unique hV' hW')

/-- **The steps one by one.** -/
theorem alike_of_step
    (push : ∀ (l : List ℕ) {m n : ℕ} (f : bundle m ⟶ bundle n) (g : bundle n ⟶ bundle m)
      (_ : minima m ≫ bundle m ◁ f = minima n ≫ g ▷ bundle n)
      (T : withStates legs (bundle (2 * s)) l ⊗ (bundle m ⊗ bundle n) ⟶ bundle (2 * t)),
      Alike ⟨m :: l, _ ◁ (bundle m ◁ f) ≫ T⟩ ⟨n :: l, _ ◁ (g ▷ bundle n) ≫ T⟩)
    (turn : ∀ (l : List ℕ) (n : ℕ)
      (T : withStates legs (bundle (2 * s)) l ⊗ legs n ⟶ bundle (2 * t)),
      Alike ⟨n :: l, _ ◁ (bundle n ◁ curl n) ≫ T⟩ ⟨n :: l, T⟩)
    (passLeft : ∀ (l : List ℕ) (n : ℕ) (T : withStates legs (bundle (2 * s)) l ⊗
        (bundle 1 ⊗ (bundle n ⊗ bundle 1) ⊗ bundle n) ⟶ bundle (2 * t)),
      Alike
        ⟨n :: l, ((ρ_ _).inv ≫ _ ◁ cupOne) ▷ legs n ≫ (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).hom ≫
          bundle 1 ◁ ((α_ _ _ _).inv ≫ (β_ (bundle 1) (bundle n)).hom ▷ bundle n)) ≫ T⟩
        ⟨n :: l, ((ρ_ _).inv ≫ _ ◁ cupOne) ▷ legs n ≫ (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).hom ≫
          bundle 1 ◁ ((α_ _ _ _).inv ≫ (β_ (bundle n) (bundle 1)).inv ▷ bundle n)) ≫ T⟩)
    (passRight : ∀ (l : List ℕ) (n : ℕ) (T : withStates legs (bundle (2 * s)) l ⊗
        (bundle n ⊗ (bundle 1 ⊗ bundle n) ⊗ bundle 1) ⟶ bundle (2 * t)),
      Alike
        ⟨n :: l, _ ◁ ((ρ_ (legs n)).inv ≫ legs n ◁ cupOne ≫ (α_ _ _ _).hom ≫
          bundle n ◁ ((α_ _ _ _).inv ≫ (β_ (bundle n) (bundle 1)).hom ▷ bundle 1)) ≫ T⟩
        ⟨n :: l, _ ◁ ((ρ_ (legs n)).inv ≫ legs n ◁ cupOne ≫ (α_ _ _ _).hom ≫
          bundle n ◁ ((α_ _ _ _).inv ≫ (β_ (bundle 1) (bundle n)).inv ▷ bundle 1)) ≫ T⟩)
    (erase : ∀ (l : List ℕ) (n : ℕ)
      (T : withStates legs (bundle (2 * s)) l ⊗ legs n ⟶ bundle (2 * t)),
      Alike ⟨(n + 1) :: l, _ ◁ innerCap n ≫ T⟩ ⟨l, (ρ_ _).inv ≫ _ ◁ minima n ≫ T⟩)
    (slideOff : ∀ (l : List ℕ) (m n : ℕ) (T : withStates legs (bundle (2 * s)) l ⊗
        (bundle n ⊗ bundle m ⊗ bundle (n + m)) ⟶ bundle (2 * t)),
      Alike
        ⟨(n + m) :: n :: l, (α_ _ (legs n) (legs (n + m))).hom ≫ _ ◁ ((α_ _ _ _).hom ≫
          bundle n ◁ ((α_ _ _ _).inv ≫
            ((α_ (bundle n) (bundle n) (bundle m)).inv ≫ maxima n ▷ bundle m ≫ (λ_ _).hom) ▷
              bundle (n + m))) ≫ T⟩
        ⟨m :: n :: l, (α_ _ (legs n) (legs m)).hom ≫ _ ◁ ((α_ _ _ _).hom ≫
          bundle n ◁ ((β_ (bundle n) (legs m)).hom ≫ (α_ _ _ _).hom ≫
            bundle m ◁ (eqToHom (congrArg PROB.Presented.mk (Nat.add_comm m n))))) ≫ T⟩)
    (exchange : ∀ (l l' : List ℕ) (m n : ℕ) (T : withStates legs
        ((withStates legs (bundle (2 * s)) l ⊗ legs n) ⊗ legs m) l' ⟶ bundle (2 * t)),
      Alike
        (((((row _ l).state m).state n).post (exchange _ (legs m) (legs n)).hom).onto l' |>.post T)
        ((((row _ l).state n).state m).onto l' |>.post T))
    {x y : NormalForm (2 * s) (2 * t)} (h : Step x y) : Alike x y := by
  cases h with
  | exchange l l' m n T => exact exchange l l' m n T
  | move l h T =>
    cases h with
    | push f g h =>
      rw [Form.attach_post, Form.attach_post, attach_feet, attach_feet, Form.post_post,
        Form.post_post, row_state_post, row_state_post]
      exact push l f g h T
    | turn n =>
      rw [Form.attach_post, attach_feet, Form.post_post, row_state_post, row_state_post]
      exact turn l n T
    | passLeft n =>
      rw [Form.attach_post, Form.attach_post, attach_feet, Form.attach_state, Form.attach_ofHom,
        Form.state_post, Form.post_post, Form.post_post, Form.post_post, Form.post_post,
        Form.post_post, Form.post_post, row_state_post, row_state_post]
      exact passLeft l n T
    | passRight n =>
      rw [Form.attach_post, Form.attach_post, Form.attach_ofHom, Form.attach_post, attach_feet,
        Form.post_post, Form.post_post, Form.post_post, Form.post_post, row_state_post,
        row_state_post, ← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
      exact passRight l n T
    | erase n =>
      rw [Form.attach_post, attach_feet, Form.attach_ofHom, Form.post_post, Form.post_post,
        row_state_post, Category.assoc]
      exact (congrArg (Alike _) (congrArg (Form.mk l) (Category.id_comp _))).mpr (erase l n T)
    | slideOff m n =>
      rw [Form.attach_post, Form.attach_post, attach_feet, attach_feet, Form.attach_state,
        Form.attach_state, attach_feet, Form.post_post, Form.post_post, Form.post_post,
        Form.post_post, row_state_state_post, row_state_state_post]
      exact slideOff l m n T

end FurtherNotions.KirbyHandles.NormalForm
