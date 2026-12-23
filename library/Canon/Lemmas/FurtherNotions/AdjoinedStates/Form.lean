/-
Morphisms of a braided monoidal category that use further states.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Coherence
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# Forms

To a braided monoidal category we want to adjoin a new state `𝟙_ C ⟶ Q i` for every `i` in `I`.
A morphism from `A` to `B` of the larger category can be drawn with all the new states at the
bottom, on the right of `A`: it is given by a list of states and a morphism of `C`.

## Main definitions

* `FurtherNotions.AdjoinedStates.Form`: a list of states with a morphism.
* `FurtherNotions.AdjoinedStates.Form.comp`, `FurtherNotions.AdjoinedStates.Form.whiskerLeft`: composition,
  and objects on the left.
* `FurtherNotions.AdjoinedStates.Form.attach`: a form beside another.
* `FurtherNotions.AdjoinedStates.exchange`: two neighbours change places.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.AdjoinedStates

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {I : Type w} (Q : I → C)

/-- The object `A` with the objects `Q i` on its right, for the `i` of a list, of which the first
one stands on the right. -/
def withStates (A : C) : List I → C
  | [] => A
  | i :: l => withStates A l ⊗ Q i

/-- A morphism from `A` to `B` that uses new states: they stand on the right of `A`, and a morphism
leads from there to `B`. -/
structure Form (A B : C) where
  /-- The new states, from the right to the left. -/
  states : List I
  /-- The morphism that follows. -/
  hom : withStates Q A states ⟶ B

namespace Form

variable {Q} {A B B' D E Z W X Y : C}

/-- A morphism that uses no new state. -/
def ofHom (f : A ⟶ B) : Form Q A B :=
  ⟨[], f⟩

/-- A form followed by a morphism. -/
def post (x : Form Q A B) (f : B ⟶ B') : Form Q A B' :=
  ⟨x.states, x.hom ≫ f⟩

/-- A form with one more state on its right. -/
def state (x : Form Q A B) (i : I) : Form Q A (B ⊗ Q i) :=
  ⟨i :: x.states, x.hom ▷ Q i⟩

/-- Following a form by the identity does not change it. -/
theorem post_id (x : Form Q A B) : x.post (𝟙 B) = x := by
  simp [post]

/-- Following a form by two morphisms in turn is following it by their composite. -/
theorem post_post (x : Form Q A B) (f : B ⟶ B') (g : B' ⟶ D) :
    (x.post f).post g = x.post (f ≫ g) := by
  simp [post]

/-- One more state beside a form that is followed by a morphism: the morphism then acts on the left
of the new state. -/
theorem state_post (x : Form Q A B) (f : B ⟶ B') (i : I) :
    (x.post f).state i = (x.state i).post (f ▷ Q i) :=
  congrArg (Form.mk _) (comp_whiskerRight _ _ _)

/-- Every form arises from an identity by further states and by morphisms. -/
theorem induction {A : C} {P : ∀ {B : C}, Form Q A B → Prop} (id : P (ofHom (𝟙 A)))
    (state : ∀ {B : C} (x : Form Q A B) (i : I), P x → P (x.state i))
    (post : ∀ {B B' : C} (x : Form Q A B) (f : B ⟶ B'), P x → P (x.post f)) {B : C}
    (x : Form Q A B) : P x := by
  have key : ∀ l : List I, P (⟨l, 𝟙 _⟩ : Form Q A (withStates Q A l)) := by
    intro l
    induction l with
    | nil => exact id
    | cons i l ih =>
      have h := state _ i ih
      rw [Form.state, id_whiskerRight] at h
      exact h
  have h := post _ x.hom (key x.states)
  rwa [Form.post, Category.id_comp] at h

/-- A form with the states of a list on its right. -/
def onto (x : Form Q A B) : (l : List I) → Form Q A (withStates Q B l)
  | [] => x
  | i :: l => (onto x l).state i

/-- Composition of forms. -/
def comp (x : Form Q A B) (y : Form Q B D) : Form Q A D :=
  (x.onto y.states).post y.hom

/-- Composing a form with a morphism that uses no new state is following the form by this morphism.
-/
theorem comp_ofHom (x : Form Q A B) (f : B ⟶ B') : x.comp (ofHom f) = x.post f :=
  rfl

/-- A composite whose second form is followed by a morphism is the composite of the two forms
followed by this morphism. -/
theorem comp_post (x : Form Q A B) (y : Form Q B D) (f : D ⟶ E) :
    x.comp (y.post f) = (x.comp y).post f :=
  (post_post _ _ _).symm

/-- A state on the right of the second form of a composite is a state on the right of the composite.
-/
theorem comp_state (x : Form Q A B) (y : Form Q B D) (i : I) :
    x.comp (y.state i) = (x.comp y).state i :=
  (state_post _ _ _).symm

/-- Composition of forms is associative. -/
theorem comp_assoc (x : Form Q A B) (y : Form Q B D) (z : Form Q D E) :
    (x.comp y).comp z = x.comp (y.comp z) := by
  induction z using induction with
  | id => rw [comp_ofHom, comp_ofHom, post_id, post_id]
  | state z i ih => rw [comp_state, comp_state, comp_state, ih]
  | post z f ih => rw [comp_post, comp_post, comp_post, ih]

/-- The identity is a left unit for the composition of forms. -/
theorem id_comp (x : Form Q A B) : (ofHom (𝟙 A)).comp x = x := by
  induction x using induction with
  | id => exact post_id _
  | state x i ih => rw [comp_state, ih]
  | post x f ih => rw [comp_post, ih]

/-- Rebracketing of an object on the left. -/
def leftMap (Z A : C) : (l : List I) → (withStates Q (Z ⊗ A) l ⟶ Z ⊗ withStates Q A l)
  | [] => 𝟙 _
  | i :: l => leftMap Z A l ▷ Q i ≫ (α_ Z (withStates Q A l) (Q i)).hom

/-- A form with an object on its left. -/
def whiskerLeft (Z : C) (x : Form Q A B) : Form Q (Z ⊗ A) (Z ⊗ B) :=
  ⟨x.states, leftMap Z A x.states ≫ Z ◁ x.hom⟩

/-- An object on the left of a morphism without new states gives the whiskered morphism, again
without new states. -/
theorem whiskerLeft_ofHom (Z : C) (f : A ⟶ B) :
    (ofHom f : Form Q A B).whiskerLeft Z = ofHom (Z ◁ f) :=
  congrArg (Form.mk _) (Category.id_comp _)

/-- An object on the left of a form that is followed by a morphism: the whiskered form is followed
by the whiskered morphism. -/
theorem whiskerLeft_post (Z : C) (x : Form Q A B) (f : B ⟶ B') :
    (x.post f).whiskerLeft Z = (x.whiskerLeft Z).post (Z ◁ f) := by
  simp [whiskerLeft, post]

/-- An object on the left of a form with one more state is, up to the associator, the whiskered form
with this state. -/
theorem whiskerLeft_state (Z : C) (x : Form Q A B) (i : I) :
    (x.state i).whiskerLeft Z = ((x.whiskerLeft Z).state i).post (α_ Z B (Q i)).hom := by
  refine congrArg (Form.mk _) ?_
  change (leftMap Z A x.states ▷ Q i ≫ (α_ Z _ (Q i)).hom) ≫ Z ◁ x.hom ▷ Q i =
    (leftMap Z A x.states ≫ Z ◁ x.hom) ▷ Q i ≫ (α_ Z B (Q i)).hom
  simp

/-- Whiskering by an object on the left respects the composition of forms. -/
theorem whiskerLeft_comp (Z : C) (x : Form Q A B) (y : Form Q B D) :
    (x.comp y).whiskerLeft Z = (x.whiskerLeft Z).comp (y.whiskerLeft Z) := by
  induction y using induction with
  | id => rw [comp_ofHom, whiskerLeft_post, whiskerLeft_ofHom, comp_ofHom]
  | state z i ih => rw [comp_state, whiskerLeft_state, ih, whiskerLeft_state, comp_post, comp_state]
  | post z f ih => rw [comp_post, whiskerLeft_post, whiskerLeft_post, comp_post, ih]

/-- A form with another one, which starts from nothing, on its right. -/
def attach (x : Form Q A B) (s : Form Q (𝟙_ C) X) : Form Q A (B ⊗ X) :=
  (x.post (ρ_ B).inv).comp (s.whiskerLeft B)

/-- Attaching a morphism from the unit without new states is following the form by this morphism on
the right. -/
theorem attach_ofHom (x : Form Q A B) (f : 𝟙_ C ⟶ X) :
    x.attach (ofHom f) = x.post ((ρ_ B).inv ≫ B ◁ f) := by
  rw [attach, whiskerLeft_ofHom, comp_ofHom, post_post]

/-- A morphism that follows the attached form acts on the right factor of the result. -/
theorem attach_post (x : Form Q A B) (s : Form Q (𝟙_ C) X) (f : X ⟶ Y) :
    x.attach (s.post f) = (x.attach s).post (B ◁ f) := by
  rw [attach, whiskerLeft_post, comp_post, attach]

/-- One more state on the attached form is, up to the associator, one more state on the result. -/
theorem attach_state (x : Form Q A B) (s : Form Q (𝟙_ C) X) (i : I) :
    x.attach (s.state i) = ((x.attach s).state i).post (α_ B X (Q i)).hom := by
  rw [attach, whiskerLeft_state, comp_post, comp_state, attach]

/-- Composing on the left with a form commutes with attaching another form on the right. -/
theorem comp_attach (z : Form Q Z A) (x : Form Q A B) (s : Form Q (𝟙_ C) X) :
    z.comp (x.attach s) = (z.comp x).attach s := by
  rw [attach, ← comp_assoc, comp_post, attach]

/-- A morphism that follows a form before another one is attached acts on the left factor of the
result. -/
theorem post_attach (x : Form Q A B) (f : B ⟶ D) (s : Form Q (𝟙_ C) X) :
    (x.post f).attach s = (x.attach s).post (f ▷ X) := by
  induction s using induction with
  | id =>
    rw [attach_ofHom, attach_ofHom, post_post, post_post]
    congr 1
    monoidal
  | state s i ih =>
    rw [attach_state, attach_state, ih, state_post, post_post, post_post]
    congr 1
    monoidal
  | post s g ih =>
    rw [attach_post, attach_post, ih, post_post, post_post, whisker_exchange]

/-- An object on the left of a form with an attached one is, up to the associator, the whiskered
form with the same one attached. -/
theorem whiskerLeft_attach (Z : C) (x : Form Q A B) (s : Form Q (𝟙_ C) X) :
    (x.attach s).whiskerLeft Z = ((x.whiskerLeft Z).attach s).post (α_ Z B X).hom := by
  induction s using induction with
  | id =>
    rw [attach_ofHom, attach_ofHom, whiskerLeft_post, post_post]
    congr 1
    monoidal
  | state s i ih =>
    rw [attach_state, attach_state, whiskerLeft_post, whiskerLeft_state, ih, post_post, post_post,
      state_post, post_post]
    congr 1
    monoidal
  | post s f ih =>
    rw [attach_post, attach_post, whiskerLeft_post, ih, post_post, post_post]
    congr 1
    monoidal

end Form

/-- The object `Z` passes over its right neighbour `X`, with `B` on their left. -/
def exchange [BraidedCategory C] (B Z X : C) : (B ⊗ Z) ⊗ X ≅ (B ⊗ X) ⊗ Z :=
  α_ B Z X ≪≫ whiskerLeftIso B (β_ Z X) ≪≫ (α_ B X Z).symm

end FurtherNotions.AdjoinedStates
