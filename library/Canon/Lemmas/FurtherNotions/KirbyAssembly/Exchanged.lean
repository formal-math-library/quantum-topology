/-
Two neighbouring standing 1-handles of a normal form change places.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Steps
import Canon.Lemmas.FurtherNotions.KirbyHandles.StrandPasses
import Canon.Lemmas.FurtherNotions.KirbySteps.Exchange

/-!
# Neighbouring handles change places

Two neighbouring standing 1-handles of a relative 2-handlebody that realises a normal form change
places.  In the undotted tangle above them the strands on one of them pass in front of those on the
other one.

## Main results

* `FurtherNotions.KirbyHandles.NormalForm.alike_exchange`: the step between normal forms.
-/

open CategoryTheory MonoidalCategory
open FurtherNotions.AdjoinedStates FurtherNotions.RelativeHandlebody

namespace FurtherNotions.AdjoinedStates

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {I : Type w} {Q : I → C}

/-- A morphism beside the states of a list. -/
def withStatesMap {B B' : C} (f : B ⟶ B') : (l : List I) → (withStates Q B l ⟶ withStates Q B' l)
  | [] => f
  | i :: l => withStatesMap f l ▷ Q i

/-- A form followed by a morphism, with further states on its right, is the form with these states
followed by the morphism beside them. -/
theorem Form.onto_post {A B B' : C} (x : Form Q A B) (f : B ⟶ B') (l : List I) :
    (x.post f).onto l = (x.onto l).post (withStatesMap f l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [Form.onto, ih, Form.state_post]
    rfl

/-- The states of a form to which the states of a list are added are those of the list and the old
ones. -/
theorem Form.onto_states {A B : C} (x : Form Q A B) (l : List I) :
    (x.onto l).states = l ++ x.states := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (i :: ·) ih

/-- If the morphism of a form is an equality of objects, it remains one with further states on the
right. -/
theorem Form.exists_onto_hom_eq {A B : C} (x : Form Q A B) (hx : ∃ h, x.hom = eqToHom h)
    (l : List I) : ∃ h, (x.onto l).hom = eqToHom h := by
  induction l with
  | nil => exact hx
  | cons i l ih =>
    obtain ⟨h, e⟩ := ih
    exact ⟨congrArg (· ⊗ Q i) h, (congrArg (· ▷ Q i) e).trans (eqToHom_whiskerRight _ _)⟩

end FurtherNotions.AdjoinedStates

namespace FurtherNotions.KirbyHandles

open Undotted

/-- In a list with two neighbouring entries exchanged, the entry at a place is the old one at the
exchanged place. -/
theorem getD_append_swap (A C : List ℕ) (a b j : ℕ) :
    (A ++ a :: b :: C).getD (Equiv.swap A.length (A.length + 1) j) 0 =
      (A ++ b :: a :: C).getD j 0 := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1
    simp
  · subst h2
    simp
  · obtain h | h := lt_or_ge j A.length
    · simp [List.getElem?_append_left h]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
      simp [List.getElem?_append_right h]

namespace Undotted

variable {A A' B B' V X Y Z : Undotted} {v w : TangleB.FT} {F : v ⟶ w}

/-- What is drawn does not depend on how the ends are grouped. -/
theorem drawsClass_congr (hA : A = A') (hB : B = B') {T : A ⟶ B} {T' : A' ⟶ B'} (h : HEq T T') :
    DrawsClass T F ↔ DrawsClass T' F := by
  subst hA hB
  rw [eq_of_heq h]

/-- A morphism does not change when it is composed with an equality of objects. -/
theorem eqToHom_comp_heq' (h : A = A') (T : A' ⟶ B) : HEq (eqToHom h ≫ T) T :=
  (eqToHom_comp_heq_iff _ _ _).2 HEq.rfl

/-- Strands on the right, in two parts. -/
theorem whiskerRight_tensor_heq (f : A ⟶ B) : HEq (f ▷ (X ⊗ Y)) (f ▷ X ▷ Y) := by
  rw [MonoidalCategory.whiskerRight_tensor, PROB.Presented.associator_eq,
    PROB.Presented.associator_eq, eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)

/-- Strands on both sides. -/
theorem whisker_assoc_heq (f : A ⟶ B) : HEq ((X ◁ f) ▷ Y) (X ◁ f ▷ Y) := by
  rw [MonoidalCategory.whisker_assoc, PROB.Presented.associator_eq,
    PROB.Presented.associator_eq, eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)

/-- Morphisms that are equal up to the names of their ends remain so with an object on their left.
-/
theorem whiskerLeft_congr (hA : A = A') (hB : B = B') {f : A ⟶ B} {f' : A' ⟶ B'} (h : HEq f f') :
    HEq (X ◁ f) (X ◁ f') := by
  subst hA hB
  rw [eq_of_heq h]

/-- Morphisms that are equal up to the names of their ends remain so with an object on their right.
-/
theorem whiskerRight_congr (hA : A = A') (hB : B = B') {f : A ⟶ B} {f' : A' ⟶ B'} (h : HEq f f') :
    HEq (f ▷ X) (f' ▷ X) := by
  subst hA hB
  rw [eq_of_heq h]

/-- The rows of ends beside the states of a list. -/
theorem withStates_eq (P M : Undotted) (l : List ℕ) :
    withStates legs (P ⊗ M) l = P ⊗ M ⊗ withStates legs (𝟙_ Undotted) l := by
  have h : ∀ A : Undotted, (withStates legs A l).rank = A.rank + 2 * l.sum :=
    fun A => NormalForm.rank_withStates A.rank l
  refine PROB.Presented.ext ((h _).trans ?_)
  change P.rank + M.rank + _ = P.rank + (M.rank + (withStates legs (𝟙_ Undotted) l).rank)
  rw [h]
  change _ = P.rank + (M.rank + (0 + _))
  omega

/-- Two neighbours that change places, beside the states of a list. -/
theorem withStatesMap_exchange_heq (P M N : Undotted) (l : List ℕ) :
    HEq (withStatesMap (Q := legs) (exchange P M N).hom l)
      (P ◁ (β_ M N).hom ▷ withStates legs (𝟙_ Undotted) l) := by
  have hr : ∀ A : Undotted, A ⊗ 𝟙_ Undotted = A := fun A =>
    PROB.Presented.ext (Nat.add_zero A.rank)
  induction l with
  | nil =>
    have h1 : HEq (exchange P M N).hom (P ◁ (β_ M N).hom) := by
      simp only [exchange, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        PROB.Presented.associator_eq, eqToIso.hom, eqToIso.inv]
      exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)
    have h2 : HEq ((β_ M N).hom ▷ 𝟙_ Undotted) (β_ M N).hom := by
      rw [MonoidalCategory.whiskerRight_id, PROB.Presented.rightUnitor_eq,
        PROB.Presented.rightUnitor_eq, eqToIso.hom, eqToIso.inv]
      exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)
    exact h1.trans (whiskerLeft_congr (hr _) (hr _) h2).symm
  | cons i l ih =>
    have hA : ∀ M N : Undotted, withStates legs ((P ⊗ M) ⊗ N) l =
        P ⊗ (M ⊗ N) ⊗ withStates legs (𝟙_ Undotted) l := fun M N => by
      have h : (P ⊗ M) ⊗ N = P ⊗ (M ⊗ N) := PROB.Presented.ext (Nat.add_assoc _ _ _)
      rw [h, withStates_eq]
    have hB : ∀ X Y Z : Undotted, (X ⊗ Y) ⊗ Z = X ⊗ Y ⊗ Z := fun X Y Z =>
      PROB.Presented.ext (Nat.add_assoc _ _ _)
    exact (whiskerRight_congr (hA _ _) (hA _ _) ih).trans ((whisker_assoc_heq _).trans
      (whiskerLeft_congr (hB _ _ _) (hB _ _ _) (whiskerRight_tensor_heq _).symm))

end Undotted

open TangleB in
/-- **Neighbouring handles change places.** -/
theorem NormalForm.alike_exchange {s t : ℕ} (l l' : List ℕ) (m n : ℕ)
    (T : withStates legs ((withStates legs (bundle (2 * s)) l ⊗ legs n) ⊗ legs m) l' ⟶
      bundle (2 * t)) :
    Alike (s := s) (t := t)
      (((((row _ l).state m).state n).post (exchange _ (legs m) (legs n)).hom).onto l' |>.post T)
      ((((row _ l).state n).state m).onto l' |>.post T) := by
  let x : NormalForm (2 * s) (2 * t) :=
    (((((row _ l).state m).state n).post (exchange _ (legs m) (legs n)).hom).onto l').post T
  let y : NormalForm (2 * s) (2 * t) := (((row _ l).state n).state m).onto l' |>.post T
  have hx : x.states = l' ++ n :: m :: l := Form.onto_states _ _
  have hy : y.states = l' ++ m :: n :: l := Form.onto_states _ _
  obtain ⟨a, c, S, hT, hS, hw⟩ := NormalForm.exists_isPlaced (s := s) (t := t) y
  have hi : l.length + 1 < y.states.length := by
    rw [hy]
    simp
    omega
  obtain ⟨S', L, B, K, R, ε₀, hε₀, hL, hB, hK, hword, hcl, hiso⟩ := exists_exchange hS hw hi
  -- the numbers of strands
  have hyr : y.states.reverse = l.reverse ++ n :: m :: l'.reverse := by
    rw [hy]
    simp
  have hxr : x.states.reverse = l.reverse ++ m :: n :: l'.reverse := by
    rw [hx]
    simp
  have hleg : x.legNumber = y.legNumber ∘ Equiv.swap l.length (l.length + 1) := by
    funext j
    have h := getD_append_swap l.reverse l'.reverse n m j
    rw [List.length_reverse] at h
    rw [Function.comp_apply, legNumber, legNumber, hxr, hyr, h]
  have hn : y.legNumber l.length = n := by
    rw [legNumber, hyr, ← List.length_reverse]
    simp
  have hm : y.legNumber (l.length + 1) = m := by
    rw [legNumber, hyr, ← List.length_reverse]
    simp
  have hl : ∑ j : Fin l.length, y.legNumber j = l.sum := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      (sum_legNumber (⟨l, 𝟙 _⟩ : NormalForm 0 (withStates legs (bundle 0) l).rank))
    rw [legNumber, legNumber, hyr]
    simp [List.getElem?_append_left (l₁ := l.reverse) (by simp : (j : ℕ) < l.reverse.length)]
  rw [hl] at hL
  rw [hn] at hB
  rw [hm] at hK
  have hR : R.length = 2 * l'.sum := by
    have h := hT.length_botWord
    rw [hword, rank_withStates, hy] at h
    simp only [List.length_append, List.sum_append, List.sum_cons] at h
    omega
  -- the undotted tangles
  have hf := FramedHom.isClassOf_mk S (v := L ++ (B ++ (K ++ R))) ⟨hword, rfl⟩
  have hF := hT.drawsClass (v := FT.of _) (w := FT.of _) hf
  have hE := drawsClass_braidSlabs L K B R
  have hid : ∀ p q : ℕ, ∃ h, (((row (2 * s) l).state p).state q).hom = eqToHom h := fun p q =>
    ⟨rfl, (congrArg (· ▷ legs q) (id_whiskerRight _ (legs p))).trans (id_whiskerRight _ _)⟩
  obtain ⟨ey, hey⟩ := Form.exists_onto_hom_eq _ (hid n m) l'
  obtain ⟨ex, hex⟩ := Form.exists_onto_hom_eq _ (hid m n) l'
  have hT' : DrawsClass T _ := (drawsClass_congr ey rfl (T := y.hom) ((heq_of_eq
    (congrArg (· ≫ T) hey)).trans (eqToHom_comp_heq' _ _))).1 hF
  have h1 : bundle L.length = withStates legs (bundle (2 * s)) l :=
    PROB.Presented.ext ((rank_withStates _ _).trans (by rw [hL, mul_add])).symm
  have h2 : bundle K.length = legs m := PROB.Presented.ext (by rw [hK, two_mul]; rfl)
  have h3 : bundle B.length = legs n := PROB.Presented.ext (by rw [hB, two_mul]; rfl)
  have h4 : bundle R.length = withStates legs (𝟙_ Undotted) l' :=
    PROB.Presented.ext ((rank_withStates 0 _).trans (by rw [hR, zero_add])).symm
  rw [h1, h2, h3, h4] at hE
  have hA : ∀ P M N : Undotted, withStates legs ((P ⊗ M) ⊗ N) l' =
      P ⊗ (M ⊗ N) ⊗ withStates legs (𝟙_ Undotted) l' := fun P M N => by
    have h : (P ⊗ M) ⊗ N = P ⊗ (M ⊗ N) := PROB.Presented.ext (Nat.add_assoc _ _ _)
    rw [h, withStates_eq]
  have hD := (drawsClass_congr (hA _ _ _) (hA _ _ _) (withStatesMap_exchange_heq _ _ _ l')).2 hE
  have hS' : Draws x.hom S' := by
    have hx' : x = (((((row (2 * s) l).state m).state n).onto l').post (withStatesMap
        (exchange (withStates legs (bundle (2 * s)) l) (legs m) (legs n)).hom l')).post T :=
      congrArg (fun x => Form.post x T) (Form.onto_post _ _ _)
    rw [hx']
    refine DrawsClass.draws ((drawsClass_congr ex rfl ?_).2 (hD.comp hT')) (hcl _ _ hf)
    refine (heq_of_eq ((congrArg (fun f => (f ≫ _) ≫ T) hex).trans (Category.assoc _ _ _))).trans ?_
    exact eqToHom_comp_heq' _ _
  obtain ⟨ε₁, hε₁, hthin⟩ := exists_isThin hS.hasBlackboardEnds
  have hε := hthin (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_right _ _)
  obtain ⟨W, hW, htr⟩ := hS.exists_isBuiltFrom hε
  obtain ⟨W', hWW', hW'⟩ := hiso W _ hW hε (min_le_left _ _) htr
  refine ⟨W', W, ⟨a, c, S', hS', ?_⟩, ⟨a, c, S, hT, hW⟩, .symm _ _ (.rel _ _ (Or.inl hWW'))⟩
  rw [← hleg] at hW'
  have hlen : x.states.length = y.states.length := by
    rw [hx, hy]
    simp
  exact hlen ▸ hW'

end FurtherNotions.KirbyHandles
