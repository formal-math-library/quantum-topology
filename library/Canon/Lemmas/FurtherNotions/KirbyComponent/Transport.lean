/-
The parallels of a marked arc of any form are the parallels of a monotone strand.
-/
import Canon.Lemmas.FurtherNotions.KirbyComponent.Place

/-!
# Slides over arcs of any form

A marked arc from the bottom to the top of a diagram may turn, cross itself and pass through dotted
unknots.  A bundle slides over its closure from the lower to the upper end: the coupon of the slide
enters each part of the diagram at one end of the arc, leaves it at the other end of the same strand
and leaves a single strand behind.  So the bundle in place of the arc is a bundle slid over the
closure of the arc, as for arcs without turns.

## Main results

* `FurtherNotions.KirbyComponent.Coloured.leaves`: the coupon runs along a marked strand.
* `FurtherNotions.KirbyComponent.Coloured.IsConnected.isArcFamily`: the parallels of a marked arc are
  the parallels of a monotone marked strand.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyComponent

open Kirby Kirby.KirbyTangleCat

/-- Every row is a row with fewer marked ends of itself, in the weak sense. -/
theorem Ends.Le.refl (u : Ends) : u.Le u := by
  induction u with
  | plain a => exact .plain a
  | single c => exact .single le_rfl
  | append u v hu hv => exact .append hu hv

/-- To have fewer marked ends is a transitive relation. -/
theorem Ends.Le.trans {u v w : Ends} (h : u.Le v) (h' : v.Le w) : u.Le w := by
  induction h generalizing w with
  | plain a => exact h'
  | single hc =>
    cases h' with
    | single hc' => exact .single (hc.trans hc')
  | append _ _ ih ih' =>
    cases h' with
    | append h h' => exact .append (ih h) (ih' h')

/-- Every diagram is a diagram with fewer marked components of itself, in the weak sense. -/
theorem Coloured.Le.refl {u v : Ends} (D : Coloured u v) : D.Le D := by
  induction D with
  | strands h => exact .strands h h (.refl _) (.refl _)
  | comp f g hf hg => exact .comp hf hg
  | tensor f g hf hg => exact .tensor hf hg
  | crossing u v => exact .crossing (.refl _) (.refl _)
  | crossingInv u v => exact .crossingInv (.refl _) (.refl _)
  | cup c => exact .cup le_rfl
  | cap c => exact .cap le_rfl
  | ring u => exact .ring (.refl _)

namespace Place

/-- If the end at the coupon is marked in the second row, the first row has fewer marked ends. -/
theorem le_of_false {u v : Ends} (p : Place false u v) : u.Le v := by
  induction p with
  | here => exact .single (Bool.false_le _)
  | left p v ih => exact .append ih (.refl v)
  | right u p ih => exact .append (.refl u) ih

/-- If the end at the coupon is marked in the first row, the second row has fewer marked ends. -/
theorem le_of_true {u v : Ends} (p : Place true u v) : v.Le u := by
  induction p with
  | here => exact .single (Bool.false_le _)
  | left p v ih => exact .append ih (.refl v)
  | right u p ih => exact .append (.refl u) ih

/-- If the end at the coupon is marked in the second row, this row has one marked end more. -/
theorem marks_of_false {u v : Ends} (p : Place false u v) : u.marks + 1 = v.marks := by
  induction p with
  | here => rfl
  | left p v ih => simp only [Ends.marks]; omega
  | right u p ih => simp only [Ends.marks]; omega

/-- If the end at the coupon is marked in the first row, this row has one marked end more. -/
theorem marks_of_true {u v : Ends} (p : Place true u v) : v.marks + 1 = u.marks := by
  induction p with
  | here => rfl
  | left p v ih => simp only [Ends.marks]; omega
  | right u p ih => simp only [Ends.marks]; omega

end Place

/-- An entry of two lists in a row lies in the first or in the second list. -/
theorem append_eq_append_cons {l l' l₁ l₂ : List Bool} {c : Bool} (h : l ++ l' = l₁ ++ c :: l₂) :
    (∃ m, l = l₁ ++ c :: m ∧ l₂ = m ++ l') ∨ ∃ m, l' = m ++ c :: l₂ ∧ l₁ = l ++ m := by
  obtain ⟨m, h₁, h₂⟩ | ⟨m, h₁, h₂⟩ := List.append_eq_append_iff.1 h
  · exact Or.inr ⟨m, h₂, h₁⟩
  · cases m with
    | nil => exact Or.inr ⟨[], by simpa using h₂.symm, by simpa using h₁.symm⟩
    | cons d m =>
      simp only [List.cons_append, List.cons.injEq] at h₂
      exact Or.inl ⟨m, by rw [h₁, h₂.1], h₂.2⟩

/-- The coupon can stand at each marked end of a row, on either side. -/
theorem exists_place (u : Ends) : ∀ {l₁ l₂ : List Bool}, u.colours = l₁ ++ true :: l₂ →
    (∃ (v : Ends) (p : Place false v u), p.before = l₁ ∧ p.after = l₂) ∧
      ∃ (v : Ends) (p : Place true u v), p.before = l₁ ∧ p.after = l₂ := by
  induction u with
  | plain a =>
    intro l₁ l₂ h
    have h' : true ∈ List.replicate a false := by
      rw [show List.replicate a false = _ from h]
      simp
    simp at h'
  | single c =>
    intro l₁ l₂ h
    cases l₁ with
    | nil =>
      simp only [Ends.colours, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨_, .here, rfl, rfl⟩, _, .here, rfl, rfl⟩
    | cons d l => simp [Ends.colours] at h
  | append u v hu hv =>
    intro l₁ l₂ h
    obtain ⟨m, h', rfl⟩ | ⟨m, h', rfl⟩ := append_eq_append_cons h
    · obtain ⟨⟨u₁, p, e₁, e₂⟩, u₂, q, e₃, e₄⟩ := hu h'
      exact ⟨⟨_, .left p v, e₁, congrArg (· ++ v.colours) e₂⟩,
        _, .left q v, e₃, congrArg (· ++ v.colours) e₄⟩
    · obtain ⟨⟨v₁, p, e₁, e₂⟩, v₂, q, e₃, e₄⟩ := hv h'
      exact ⟨⟨_, .right u p, congrArg (u.colours ++ ·) e₁, e₂⟩,
        _, .right u q, congrArg (u.colours ++ ·) e₃, e₄⟩

/-- The coupon stands at the top or at the bottom of a diagram, which has fewer marked strands than
`D`. -/
def Leaves {u v u' v' : Ends} (D : Coloured u v)
    (F : ∀ A : KirbyTangleCat, u'.obj A ⊗ (strand ⊗ A) ⟶ v'.obj A) : Prop :=
  (∃ (w : Ends) (E : Coloured u' w) (q : Place false w v'), E.Le D ∧
    ∀ A, F A = E.value A ▷ (strand ⊗ A) ≫ q.coupon A) ∨
  ∃ (w : Ends) (E : Coloured w v') (q : Place true u' w), E.Le D ∧
    ∀ A, F A = q.coupon A ≫ E.value A

/-- That the coupon leaves a diagram depends on the values of the family alone. -/
theorem Leaves.congr {u v u' v' : Ends} {D : Coloured u v}
    {F G : ∀ A : KirbyTangleCat, u'.obj A ⊗ (strand ⊗ A) ⟶ v'.obj A} (h : Leaves D F)
    (e : ∀ A, G A = F A) : Leaves D G :=
  (funext e : G = F) ▸ h

/-- The coupon goes to and fro between a diagram and the one on top of it. -/
theorem leaves_comp {u v w u' w' : Ends} {f : Coloured u v} {g : Coloured v w}
    (hf : ∀ {v₀ v₁ : Ends} (f₀ : Coloured u' v₀) (q : Place true v₀ v₁), f₀.Le f →
      Leaves f fun A => f₀.value A ▷ (strand ⊗ A) ≫ q.coupon A)
    (hg : ∀ {v₀ v₁ : Ends} (q : Place false v₁ v₀) (g₀ : Coloured v₀ w'), g₀.Le g →
      Leaves g fun A => q.coupon A ≫ g₀.value A) (n : ℕ) :
    ∀ {b : Bool} {v₀ v₁ : Ends} (f₀ : Coloured u' v₀) (q : Place b v₀ v₁) (g₀ : Coloured v₁ w'),
      f₀.Le f → g₀.Le g → v₀.marks + v₁.marks = n →
        Leaves (f.comp g) fun A => f₀.value A ▷ (strand ⊗ A) ≫ q.coupon A ≫ g₀.value A := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b v₀ v₁ f₀ q g₀ hf₀ hg₀ hn
    cases b with
    | false =>
      have hq := q.marks_of_false
      obtain ⟨t, E, r, hE, e⟩ | ⟨t, E, r, hE, e⟩ := hg q g₀ hg₀
      · exact Or.inl ⟨t, f₀.comp E, r, .comp hf₀ hE, fun A =>
          (congrArg (f₀.value A ▷ (strand ⊗ A) ≫ ·) (e A)).trans (comp_whiskerRight_assoc ..).symm⟩
      · have hr := r.marks_of_true
        exact (ih (v₀.marks + t.marks) (by omega) f₀ r E hf₀ hE rfl).congr fun A =>
          congrArg (f₀.value A ▷ (strand ⊗ A) ≫ ·) (e A)
    | true =>
      have hq := q.marks_of_true
      obtain ⟨t, E, r, hE, e⟩ | ⟨t, E, r, hE, e⟩ := hf f₀ q hf₀
      · have hr := r.marks_of_false
        refine (ih (t.marks + v₁.marks) (by omega) E r g₀ hE hg₀ rfl).congr fun A => ?_
        have e' := e A =≫ g₀.value A
        simpa only [Category.assoc] using e'
      · refine Or.inr ⟨t, E.comp g₀, r, .comp hE hg₀, fun A => ?_⟩
        have e' := e A =≫ g₀.value A
        simp only [Category.assoc] at e'
        exact e'

section Tensor

variable {u v u' v' u₀ v₀ u₀' v₀' : Ends} {f : Coloured u v} {g : Coloured u' v'}

/-- The coupon that leaves the left one of two diagrams leaves both, the other one being plain. -/
theorem Leaves.tensor_left {F : ∀ A : KirbyTangleCat, u₀.obj A ⊗ (strand ⊗ A) ⟶ v₀.obj A}
    (h : Leaves f F) {g₀ : Coloured u₀' v₀'} (hg : g₀.Le g) :
    Leaves (f.tensor g) (u' := u₀.append u₀') (v' := v₀.append v₀') fun A =>
      passStrand (β_ (u₀'.obj A) (strand ⊗ A)).hom (F A) ≫ v₀.obj A ◁ g₀.value A := by
  obtain ⟨w, E, r, hE, e⟩ | ⟨w, E, r, hE, e⟩ := h
  · exact Or.inl ⟨_, E.tensor g₀, r.left v₀', .tensor hE hg, fun A =>
      (congrArg (passStrand _ · ≫ _) (e A)).trans (tensorHom_comp_passStrand _ _ _)⟩
  · exact Or.inr ⟨_, E.tensor g₀, r.left u₀', .tensor hE hg, fun A =>
      (congrArg (passStrand _ · ≫ _) (e A)).trans (passStrand_comp_tensorHom _ _ _)⟩

/-- The coupon that leaves the right one of two diagrams leaves both, the other one being plain. -/
theorem Leaves.tensor_right {F : ∀ A : KirbyTangleCat, u₀'.obj A ⊗ (strand ⊗ A) ⟶ v₀'.obj A}
    (h : Leaves g F) {f₀ : Coloured u₀ v₀} (hf : f₀.Le f) :
    Leaves (f.tensor g) (u' := u₀.append u₀') (v' := v₀.append v₀') fun A =>
      (f₀.value A ▷ u₀'.obj A) ▷ (strand ⊗ A) ≫ onLast (v₀.obj A) (F A) := by
  obtain ⟨w, E, r, hE, e⟩ | ⟨w, E, r, hE, e⟩ := h
  · exact Or.inl ⟨_, f₀.tensor E, .right v₀ r, .tensor hf hE, fun A =>
      (congrArg (_ ≫ onLast _ ·) (e A)).trans (tensorHom_comp_onLast _ _ _)⟩
  · exact Or.inr ⟨_, f₀.tensor E, .right u₀ r, .tensor hf hE, fun A =>
      (congrArg (_ ≫ onLast _ ·) (e A)).trans (onLast_comp_tensorHom _ _ _)⟩

end Tensor

/-- Isomorphisms at both ends of a square may be reversed. -/
theorem whiskerRight_inv_comp {P P' Q Q' Z : KirbyTangleCat} (i : P ≅ P') (j : Q ≅ Q')
    {f : P ⊗ Z ⟶ Q} {g : P' ⊗ Z ⟶ Q'} (h : f ≫ j.hom = i.hom ▷ Z ≫ g) :
    g ≫ j.inv = i.inv ▷ Z ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, h, ← comp_whiskerRight_assoc]
  simp

/-- The coupon enters a diagram at a marked end, from below or from above, runs along the marked
strand and leaves it unmarked. -/
theorem Coloured.leaves {u v : Ends} (D : Coloured u v) : ∀ {u₀ v₀ : Ends} (D₀ : Coloured u₀ v₀),
    D₀.Le D → (∀ {u₁ : Ends} (p : Place false u₁ u₀), Leaves D fun A => p.coupon A ≫ D₀.value A) ∧
      ∀ {v₁ : Ends} (p : Place true v₀ v₁),
        Leaves D fun A => D₀.value A ▷ (strand ⊗ A) ≫ p.coupon A := by
  induction D with
  | strands h =>
    intro u₀ v₀ D₀ hD
    cases hD with
    | strands h₀ _ hu hv =>
      refine ⟨fun {u₁} p => ?_, fun {v₁} p => ?_⟩
      · obtain ⟨⟨v₁, q, e₁, e₂⟩, -⟩ := exists_place _ (h₀.symm.trans p.colours_target)
        have h₁ : u₁.colours = v₁.colours := by rw [p.colours_source, q.colours_source, e₁, e₂]
        exact Or.inl ⟨v₁, .strands h₁, q, .strands _ _ (p.le_of_false.trans hu)
          (q.le_of_false.trans hv), fun A => p.coupon_comp_strands A q e₁.symm e₂.symm h₁ h₀⟩
      · obtain ⟨-, u₁, q, e₁, e₂⟩ := exists_place _ (h₀.trans p.colours_source)
        have h₁ : u₁.colours = v₁.colours := by rw [p.colours_target, q.colours_target, e₁, e₂]
        exact Or.inr ⟨u₁, .strands h₁, q, .strands _ _ (q.le_of_true.trans hu)
          (p.le_of_true.trans hv), fun A => (q.coupon_comp_strands A p e₁ e₂ h₀ h₁).symm⟩
  | comp f g hf hg =>
    intro u₀ v₀ D₀ hD
    cases hD with
    | @comp _ w₀ _ _ _ _ f₀ g₀ _ _ hf₀ hg₀ =>
      have h : ∀ {b : Bool} {u₁ w w' v₁ : Ends} (f₁ : Coloured u₁ w) (q : Place b w w')
          (g₁ : Coloured w' v₁), f₁.Le f → g₁.Le g →
            Leaves (f.comp g) fun A => f₁.value A ▷ (strand ⊗ A) ≫ q.coupon A ≫ g₁.value A := by
        intro b u₁ w w' v₁ f₁ q g₁ h h'
        exact leaves_comp (fun f₀ q h => (hf f₀ h).2 q) (fun q g₀ h => (hg g₀ h).1 q) _ f₁ q g₁ h h'
          rfl
      refine ⟨fun {u₁} p => ?_, fun {v₁} p => ?_⟩
      · obtain ⟨w, E, q, hE, e⟩ | ⟨w, E, q, hE, e⟩ := (hf f₀ hf₀).1 p
        · exact (h E q g₀ hE hg₀).congr fun A => (reassoc_of% (e A)) (g₀.value A)
        · exact Or.inr ⟨w, E.comp g₀, q, .comp hE hg₀, fun A => (reassoc_of% (e A)) (g₀.value A)⟩
      · have e' (A : KirbyTangleCat) := comp_whiskerRight_assoc (f₀.value A) (g₀.value A)
          (strand ⊗ A) (p.coupon A)
        obtain ⟨w, E, q, hE, e⟩ | ⟨w, E, q, hE, e⟩ := (hg g₀ hg₀).2 p
        · exact Or.inl ⟨w, f₀.comp E, q, .comp hf₀ hE, fun A => (e' A).trans
            ((congrArg (f₀.value A ▷ _ ≫ ·) (e A)).trans (comp_whiskerRight_assoc ..).symm)⟩
        · exact (h f₀ q E hf₀ hE).congr fun A =>
            (e' A).trans (congrArg (f₀.value A ▷ _ ≫ ·) (e A))
  | tensor f g hf hg =>
    intro u₀ v₀ D₀ hD
    cases hD with
    | @tensor _ _ _ _ _ _ _ _ f₀ g₀ _ _ hf₀ hg₀ =>
      refine ⟨fun {u₁} p => ?_, fun {v₁} p => ?_⟩
      · cases p with
        | left p w =>
          exact (((hf f₀ hf₀).1 p).tensor_left hg₀).congr fun A =>
            (passStrand_comp_tensorHom (p.coupon A) (f₀.value A) (g₀.value A)).symm
        | right w p =>
          exact (((hg g₀ hg₀).1 p).tensor_right hf₀).congr fun A =>
            (onLast_comp_tensorHom (f₀.value A) (p.coupon A) (g₀.value A)).symm
      · cases p with
        | left p w =>
          exact (((hf f₀ hf₀).2 p).tensor_left hg₀).congr fun A =>
            (tensorHom_comp_passStrand (f₀.value A) (p.coupon A) (g₀.value A)).symm
        | right w p =>
          exact (((hg g₀ hg₀).2 p).tensor_right hf₀).congr fun A =>
            (tensorHom_comp_onLast (f₀.value A) (g₀.value A) (p.coupon A)).symm
  | crossing u v =>
    intro u₀ v₀ D₀ hD
    cases hD with
    | crossing hu hv =>
      refine ⟨fun {u₁} p => ?_, fun {v₁} p => ?_⟩
      · cases p with
        | left p w =>
          exact Or.inl ⟨_, .crossing _ _, .right _ p, .crossing (p.le_of_false.trans hu) hv,
            fun A => (p.isCarried_coupon A).passStrand_comp_braiding _⟩
        | right w p =>
          exact Or.inl ⟨_, .crossing _ _, .left p _, .crossing hu (p.le_of_false.trans hv),
            fun A => onLast_comp_braiding _⟩
      · cases p with
        | left p w =>
          exact Or.inr ⟨_, .crossing _ _, .right _ p, .crossing hu (p.le_of_true.trans hv),
            fun A => (onLast_comp_braiding _).symm⟩
        | right w p =>
          exact Or.inr ⟨_, .crossing _ _, .left p _, .crossing (p.le_of_true.trans hu) hv,
            fun A => ((p.isCarried_coupon A).passStrand_comp_braiding _).symm⟩
  | crossingInv u v =>
    intro u₀ v₀ D₀ hD
    cases hD with
    | crossingInv hu hv =>
      refine ⟨fun {u₁} p => ?_, fun {v₁} p => ?_⟩
      · cases p with
        | left p w =>
          exact Or.inl ⟨_, .crossingInv _ _, .right _ p, .crossingInv hu (p.le_of_false.trans hv),
            fun A => whiskerRight_inv_comp _ _ (onLast_comp_braiding _)⟩
        | right w p =>
          exact Or.inl ⟨_, .crossingInv _ _, .left p _, .crossingInv (p.le_of_false.trans hu) hv,
            fun A => whiskerRight_inv_comp _ _
              ((p.isCarried_coupon A).passStrand_comp_braiding _)⟩
      · cases p with
        | left p w =>
          exact Or.inr ⟨_, .crossingInv _ _, .right _ p, .crossingInv (p.le_of_true.trans hu) hv,
            fun A => (whiskerRight_inv_comp _ _
              ((p.isCarried_coupon A).passStrand_comp_braiding _)).symm⟩
        | right w p =>
          exact Or.inr ⟨_, .crossingInv _ _, .left p _, .crossingInv hu (p.le_of_true.trans hv),
            fun A => (whiskerRight_inv_comp _ _ (onLast_comp_braiding _)).symm⟩
  | cup c =>
    intro u₀ v₀ D₀ hD
    cases hD with
    | cup hc =>
      refine ⟨fun {u₁} p => (by cases p), fun {v₁} p => ?_⟩
      cases p with
      | left p w =>
        cases p
        exact Or.inl ⟨_, .cup false, .right _ .here, .cup (Bool.false_le _),
          fun A => (isMate_joint' A).cupAt_comp.symm⟩
      | right w p =>
        cases p
        exact Or.inl ⟨_, .cup false, .left .here _, .cup (Bool.false_le _),
          fun A => (isMate_joint A).cupAt_comp⟩
  | cap c =>
    intro u₀ v₀ D₀ hD
    cases hD with
    | cap hc =>
      refine ⟨fun {u₁} p => ?_, fun {v₁} p => (by cases p)⟩
      cases p with
      | left p w =>
        cases p
        exact Or.inr ⟨_, .cap false, .right _ .here, .cap (Bool.false_le _),
          fun A => (isMate_joint' A).comp_capAt.symm⟩
      | right w p =>
        cases p
        exact Or.inr ⟨_, .cap false, .left .here _, .cap (Bool.false_le _),
          fun A => (isMate_joint A).comp_capAt⟩
  | ring u =>
    intro u₀ v₀ D₀ hD
    cases hD with
    | ring hu =>
      exact ⟨fun p => Or.inl ⟨_, .ring _, p, .ring (p.le_of_false.trans hu), fun A =>
          (p.isCarried_coupon A).comp_ringAt⟩,
        fun p => Or.inr ⟨_, .ring _, p, .ring (p.le_of_true.trans hu), fun A =>
          (p.isCarried_coupon A).comp_ringAt.symm⟩⟩

section Unmarked

/-- An end that is not marked has width one for any number of parallels. -/
theorem cond_eq {c c' : Bool} (k : ℕ) (h : c.toNat = 0) : cond c k 1 = cond c' 1 1 := by
  cases c <;> cases c' <;> simp_all

/-- A row without marked ends has the width of each row that differs from it in marked ends. -/
theorem Ends.Le.width_eq {u v : Ends} (h : u.Le v) (k : ℕ) (h₀ : u.marks = 0) :
    u.width k = v.width 1 := by
  induction h with
  | plain a => rfl
  | single hc => exact cond_eq k h₀
  | append _ _ ih ih' =>
    simp only [Ends.marks, Nat.add_eq_zero_iff] at h₀
    exact congrArg₂ (· + ·) (ih h₀.1) (ih' h₀.2)

/-- Diagrams of a family for equal indices are equal in the heterogeneous sense. -/
theorem heq_of_width {s t : ℕ → ℕ} (F : ∀ a, KirbyDiagram (s a) (t a)) {a b : ℕ} (h : a = b) :
    HEq (F a) (F b) := by
  subst h
  rfl

/-- Parallel strands between equal numbers of ends are equal in the heterogeneous sense. -/
theorem heq_strands {u v u' v' : ℕ} (hu : u = u') (hv : v = v') (h : u = v) (h' : u' = v') :
    HEq (KirbyDiagram.strands h) (KirbyDiagram.strands h') := by
  subst hu hv
  rfl

/-- Stacks of equal diagrams are equal in the heterogeneous sense. -/
theorem heq_comp {u v w u' v' w' : ℕ} (hu : u = u') (hv : v = v') (hw : w = w')
    {f : KirbyDiagram u v} {f' : KirbyDiagram u' v'} {g : KirbyDiagram v w}
    {g' : KirbyDiagram v' w'} (h : HEq f f') (h' : HEq g g') : HEq (f.comp g) (f'.comp g') := by
  subst hu hv hw h h'
  rfl

/-- Equal diagrams side by side are equal in the heterogeneous sense. -/
theorem heq_tensor {a b c d a' b' c' d' : ℕ} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') {f : KirbyDiagram a b} {f' : KirbyDiagram a' b'} {g : KirbyDiagram c d}
    {g' : KirbyDiagram c' d'} (h : HEq f f') (h' : HEq g g') :
    HEq (f.tensor g) (f'.tensor g') := by
  subst ha hb hc hd h h'
  rfl

/-- Without marked strands the number of parallels does not matter. -/
theorem Coloured.Le.heq_realize {u v u' v' : Ends} {E : Coloured u v} {D : Coloured u' v'}
    (h : E.Le D) (k : ℕ) (h₀ : E.marks = 0) : HEq (E.realize k) (D.realize 1) := by
  induction h with
  | strands _ _ hu hv =>
    simp only [Coloured.marks, Nat.add_eq_zero_iff] at h₀
    exact heq_strands (hu.width_eq k h₀.1) (hv.width_eq k h₀.2) _ _
  | @comp u v w _ _ _ f g _ _ hf hg ih ih' =>
    simp only [Coloured.marks, Nat.add_eq_zero_iff] at h₀
    have hu : u.marks = 0 := Nat.le_zero.1 (h₀.1 ▸ f.marks_bottom_le)
    have hv : v.marks = 0 := Nat.le_zero.1 (h₀.1 ▸ f.marks_top_le)
    have hw : w.marks = 0 := Nat.le_zero.1 (h₀.2 ▸ g.marks_top_le)
    exact heq_comp (hf.bottom.width_eq k hu) (hf.top.width_eq k hv) (hg.top.width_eq k hw)
      (ih h₀.1) (ih' h₀.2)
  | @tensor u v w x _ _ _ _ f g _ _ hf hg ih ih' =>
    simp only [Coloured.marks, Nat.add_eq_zero_iff] at h₀
    have hu : u.marks = 0 := Nat.le_zero.1 (h₀.1 ▸ f.marks_bottom_le)
    have hv : v.marks = 0 := Nat.le_zero.1 (h₀.1 ▸ f.marks_top_le)
    have hw : w.marks = 0 := Nat.le_zero.1 (h₀.2 ▸ g.marks_bottom_le)
    have hx : x.marks = 0 := Nat.le_zero.1 (h₀.2 ▸ g.marks_top_le)
    exact heq_tensor (hf.bottom.width_eq k hu) (hf.top.width_eq k hv) (hg.bottom.width_eq k hw)
      (hg.top.width_eq k hx) (ih h₀.1) (ih' h₀.2)
  | crossing hu hv =>
    simp only [Coloured.marks, Ends.marks, Nat.add_eq_zero_iff] at h₀
    exact (heq_of_width (KirbyDiagram.crossing · _) (hu.width_eq k h₀.1.1)).trans
      (heq_of_width (KirbyDiagram.crossing _) (hv.width_eq k h₀.1.2))
  | crossingInv hu hv =>
    simp only [Coloured.marks, Ends.marks, Nat.add_eq_zero_iff] at h₀
    exact (heq_of_width (KirbyDiagram.crossingInv · _) (hu.width_eq k h₀.1.2)).trans
      (heq_of_width (KirbyDiagram.crossingInv _) (hv.width_eq k h₀.1.1))
  | cup hc =>
    simp only [Coloured.marks, Ends.marks, Nat.add_eq_zero_iff] at h₀
    exact heq_of_width KirbyDiagram.nestedCup (cond_eq k h₀.2.1)
  | cap hc =>
    simp only [Coloured.marks, Ends.marks, Nat.add_eq_zero_iff] at h₀
    exact heq_of_width KirbyDiagram.nestedCap (cond_eq k h₀.1.1)
  | ring hu =>
    simp only [Coloured.marks, Nat.add_eq_zero_iff] at h₀
    exact heq_of_width KirbyDiagram.ring (hu.width_eq k h₀.1)

end Unmarked

/-- A bundle that slides over a minimum is the bundle itself. -/
theorem cupOne_onLast_action (L A : KirbyTangleCat) :
    ((ρ_ L).inv ≫ L ◁ cupOne ≫ (α_ L strand strand).inv) ▷ A ≫ (α_ (L ⊗ strand) strand A).hom ≫
      onLast L ((α_ strand strand A).inv ≫ action A) = 𝟙 (L ⊗ A) :=
  calc _ = 𝟙 _ ⊗≫ L ◁ (cupOne ▷ A ≫ action A) ⊗≫ 𝟙 _ := by
        simp only [onLast]
        monoidal
    _ = _ := by
        rw [cupOne_action]
        monoidal

/-- A diagram that the coupon of a slide carries along is the bundle slid over the closure of the
arc. -/
theorem eq_familyLoop {L M A : KirbyTangleCat} {F : L ⊗ strand ⟶ M ⊗ strand} {G : L ⊗ A ⟶ M ⊗ A}
    (h : onLast L ((α_ strand strand A).inv ≫ action A) ≫ G =
      F ▷ (strand ⊗ A) ≫ onLast M ((α_ strand strand A).inv ≫ action A)) :
    G = familyLoop F A := by
  let := strandPairing
  have e := cupOne_onLast_action L A =≫ G
  simp only [Category.assoc, Category.id_comp] at e
  rw [h] at e
  rw [← e]
  simp only [familyLoop, LoopTurn.loopAct, LoopTurn.bendAt, onLast,
    show cupOne = η_ strand strand from rfl, action]
  monoidal

variable {a b : ℕ} {D : Coloured ((Ends.plain a).append (.single true))
  ((Ends.plain b).append (.single true))}

/-- The coupon runs along a marked arc. -/
theorem Coloured.IsConnected.transport (hD : D.IsConnected) (A : KirbyTangleCat) :
    onLast ⟨a⟩ ((α_ strand strand A).inv ≫ action A) ≫ D.value A =
      D.value strand ▷ (strand ⊗ A) ≫ onLast ⟨b⟩ ((α_ strand strand A).inv ≫ action A) := by
  obtain ⟨w, E, q, hE, e⟩ | ⟨w, E, q, -, -⟩ :=
    (D.leaves D (.refl D)).1 (Place.right (.plain a) (.here (b := false)))
  · cases q with
    | left q => cases q
    | right _ q =>
      cases q
      have h₀ : E.marks = 0 := by
        refine (hD E hE).resolve_right fun h => ?_
        obtain ⟨h, -⟩ := hE.eq_of_marks h.ge
        cases h
      have h : E.value A = D.value strand := congrArg homMk (eq_of_heq (hE.heq_realize A.ends h₀))
      exact (e A).trans (congrArg (· ▷ (strand ⊗ A) ≫ _) h)
  · cases q with
    | left q => cases q
    | right _ q => cases q

/-- The bundle slides over the closure of a marked arc of any form, and the closure cancels with the
dotted unknot. -/
theorem Coloured.IsConnected.value_eq (hD : D.IsConnected) (A : KirbyTangleCat) :
    D.value A = familyLoop (L := ⟨a⟩) (M := ⟨b⟩) (D.value strand) A :=
  eq_familyLoop (hD.transport A)

/-- The parallels of a marked arc of any form are the parallels of a monotone marked strand. -/
theorem Coloured.IsConnected.isArcFamily (hD : D.IsConnected) :
    IsArcFamily fun A : KirbyTangleCat =>
      (homMk (D.realize A.ends) : KirbyTangleCat.mk a ⊗ A ⟶ KirbyTangleCat.mk b ⊗ A) :=
  ((isArcFamily_whiskerRight
    (@LoopTurn.bendAt _ _ _ strand strandPairing ⟨a⟩ ⟨b⟩ (D.value strand))).comp
      (isArcFamily_whiskerLeft_action ⟨b⟩)).congr fun A => (hD.value_eq A).symm

end FurtherNotions.KirbyComponent
