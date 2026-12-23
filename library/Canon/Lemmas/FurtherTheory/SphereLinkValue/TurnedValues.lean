import Canon.Lemmas.FurtherTheory.SphereLinkValue.ClosingPlace
import Canon.Lemmas.FurtherTheory.SphereLinkValue.TurnedClasses
import Canon.Lemmas.Pivotal.CurlRibbon

/-!
# Values of tangles with some components run backwards

When components of a coloured tangle are run backwards, their colours are replaced by the left
duals. The value in a ribbon category is the same, up to the comparison of the objects of the ends.

## Main definitions and results

* `FurtherTheory.turnLetter`, `FurtherTheory.letterMap`: a letter with the other direction, and the
  comparison of the objects.
* `FurtherTheory.exists_hasValue_turned`: the values of turned classes.
-/

universe v u

open Lyubashenko CategoryTheory MonoidalCategory TangleB Autonomous TangleB.RibbonCat

namespace FurtherTheory

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

section Pairings

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- The comparison of two left duals carries one evaluation to the other. -/
theorem whiskerLeft_leftDualIso_comp {X Y₁ Y₂ : D} (p : ExactPairing Y₁ X)
    (q : ExactPairing Y₂ X) :
    X ◁ (CategoryTheory.leftDualIso p q).hom ≫ q.evaluation' = p.evaluation' := by
  have h := @leftAdjointMate_comp_evaluation D _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  refine h.trans ?_
  rw [id_whiskerRight, Category.id_comp]
  rfl

/-- The comparison of two left duals carries one coevaluation to the other. -/
theorem coevaluation_comp_leftDualIso {X Y₁ Y₂ : D} (p : ExactPairing Y₁ X)
    (q : ExactPairing Y₂ X) :
    p.coevaluation' ≫ (CategoryTheory.leftDualIso p q).hom ▷ X = q.coevaluation' := by
  have h := @coevaluation_comp_leftAdjointMate D _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  refine h.trans ?_
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rfl

/-- The comparison of two right duals carries one evaluation to the other. -/
theorem rightDualIso_comp_evaluation {X Y₁ Y₂ : D} (p : ExactPairing X Y₁)
    (q : ExactPairing X Y₂) :
    (CategoryTheory.rightDualIso p q).hom ▷ X ≫ q.evaluation' = p.evaluation' := by
  have h := @rightAdjointMate_comp_evaluation D _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  refine h.trans ?_
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

/-- The comparison of two right duals carries one coevaluation to the other. -/
theorem coevaluation_comp_rightDualIso {X Y₁ Y₂ : D} (p : ExactPairing X Y₁)
    (q : ExactPairing X Y₂) :
    p.coevaluation' ≫ X ◁ (CategoryTheory.rightDualIso p q).hom = q.coevaluation' := by
  have h := @coevaluation_comp_rightAdjointMate D _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  refine h.trans ?_
  rw [id_whiskerRight, Category.comp_id]
  rfl

end Pairings

/-- Morphisms pass the double braiding. -/
theorem whiskerRight_comp_braiding_comp {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [BraidedCategory D] {P Q : D} (a : P ⟶ P) (b : Q ⟶ Q) :
    a ▷ Q ≫ (β_ P Q).hom ≫ b ▷ P ≫ (β_ Q P).hom =
      ((β_ P Q).hom ≫ (β_ Q P).hom) ≫ (a ⊗ₘ b) := by
  rw [MonoidalCategory.tensorHom_def, BraidedCategory.braiding_naturality_left]
  simp

theorem whiskerLeft_comp_braiding_comp {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [BraidedCategory D] {P Q : D} (a : P ⟶ P) (b : Q ⟶ Q) :
    P ◁ b ≫ (β_ P Q).hom ≫ Q ◁ a ≫ (β_ Q P).hom =
      ((β_ P Q).hom ≫ (β_ Q P).hom) ≫ (a ⊗ₘ b) := by
  rw [MonoidalCategory.tensorHom_def', BraidedCategory.braiding_naturality_right]
  simp

theorem comp_tensorHom_eq_of_twist {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [BraidedCategory D] {P Q P' Q' : D} {n : 𝟙_ D ⟶ P ⊗ Q} {a : P ≅ P} {b : Q ≅ Q} {b' : Q' ≅ Q'}
    (j : P ⟶ P') {d : Q ⟶ Q'} (hd : d ≫ b'.inv = b.inv ≫ d)
    (h : n ≫ ((β_ P Q).hom ≫ (β_ Q P).hom) ≫ (a.hom ⊗ₘ b.hom) = n) :
    n ≫ (j ⊗ₘ d) = ((((n ≫ (β_ Q P).inv) ≫ Q ◁ a.inv) ≫ (d ⊗ₘ j)) ≫ (β_ P' Q').inv) ≫
      P' ◁ b'.inv := by
  have e : (n ≫ (β_ Q P).inv) ≫ Q ◁ a.inv = n ≫ P ◁ b.hom ≫ (β_ P Q).hom := by
    rw [← whiskerLeft_comp_braiding_comp] at h
    nth_rw 1 [← h]
    simp
  have e' : (β_ P Q).hom ≫ (d ⊗ₘ j) = (j ⊗ₘ d) ≫ (β_ P' Q').hom :=
    (BraidedCategory.braiding_naturality j d).symm
  rw [e, Category.assoc, Category.assoc, Category.assoc, Category.assoc, reassoc_of% e',
    Iso.hom_inv_id_assoc, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, hd]
  simp

section Letters

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  (θ : 𝟭 C ≅ 𝟭 C)

/-- The comparison of the right dual with the left dual. -/
noncomputable def dualComparison (X : C) : (Xᘁ : C) ≅ (ᘁX : C) :=
  CategoryTheory.leftDualIso (TensorCat.twistedPairing θ X)
    (inferInstance : ExactPairing (ᘁX : C) X)

theorem twistedCoevaluation_comp (X : C) : (TensorCat.twistedPairing θ X).coevaluation' ≫
    ((dualComparison θ X).hom ⊗ₘ (leftDualIso X).hom) = η_ (ᘁX : C) ((ᘁX : C)ᘁ : C) := by
  rw [MonoidalCategory.tensorHom_def, ← Category.assoc]
  exact (congrArg (· ≫ (ᘁX : C) ◁ (leftDualIso X).hom) (coevaluation_comp_leftDualIso
    (TensorCat.twistedPairing θ X) (inferInstance : ExactPairing (ᘁX : C) X))).trans
      (coevaluation_comp_rightDualIso _ _)

theorem comp_evaluation_leftDual (X : C) :
    ((leftDualIso X).hom ⊗ₘ (dualComparison θ X).hom) ≫ ε_ (ᘁX : C) ((ᘁX : C)ᘁ : C) =
      (TensorCat.twistedPairing θ X).evaluation' := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc]
  exact (congrArg (X ◁ (dualComparison θ X).hom ≫ ·) (rightDualIso_comp_evaluation
    (inferInstance : ExactPairing (ᘁX : C) X)
      (RightRigidCategory.rightDual (ᘁX : C)).exact)).trans (whiskerLeft_leftDualIso_comp _ _)

variable {θ}

theorem comp_twistedEvaluation (hθ : TensorCat.IsTwist θ) (X : C) :
    ((dualComparison θ X).hom ⊗ₘ (leftDualIso X).hom) ≫
      (TensorCat.twistedPairing θ (ᘁX : C)).evaluation' = ε_ X (Xᘁ : C) := by
  have h₁ : (TensorCat.twistedPairing θ (ᘁX : C)).evaluation' =
      θ.hom.app (ᘁX : C) ▷ ((ᘁX : C)ᘁ : C) ≫ (β_ (ᘁX : C) ((ᘁX : C)ᘁ : C)).hom ≫
        ε_ (ᘁX : C) ((ᘁX : C)ᘁ : C) := rfl
  have h₂ : (TensorCat.twistedPairing θ X).evaluation' =
      θ.hom.app X ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := rfl
  have h₃ := hθ.monodromy_comp_evaluation X (Xᘁ : C)
  have h₄ : (dualComparison θ X).hom ≫ θ.hom.app (ᘁX : C) =
      θ.hom.app (Xᘁ : C) ≫ (dualComparison θ X).hom := θ.hom.naturality (dualComparison θ X).hom
  calc _ = θ.hom.app (Xᘁ : C) ▷ X ≫ (β_ (Xᘁ : C) X).hom ≫
        ((leftDualIso X).hom ⊗ₘ (dualComparison θ X).hom) ≫ ε_ (ᘁX : C) ((ᘁX : C)ᘁ : C) := by
        rw [h₁, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          ← BraidedCategory.braiding_naturality_assoc, ← tensorHom_id,
          tensorHom_comp_tensorHom_assoc, h₄, Category.comp_id, Category.id_comp]
    _ = (θ.hom.app (Xᘁ : C) ▷ X ≫ (β_ (Xᘁ : C) X).hom ≫ θ.hom.app X ▷ (Xᘁ : C) ≫
        (β_ X (Xᘁ : C)).hom) ≫ ε_ X (Xᘁ : C) := by
        rw [comp_evaluation_leftDual, h₂, Category.assoc, Category.assoc, Category.assoc]
    _ = _ := by
        refine (congrArg (· ≫ ε_ X (Xᘁ : C))
          (whiskerRight_comp_braiding_comp (θ.hom.app (Xᘁ : C)) (θ.hom.app X))).trans ?_
        exact (Category.assoc _ _ _).trans h₃

theorem coevaluation_comp_twisted (hθ : TensorCat.IsTwist θ) (X : C) :
    η_ X (Xᘁ : C) ≫ ((leftDualIso X).hom ⊗ₘ (dualComparison θ X).hom) =
      (TensorCat.twistedPairing θ (ᘁX : C)).coevaluation' := by
  have h₁ : (TensorCat.twistedPairing θ (ᘁX : C)).coevaluation' =
      (η_ (ᘁX : C) ((ᘁX : C)ᘁ : C) ≫ (β_ ((ᘁX : C)ᘁ : C) (ᘁX : C)).inv) ≫
        ((ᘁX : C)ᘁ : C) ◁ θ.inv.app (ᘁX : C) := rfl
  have h₂ : (TensorCat.twistedPairing θ X).coevaluation' =
      (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫ (Xᘁ : C) ◁ θ.inv.app X := rfl
  have h₃ : η_ X (Xᘁ : C) ≫ ((β_ X (Xᘁ : C)).hom ≫ (β_ (Xᘁ : C) X).hom) ≫
      (θ.hom.app X ⊗ₘ θ.hom.app (Xᘁ : C)) = η_ X (Xᘁ : C) := by
    have h := θ.hom.naturality (η_ X (Xᘁ : C))
    rw [hθ.app_unit, hθ] at h
    exact (congrArg (η_ X (Xᘁ : C) ≫ ·) (Category.assoc _ _ _)).trans (h.trans (Category.id_comp _))
  have h₄ : (dualComparison θ X).hom ≫ θ.inv.app (ᘁX : C) =
      θ.inv.app (Xᘁ : C) ≫ (dualComparison θ X).hom := θ.inv.naturality (dualComparison θ X).hom
  rw [h₁, ← twistedCoevaluation_comp, h₂]
  exact comp_tensorHom_eq_of_twist (a := θ.app X) (b := θ.app (Xᘁ : C)) (b' := θ.app (ᘁX : C))
    (leftDualIso X).hom h₄ h₃

/-- A letter of a coloured word; for `true` its direction is changed and its colour becomes the
left dual. -/
def turnLetter : Bool → C × Bool → C × Bool
  | false, x => x
  | true, x => ((ᘁx.1 : C), !x.2)

variable (θ) in
/-- The comparison of the objects of a letter and of the changed letter. -/
noncomputable def letterMap :
    (b : Bool) → (x : C × Bool) → (signedObj x ⟶ signedObj (turnLetter b x))
  | false, _ => 𝟙 _
  | true, (X, true) => (leftDualIso X).hom
  | true, (X, false) => (dualComparison θ X).hom

variable (θ) in
/-- The coloured word `vb'` is the coloured word `vb` with the letters changed that have the flag
`true`, and `e` compares their objects. -/
inductive IsTurnedLine : List Bool → ∀ vb vb' : List (C × Bool),
    (listObj signedObj vb ⟶ listObj signedObj vb') → Prop
  | nil : IsTurnedLine [] [] [] (𝟙 (𝟙_ C))
  | cons (b : Bool) (x : C × Bool) {α : List Bool} {vb vb' : List (C × Bool)}
      {e : listObj signedObj vb ⟶ listObj signedObj vb'} (h : IsTurnedLine α vb vb' e) :
      IsTurnedLine (b :: α) (x :: vb) (turnLetter b x :: vb') (letterMap θ b x ⊗ₘ e)

variable {α α' : List Bool} {vb vb' vt' : List (C × Bool)}

theorem exists_isTurnedLine (θ : 𝟭 C ≅ 𝟭 C) : ∀ (α : List Bool) (vb : List (C × Bool)),
    α.length = vb.length → ∃ vb' e, IsTurnedLine θ α vb vb' e
  | [], [], _ => ⟨_, _, .nil⟩
  | b :: α, x :: vb, h =>
    let ⟨_, _, h'⟩ := exists_isTurnedLine θ α vb (Nat.succ.inj h)
    ⟨_, _, .cons b x h'⟩

theorem IsTurnedLine.unique {e : listObj signedObj vb ⟶ listObj signedObj vb'}
    (h : IsTurnedLine θ α vb vb' e) : ∀ {vt' : List (C × Bool)}
      {e' : listObj signedObj vb ⟶ listObj signedObj vt'}, IsTurnedLine θ α vb vt' e' →
        vb' = vt' ∧ HEq e e' := by
  induction h with
  | nil =>
    intro vt' e' h'
    cases h'
    exact ⟨rfl, HEq.rfl⟩
  | cons b x h ih =>
    intro vt' e' h'
    cases h' with
    | cons _ _ h' =>
      obtain ⟨rfl, he⟩ := ih h'
      rw [eq_of_heq he]
      exact ⟨rfl, HEq.rfl⟩

omit [RigidCategory C] [BraidedCategory C] in
theorem append_coherence {A A' V V' V₁ V₂ V₁' V₂' : C} (l : A ⟶ A') (p : V ≅ V₁ ⊗ V₂)
    (p' : V' ≅ V₁' ⊗ V₂') (e₁ : V₁ ⟶ V₁') (e₂ : V₂ ⟶ V₂') :
    l ⊗ₘ (p.hom ≫ (e₁ ⊗ₘ e₂) ≫ p'.inv) =
      (A ◁ p.hom ≫ (α_ A V₁ V₂).inv) ≫ ((l ⊗ₘ e₁) ⊗ₘ e₂) ≫
        ((α_ A' V₁' V₂').hom ≫ A' ◁ p'.inv) := by
  rw [associator_naturality_assoc, Category.assoc, Iso.inv_hom_id_assoc, ← id_tensorHom,
    ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Category.comp_id]

theorem IsTurnedLine.split : ∀ {α₁ α₂ : List Bool} {vb₁ vb₂ : List (C × Bool)}
    (_ : α₁.length = vb₁.length) {vb' : List (C × Bool)}
    {e : listObj signedObj (vb₁ ++ vb₂) ⟶ listObj signedObj vb'},
    IsTurnedLine θ (α₁ ++ α₂) (vb₁ ++ vb₂) vb' e →
    ∃ (vb₁' vb₂' : List (C × Bool)) (e₁ : listObj signedObj vb₁ ⟶ listObj signedObj vb₁')
      (e₂ : listObj signedObj vb₂ ⟶ listObj signedObj vb₂'), IsTurnedLine θ α₁ vb₁ vb₁' e₁ ∧
      IsTurnedLine θ α₂ vb₂ vb₂' e₂ ∧ vb' = vb₁' ++ vb₂' ∧
      HEq e ((appIso signedObj vb₁ vb₂).hom ≫ (e₁ ⊗ₘ e₂) ≫ (appIso signedObj vb₁' vb₂').inv)
  | [], α₂, [], vb₂, _, vb', e, h => ⟨[], vb', _, e, .nil, h, rfl, by
      refine heq_of_eq ?_
      show e = (λ_ _).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ e) ≫ (λ_ _).hom
      simp⟩
  | b :: α₁, α₂, x :: vb₁, vb₂, hl, _, _, .cons _ _ h => by
    obtain ⟨vb₁', vb₂', e₁, e₂, h₁, h₂, rfl, he⟩ := IsTurnedLine.split (Nat.succ.inj hl) h
    refine ⟨_, vb₂', _, e₂, h₁.cons b x, h₂, rfl, ?_⟩
    rw [eq_of_heq he]
    exact heq_of_eq (append_coherence _ _ _ _ _)

omit [BraidedCategory C] in
theorem turnLetter_snd (b : Bool) (x : C × Bool) : (turnLetter b x).2 = xor b x.2 := by
  cases b
  · exact (Bool.false_xor _).symm
  · exact (Bool.true_xor _).symm

theorem IsTurnedLine.map_snd {e : listObj signedObj vb ⟶ listObj signedObj vb'}
    (h : IsTurnedLine θ α vb vb' e) :
    vb'.map Prod.snd = List.zipWith xor α (vb.map Prod.snd) := by
  induction h with
  | nil => rfl
  | cons b x h ih => exact congrArg₂ List.cons (turnLetter_snd b x) ih

omit [RigidCategory C] [BraidedCategory C] in
theorem crossing_naturality {P Q P' Q' : C} {l : P ⟶ P'} {m : Q ⟶ Q'} {c : P ⊗ Q ⟶ Q ⊗ P}
    {c' : P' ⊗ Q' ⟶ Q' ⊗ P'} (h : (l ⊗ₘ m) ≫ c' = c ≫ (m ⊗ₘ l)) :
    (l ⊗ₘ (m ⊗ₘ 𝟙 (𝟙_ C))) ≫ P' ◁ (ρ_ Q').hom ≫ c' ≫ Q' ◁ (ρ_ P').inv =
      (P ◁ (ρ_ Q).hom ≫ c ≫ Q ◁ (ρ_ P).inv) ≫ (m ⊗ₘ (l ⊗ₘ 𝟙 (𝟙_ C))) := by
  have h₁ : (l ⊗ₘ (m ⊗ₘ 𝟙 (𝟙_ C))) ≫ P' ◁ (ρ_ Q').hom = P ◁ (ρ_ Q).hom ≫ (l ⊗ₘ m) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_id, rightUnitor_naturality, Category.id_comp, Category.comp_id]
  have h₂ : Q ◁ (ρ_ P).inv ≫ (m ⊗ₘ (l ⊗ₘ 𝟙 (𝟙_ C))) = (m ⊗ₘ l) ≫ Q' ◁ (ρ_ P').inv := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_id, ← rightUnitor_inv_naturality, Category.id_comp, Category.comp_id]
  rw [reassoc_of% h₁, reassoc_of% h, Category.assoc, Category.assoc, h₂]

omit [RigidCategory C] [BraidedCategory C] in
theorem cup_coherence {P Q P' Q' : C} {l : P ⟶ P'} {m : Q ⟶ Q'} {n : 𝟙_ C ⟶ P ⊗ Q}
    {n' : 𝟙_ C ⟶ P' ⊗ Q'} (h : n ≫ (l ⊗ₘ m) = n') :
    𝟙 (𝟙_ C) ≫ n' ≫ P' ◁ (ρ_ Q').inv = (n ≫ P ◁ (ρ_ Q).inv) ≫ (l ⊗ₘ (m ⊗ₘ 𝟙 (𝟙_ C))) := by
  rw [← h, Category.id_comp, Category.assoc, Category.assoc, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_id, ← rightUnitor_inv_naturality,
    Category.id_comp, Category.comp_id]

omit [RigidCategory C] [BraidedCategory C] in
theorem cap_coherence {P Q P' Q' : C} {l : P ⟶ P'} {m : Q ⟶ Q'} {n : P ⊗ Q ⟶ 𝟙_ C}
    {n' : P' ⊗ Q' ⟶ 𝟙_ C} (h : (l ⊗ₘ m) ≫ n' = n) :
    (l ⊗ₘ (m ⊗ₘ 𝟙 (𝟙_ C))) ≫ P' ◁ (ρ_ Q').hom ≫ n' = (P ◁ (ρ_ Q).hom ≫ n) ≫ 𝟙 (𝟙_ C) := by
  rw [← h, Category.comp_id, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_id, rightUnitor_naturality, Category.id_comp,
    Category.comp_id]

variable {β : List Bool}

/-- The value of a turned crossing. -/
theorem exists_turned_crossing {p s t : Bool} {X Y : C}
    {c : ∀ P Q : C, P ⊗ Q ⟶ Q ⊗ P}
    (hc : ∀ {P Q P' Q' : C} (l : P ⟶ P') (m : Q ⟶ Q'), (l ⊗ₘ m) ≫ c P' Q' = c P Q ≫ (m ⊗ₘ l))
    (h : ∀ x y : C × Bool, FramedHom.HasValue θ (FramedHom.crossing p x.2 y.2) [x, y] [y, x]
      (signedObj x ◁ (ρ_ (signedObj y)).hom ≫ c (signedObj x) (signedObj y) ≫
        signedObj y ◁ (ρ_ (signedObj x)).inv)) {vb' vt' : List (C × Bool)}
    {e : listObj signedObj [(X, s), (Y, t)] ⟶ listObj signedObj vb'}
    {e' : listObj signedObj [(Y, t), (X, s)] ⟶ listObj signedObj vt'}
    (hA : (FramedHom.crossing p s t).Admits α β) (hb : IsTurnedLine θ α [(X, s), (Y, t)] vb' e)
    (ht : IsTurnedLine θ β [(Y, t), (X, s)] vt' e') :
    ∃ (v' w' : List Bool) (f' : FramedHom v' w')
      (φ' : listObj signedObj vb' ⟶ listObj signedObj vt'),
      IsTurned (FramedHom.crossing p s t) α β f' ∧ FramedHom.HasValue θ f' vb' vt' φ' ∧
        e ≫ φ' = (signedObj (X, s) ◁ (ρ_ (signedObj (Y, t))).hom ≫
          c (signedObj (X, s)) (signedObj (Y, t)) ≫
            signedObj (Y, t) ◁ (ρ_ (signedObj (X, s))).inv) ≫ e' := by
  obtain ⟨b, b', rfl, rfl⟩ := (RibbonCat.admits_genClass_iff (.box (p, s, t))).1 hA
  cases hb with
  | cons _ _ hb =>
  cases hb with
  | cons _ _ hb =>
  cases hb
  cases ht with
  | cons _ _ ht =>
  cases ht with
  | cons _ _ ht =>
  cases ht
  have ht := isTurned_crossing p s t b b'
  rw [← turnLetter_snd b (X, s), ← turnLetter_snd b' (Y, t)] at ht
  exact ⟨_, _, _, _, ht, h _ _, crossing_naturality (hc _ _)⟩

/-- **The values of turned classes.** -/
theorem exists_hasValue_turned (hθ : TensorCat.IsTwist θ) {v w : List Bool} {f : FramedHom v w}
    (hc : f.NoCircles) {vb vt vb' vt' : List (C × Bool)}
    {φ : listObj signedObj vb ⟶ listObj signedObj vt} (h : FramedHom.HasValue θ f vb vt φ)
    (hA : f.Admits α β) {e : listObj signedObj vb ⟶ listObj signedObj vb'}
    {e' : listObj signedObj vt ⟶ listObj signedObj vt'} (hb : IsTurnedLine θ α vb vb' e)
    (ht : IsTurnedLine θ β vt vt' e') :
    ∃ (v' w' : List Bool) (f' : FramedHom v' w')
      (φ' : listObj signedObj vb' ⟶ listObj signedObj vt'), IsTurned f α β f' ∧
      FramedHom.HasValue θ f' vb' vt' φ' ∧ e ≫ φ' = φ ≫ e' := by
  refine (h (fun {v w} f vb vt φ => (vb.length = v.length ∧ vt.length = w.length) ∧
    (f.NoCircles → ∀ (α β : List Bool) (vb' vt' : List (C × Bool))
      (e : listObj signedObj vb ⟶ listObj signedObj vb')
      (e' : listObj signedObj vt ⟶ listObj signedObj vt'), f.Admits α β →
      IsTurnedLine θ α vb vb' e → IsTurnedLine θ β vt vt' e' →
      ∃ (v' w' : List Bool) (f' : FramedHom v' w')
        (φ' : listObj signedObj vb' ⟶ listObj signedObj vt'), IsTurned f α β f' ∧
        FramedHom.HasValue θ f' vb' vt' φ' ∧ e ≫ φ' = φ ≫ e'))
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩).2 hc _ _ _ _ _ _ hA hb ht
  · refine fun vb => ⟨⟨(List.length_map _).symm, (List.length_map _).symm⟩, ?_⟩
    intro _ α β vb' vt' e e' hA hb ht
    obtain ⟨rfl, hl⟩ := (FramedHom.admits_strands_iff _).1 hA
    obtain ⟨rfl, he⟩ := hb.unique ht
    refine ⟨_, _, _, 𝟙 _, isTurned_strands _ hl, FramedHom.hasValue_strands θ vb' hb.map_snd, ?_⟩
    rw [eq_of_heq he, Category.comp_id, Category.id_comp]
  · exact fun s t X Y => ⟨⟨rfl, rfl⟩, fun _ α β vb' vt' e e' hA hb ht =>
      exists_turned_crossing (c := fun P Q => (β_ P Q).hom)
        (fun l m => BraidedCategory.braiding_naturality l m)
        (fun x y P hP => hP.2.1 x.2 y.2 x.1 y.1) hA hb ht⟩
  · exact fun s t X Y => ⟨⟨rfl, rfl⟩, fun _ α β vb' vt' e e' hA hb ht =>
      exists_turned_crossing (c := fun P Q => (β_ Q P).inv)
        (fun l m => BraidedCategory.braiding_inv_naturality l m)
        (fun x y P hP => hP.2.2.1 x.2 y.2 x.1 y.1) hA hb ht⟩
  · refine fun X => ⟨⟨rfl, rfl⟩, fun _ α β vb' vt' e e' hA hb ht => ?_⟩
    obtain ⟨b, rfl, rfl⟩ := (RibbonCat.admits_genClass_iff (.cup true)).1 hA
    cases hb
    cases ht with
    | cons _ _ ht =>
    cases ht with
    | cons _ _ ht =>
    cases ht
    cases b
    · exact ⟨_, _, _, _, isTurned_cup true false, fun P hP => hP.2.2.2.1 X,
        cup_coherence ((congrArg (_ ≫ ·) (id_tensorHom_id _ _)).trans (Category.comp_id _))⟩
    · exact ⟨_, _, _, _, isTurned_cup true true, fun P hP => hP.2.2.2.2.1 (ᘁX : C),
        cup_coherence (coevaluation_comp_twisted hθ X)⟩
  · refine fun X => ⟨⟨rfl, rfl⟩, fun _ α β vb' vt' e e' hA hb ht => ?_⟩
    obtain ⟨b, rfl, rfl⟩ := (RibbonCat.admits_genClass_iff (.cup false)).1 hA
    cases hb
    cases ht with
    | cons _ _ ht =>
    cases ht with
    | cons _ _ ht =>
    cases ht
    cases b
    · exact ⟨_, _, _, _, isTurned_cup false false, fun P hP => hP.2.2.2.2.1 X,
        cup_coherence ((congrArg (_ ≫ ·) (id_tensorHom_id _ _)).trans (Category.comp_id _))⟩
    · exact ⟨_, _, _, _, isTurned_cup false true, fun P hP => hP.2.2.2.1 (ᘁX : C),
        cup_coherence (twistedCoevaluation_comp θ X)⟩
  · refine fun X => ⟨⟨rfl, rfl⟩, fun _ α β vb' vt' e e' hA hb ht => ?_⟩
    obtain ⟨b, rfl, rfl⟩ := (RibbonCat.admits_genClass_iff (.cap true)).1 hA
    cases ht
    cases hb with
    | cons _ _ hb =>
    cases hb with
    | cons _ _ hb =>
    cases hb
    cases b
    · exact ⟨_, _, _, _, isTurned_cap true false, fun P hP => hP.2.2.2.2.2.1 X,
        cap_coherence ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _))⟩
    · exact ⟨_, _, _, _, isTurned_cap true true, fun P hP => hP.2.2.2.2.2.2.1 (ᘁX : C),
        cap_coherence (comp_twistedEvaluation hθ X)⟩
  · refine fun X => ⟨⟨rfl, rfl⟩, fun _ α β vb' vt' e e' hA hb ht => ?_⟩
    obtain ⟨b, rfl, rfl⟩ := (RibbonCat.admits_genClass_iff (.cap false)).1 hA
    cases ht
    cases hb with
    | cons _ _ hb =>
    cases hb with
    | cons _ _ hb =>
    cases hb
    cases b
    · exact ⟨_, _, _, _, isTurned_cap false false, fun P hP => hP.2.2.2.2.2.2.1 X,
        cap_coherence ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _))⟩
    · exact ⟨_, _, _, _, isTurned_cap false true, fun P hP => hP.2.2.2.2.2.1 (ᘁX : C),
        cap_coherence (comp_evaluation_leftDual θ X)⟩
  · intro u v w f g h vb vm vt a b hh ha hb
    refine ⟨⟨ha.1.1, hb.1.2⟩, fun hc α γ vb' vt' e e' hA hb' ht' => ?_⟩
    obtain rfl := (FramedHom.stacking.isComp_iff f g h).1 hh
    obtain ⟨h1, h2⟩ := FramedHom.stacking.noCircles_comp hc
    obtain ⟨β, hf, hg⟩ := (FramedHom.stacking.admits_comp_iff f g).1 hA
    obtain ⟨vm', em, hm⟩ := exists_isTurnedLine θ β vm (hf.length_eq.2.trans ha.1.2.symm)
    obtain ⟨u', v', f', a', hf', ha', ea⟩ := ha.2 h1 α β vb' vm' e em hf hb' hm
    obtain ⟨v'', w', g', b', hg', hb'', eb⟩ := hb.2 h2 β γ vm' vt' em e' hg hm ht'
    obtain rfl : v' = v'' := hf'.words.2.trans hg'.words.1.symm
    obtain ⟨h', hh', hc'⟩ := hf'.comp hg' hh hc
    refine ⟨u', w', h', a' ≫ b', hh', ?_, ?_⟩
    · rw [(FramedHom.stacking.isComp_iff _ _ _).1 hc']
      exact ha'.comp hb''
    · rw [reassoc_of% ea, eb, Category.assoc]
  · intro u v w z f g h vb vt vb₂ vt₂ a b hh ha hb
    refine ⟨⟨?_, ?_⟩, fun hc α γ vb' vt' e e' hA hb' ht' => ?_⟩
    · rw [List.length_append, List.length_append, ha.1.1, hb.1.1]
    · rw [List.length_append, List.length_append, ha.1.2, hb.1.2]
    obtain rfl := (FramedHom.stacking.isTensor_iff f g h).1 hh
    obtain ⟨h1, h2⟩ := FramedHom.stacking.noCircles_tensor hc
    obtain ⟨α₁, α₂, β₁, β₂, rfl, rfl, hf, hg⟩ := (FramedHom.stacking.admits_tensor_iff f g).1 hA
    obtain ⟨vb₁', vb₂', e₁, e₂, he₁, he₂, rfl, he⟩ :=
      IsTurnedLine.split (hf.length_eq.1.trans ha.1.1.symm) hb'
    obtain ⟨vt₁', vt₂', e₁', e₂', he₁', he₂', rfl, he'⟩ :=
      IsTurnedLine.split (hf.length_eq.2.trans ha.1.2.symm) ht'
    obtain ⟨u', v', f', a', hf', ha', ea⟩ := ha.2 h1 _ _ _ _ _ _ hf he₁ he₁'
    obtain ⟨w', z', g', b', hg', hb'', eb⟩ := hb.2 h2 _ _ _ _ _ _ hg he₂ he₂'
    obtain ⟨h', hh', hc'⟩ := hf'.tensor hg' hh hc
    refine ⟨_, _, h', (appIso signedObj vb₁' vb₂').hom ≫ (a' ⊗ₘ b') ≫
      (appIso signedObj vt₁' vt₂').inv, hh', ?_, ?_⟩
    · rw [(FramedHom.stacking.isTensor_iff _ _ _).1 hc']
      exact ha'.tensor hb''
    · rw [eq_of_heq he, eq_of_heq he']
      simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, ea, eb]

end Letters

end FurtherTheory
