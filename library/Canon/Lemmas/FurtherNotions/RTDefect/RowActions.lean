/-
Actions of algebras on rows of objects.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.StrandEnds
import Canon.Lemmas.FurtherNotions.RTDefect.SignedAction

/-!
# Actions on rows of objects

An algebra that acts on one object of a row acts on the product of the row, by a strand that passes
the objects before this one, either behind them or in front of them.  The actions at two places
commute up to the braiding, in the order in which their strands lie over each other.

## Main results

* `FurtherNotions.RTDefect.isSignedAction_passAlong`: passing along a row keeps actions and signs.
* `FurtherNotions.RTDefect.braidCommute_passAlong`: two actions on the same object of a row.
* `FurtherNotions.RTDefect.braidCommute_passAlong_of_lt`: actions on two objects of a row.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

universe v u

namespace FurtherNotions.RTDefect

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

section Crossing

/-- Crossings are natural in the strand. -/
theorem strandCrossing_naturality_left (behind : Bool) {A A' : B} (f : A ⟶ A') (X : B) :
    f ▷ X ≫ strandCrossing behind A' X = strandCrossing behind A X ≫ X ◁ f := by
  cases behind
  · exact BraidedCategory.braiding_naturality_left f X
  · exact BraidedCategory.braiding_inv_naturality_left f X

/-- Crossings are natural in the object that the strand passes. -/
theorem strandCrossing_naturality_right (behind : Bool) (A : B) {X X' : B} (f : X ⟶ X') :
    A ◁ f ≫ strandCrossing behind A X' = strandCrossing behind A X ≫ f ▷ A := by
  cases behind
  · exact BraidedCategory.braiding_naturality_right A f
  · exact BraidedCategory.braiding_inv_naturality_right A f

/-- Two strands pass an object one after the other. -/
theorem strandCrossing_tensor_left (behind : Bool) (A A' X : B) :
    strandCrossing behind (A ⊗ A') X = (α_ A A' X).hom ≫ A ◁ strandCrossing behind A' X ≫
      (α_ A X A').inv ≫ strandCrossing behind A X ▷ A' ≫ (α_ X A A').hom := by
  cases behind
  · exact BraidedCategory.braiding_tensor_left_hom A A' X
  · exact BraidedCategory.braiding_tensor_right_inv X A A'

/-- A strand passes two objects one after the other. -/
theorem strandCrossing_tensor_right (behind : Bool) (A X X' : B) :
    strandCrossing behind A (X ⊗ X') = (α_ A X X').inv ≫ strandCrossing behind A X ▷ X' ≫
      (α_ X A X').hom ≫ X ◁ strandCrossing behind A X' ≫ (α_ X X' A).inv := by
  cases behind
  · exact BraidedCategory.braiding_tensor_right_hom A X X'
  · exact BraidedCategory.braiding_tensor_left_inv X X' A

/-- A strand of the unit can be left out. -/
theorem strandCrossing_unit (behind : Bool) (X : B) :
    strandCrossing behind (𝟙_ B) X = (λ_ X).hom ≫ (ρ_ X).inv := by
  cases behind
  · exact braiding_tensorUnit_left X
  · exact braiding_inv_tensorUnit_right X

/-- Two strands may cross before or after they pass an object, unless the first of them passes it in
front and the second behind. -/
theorem strandCrossing_braiding (A C X : B) {b b' : Bool} (hb : b = true ∨ b' = false) :
    C ◁ strandCrossing b A X ≫ (α_ C X A).inv ≫ strandCrossing b' C X ▷ A ≫
      (α_ X C A).hom ≫ X ◁ (β_ C A).hom = (α_ C A X).inv ≫ (β_ C A).hom ▷ X ≫ (α_ A C X).hom ≫
        A ◁ strandCrossing b' C X ≫ (α_ A X C).inv ≫ strandCrossing b A X ▷ C ≫ (α_ X A C).hom := by
  obtain rfl | hb := b'.eq_false_or_eq_true.symm
  · have h := BraidedCategory.braiding_naturality_right C (strandCrossing b A X)
    rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_hom] at h
    rw [← cancel_mono (α_ X A C).inv]
    simpa [strandCrossing] using h
  · obtain rfl := hb
    obtain rfl : b = true := by simpa using hb
    have h := strandCrossing_naturality_left true (β_ C A).hom X
    rw [strandCrossing_tensor_left, strandCrossing_tensor_left] at h
    rw [← cancel_epi (α_ C A X).hom]
    simpa using h.symm

end Crossing

section Pass

/-- An action on the second of two objects, by a strand that passes the first. -/
abbrev passOne (behind : Bool) {A : B} (X : B) {R : B} (g : A ⊗ R ⟶ R) : A ⊗ X ⊗ R ⟶ X ⊗ R :=
  (α_ _ _ _).inv ≫ strandCrossing behind A X ▷ _ ≫ (α_ _ _ _).hom ≫ X ◁ g

omit [BraidedCategory B] in
/-- An algebra that acts on the first of two objects acts on their product. -/
theorem isAction_whiskerRight {M : Mon B} {X : B} {a : M.X ⊗ X ⟶ X} (h : IsAction M a) (R : B) :
    IsAction M ((α_ M.X X R).inv ≫ a ▷ R) := by
  refine ⟨?_, ?_⟩
  · calc _ = 𝟙 _ ⊗≫ (η[M.X] ▷ X ≫ a) ▷ R := by monoidal
      _ = _ := by rw [h.1]; monoidal
  · calc _ = 𝟙 _ ⊗≫ (μ[M.X] ▷ X ≫ a) ▷ R := by monoidal
      _ = _ := by rw [h.2]; monoidal

/-- An algebra that acts on the second of two objects acts on their product. -/
theorem isAction_passOne {M : Mon B} {X R : B} {g : M.X ⊗ R ⟶ R} (h : IsAction M g)
    (behind : Bool) : IsAction M (passOne behind X g) := by
  refine ⟨?_, ?_⟩
  · calc _ = 𝟙 _ ⊗≫ (η[M.X] ▷ X ≫ strandCrossing behind M.X X) ▷ R ⊗≫ X ◁ g := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (η[M.X] ▷ R ≫ g) := by
        rw [strandCrossing_naturality_left, strandCrossing_unit]; monoidal
      _ = _ := by rw [h.1]; monoidal
  · calc _ = 𝟙 _ ⊗≫ (μ[M.X] ▷ X ≫ strandCrossing behind M.X X) ▷ R ⊗≫ X ◁ g := by monoidal
      _ = 𝟙 _ ⊗≫ M.X ◁ strandCrossing behind M.X X ▷ R ⊗≫ strandCrossing behind M.X X ▷ (M.X ⊗ R) ⊗≫
          X ◁ (μ[M.X] ▷ R ≫ g) := by
        rw [strandCrossing_naturality_left, strandCrossing_tensor_left]; monoidal
      _ = 𝟙 _ ⊗≫ M.X ◁ strandCrossing behind M.X X ▷ R ⊗≫
          (strandCrossing behind M.X X ▷ (M.X ⊗ R) ≫ (X ⊗ M.X) ◁ g) ⊗≫ X ◁ g := by
        rw [h.2]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

/-- An algebra that acts on an object of a row acts on the product of the row. -/
theorem isAction_passAlong {M : Mon B} (behind : Bool) : ∀ {n : ℕ} (X : Fin n → B) (p : Fin n)
    {a : M.X ⊗ X p ⟶ X p}, IsAction M a → IsAction M (passAlong behind X p a)
  | 0, _, p, _, _ => p.elim0
  | n + 1, X, p, a, h => by
    induction p using Fin.cases with
    | zero => exact isAction_whiskerRight h _
    | succ q => exact isAction_passOne (isAction_passAlong behind (fun i => X i.succ) q h) behind

/-- The sign of an action stays the same. -/
theorem isSignedAction_passAlong {A : Mon B} {s : ℤˣ} (behind : Bool) {n : ℕ} (X : Fin n → B)
    (p : Fin n) {a : A.X ⊗ X p ⟶ X p} (h : IsSignedAction A s a) :
    IsSignedAction A s (passAlong behind X p a) :=
  ⟨fun hs => isAction_passAlong behind X p (h.1 hs),
    fun hs => isAction_passAlong (M := Mon.braidedOpposite A) behind X p (h.2 hs)⟩

/-- Morphisms into the algebra pass along a row. -/
theorem passAlong_restrict (behind : Bool) {A A' : B} (f : A' ⟶ A) : ∀ {n : ℕ} (X : Fin n → B)
    (p : Fin n) (a : A ⊗ X p ⟶ X p),
      passAlong behind X p (f ▷ _ ≫ a) = f ▷ _ ≫ passAlong behind X p a
  | 0, _, p, _ => p.elim0
  | n + 1, X, p, a => by
    induction p using Fin.cases with
    | zero =>
      change (α_ _ _ _).inv ≫ (f ▷ _ ≫ a) ▷ _ = f ▷ _ ≫ (α_ _ _ _).inv ≫ a ▷ _
      monoidal
    | succ q =>
      change passOne behind (X 0) (passAlong behind (fun i => X i.succ) q (f ▷ _ ≫ a)) =
        f ▷ _ ≫ passOne behind (X 0) (passAlong behind (fun i => X i.succ) q a)
      rw [passAlong_restrict behind f]
      calc _ = 𝟙 _ ⊗≫ (strandCrossing behind A' (X 0) ≫ X 0 ◁ f) ▷
              orderedTensor (fun i => X i.succ) ⊗≫
            X 0 ◁ passAlong behind (fun i => X i.succ) q a := by monoidal
        _ = _ := by rw [← strandCrossing_naturality_left]; monoidal

end Pass

section Commute

variable {A C : B}

/-- Actions on the first of two objects that commute with each other. -/
theorem braidCommute_whiskerRight {X : B} {a : A ⊗ X ⟶ X} {c : C ⊗ X ⟶ X}
    (h : BraidCommute a c) (R : B) :
    BraidCommute ((α_ A X R).inv ≫ a ▷ R) ((α_ C X R).inv ≫ c ▷ R) := by
  rw [BraidCommute] at h ⊢
  calc _ = 𝟙 _ ⊗≫ (C ◁ a ≫ c) ▷ R := by monoidal
    _ = _ := by rw [h]; monoidal

/-- Actions on the second of two objects that commute with each other. -/
theorem braidCommute_passOne {X R : B} {g : A ⊗ R ⟶ R} {h : C ⊗ R ⟶ R} (hc : BraidCommute g h)
    {b b' : Bool} (hb : b = true ∨ b' = false) :
    BraidCommute (passOne b X g) (passOne b' X h) := by
  have key := strandCrossing_braiding A C X hb
  rw [BraidCommute] at hc ⊢
  calc _ = 𝟙 _ ⊗≫ C ◁ strandCrossing b A X ▷ R ⊗≫
        ((C ⊗ X) ◁ g ≫ strandCrossing b' C X ▷ R) ⊗≫ X ◁ h := by monoidal
    _ = 𝟙 _ ⊗≫ C ◁ strandCrossing b A X ▷ R ⊗≫ strandCrossing b' C X ▷ (A ⊗ R) ⊗≫
        X ◁ (C ◁ g ≫ h) := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (C ◁ strandCrossing b A X ≫ (α_ C X A).inv ≫ strandCrossing b' C X ▷ A ≫
        (α_ X C A).hom ≫ X ◁ (β_ C A).hom) ▷ R ⊗≫ X ◁ (A ◁ h ≫ g) := by rw [hc]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ C A).hom ▷ (X ⊗ R) ⊗≫ A ◁ strandCrossing b' C X ▷ R ⊗≫
        (strandCrossing b A X ▷ (C ⊗ R) ≫ (X ⊗ A) ◁ h) ⊗≫ X ◁ g := by rw [key]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- An action on the first of two objects commutes with one on the second, whose strand passes in
front. -/
theorem braidCommute_whiskerRight_passOne {X R : B} (a : A ⊗ X ⟶ X) (h : C ⊗ R ⟶ R) :
    BraidCommute ((α_ A X R).inv ≫ a ▷ R) (passOne false X h) := by
  have key := BraidedCategory.braiding_naturality_right C a
  rw [BraidedCategory.braiding_tensor_right_hom] at key
  rw [BraidCommute]
  calc _ = 𝟙 _ ⊗≫ (C ◁ a ≫ (β_ C X).hom) ▷ R ⊗≫ X ◁ h := by
        simp only [passOne, strandCrossing]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ C A).hom ▷ (X ⊗ R) ⊗≫ A ◁ (β_ C X).hom ▷ R ⊗≫
        (a ▷ (C ⊗ R) ≫ X ◁ h) := by rw [key]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [passOne, strandCrossing]; monoidal

/-- An action on the second of two objects, whose strand passes behind, commutes with one on the
first. -/
theorem braidCommute_passOne_whiskerRight {X R : B} (a : A ⊗ X ⟶ X) (h : C ⊗ R ⟶ R) :
    BraidCommute (passOne true X h) ((α_ A X R).inv ≫ a ▷ R) := by
  have key := strandCrossing_naturality_right true C a
  rw [strandCrossing_tensor_right] at key
  have hβ : (β_ A C).hom ≫ strandCrossing true C A = 𝟙 _ := (β_ A C).hom_inv_id
  rw [BraidCommute]
  symm
  calc _ = 𝟙 _ ⊗≫ (β_ A C).hom ▷ (X ⊗ R) ⊗≫ (C ◁ a ≫ strandCrossing true C X) ▷ R ⊗≫ X ◁ h := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((β_ A C).hom ≫ strandCrossing true C A) ▷ (X ⊗ R) ⊗≫
        A ◁ strandCrossing true C X ▷ R ⊗≫ (a ▷ (C ⊗ R) ≫ X ◁ h) := by rw [key]; monoidal
    _ = _ := by rw [hβ, ← whisker_exchange]; monoidal

/-- Two actions on the same object of a row that commute with each other, unless the strand of the
first passes in front and that of the second behind. -/
theorem braidCommute_passAlong {b b' : Bool} (hb : b = true ∨ b' = false) :
    ∀ {n : ℕ} (X : Fin n → B) (p : Fin n) {a : A ⊗ X p ⟶ X p} {c : C ⊗ X p ⟶ X p},
      BraidCommute a c → BraidCommute (passAlong b X p a) (passAlong b' X p c)
  | 0, _, p, _, _, _ => p.elim0
  | n + 1, X, p, a, c, h => by
    induction p using Fin.cases with
    | zero => exact braidCommute_whiskerRight h _
    | succ q => exact braidCommute_passOne (braidCommute_passAlong hb (fun i => X i.succ) q h) hb

/-- Actions on two objects of a row: the strand that goes further passes the other one in front of
it or behind it. -/
theorem braidCommute_passAlong_of_lt (b : Bool) : ∀ {n : ℕ} (X : Fin n → B) {p q : Fin n}
    (a : A ⊗ X p ⟶ X p) (c : C ⊗ X q ⟶ X q), p < q →
      BraidCommute (passAlong b X p a) (passAlong false X q c) ∧
        BraidCommute (passAlong true X q c) (passAlong b X p a)
  | 0, _, p, _, _, _, _ => p.elim0
  | n + 1, X, p, q, a, c, h => by
    induction q using Fin.cases with
    | zero => exact absurd h (Fin.not_lt_zero p)
    | succ q =>
      induction p using Fin.cases with
      | zero => exact ⟨braidCommute_whiskerRight_passOne _ _, braidCommute_passOne_whiskerRight _ _⟩
      | succ p =>
        have ih := braidCommute_passAlong_of_lt b (fun i => X i.succ) a c (Fin.succ_lt_succ_iff.1 h)
        exact ⟨braidCommute_passOne ih.1 (.inr rfl), braidCommute_passOne ih.2 (.inl rfl)⟩

end Commute

end FurtherNotions.RTDefect
