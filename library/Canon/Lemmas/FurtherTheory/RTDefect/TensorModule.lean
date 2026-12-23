/-
Modules over a tensor product of algebras in a braided category.
-/
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Lemmas.DefectTQFT.RTDefect.PairAction
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.Data.Fin.SuccPred

/-!
# Modules over a tensor product of algebras

In a braided category a module over `A₁ ⊗ ⋯ ⊗ Aₙ` is an object with an action of every `Aᵢ` such
that any two of them commute up to the braiding.

## Main results

* `FurtherTheory.RTDefect.isAction_jointAction`: commuting actions are one of the tensor product.
* `FurtherTheory.RTDefect.IsAction.eq_jointAction`, `FurtherTheory.RTDefect.IsAction.comm_factorHom`:
  every action of the tensor product arises in this way.
* `FurtherTheory.RTDefect.isAction_braidedOpposite_iff`: right actions and the opposite algebra.
-/

open CategoryTheory MonoidalCategory MonObj DefectTQFT.RTDefect

universe v u

namespace FurtherTheory.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The tensor product of a list of algebras, in its order. -/
def tensorAlgebra : ∀ {n : ℕ}, (Fin n → Mon C) → Mon C
  | 0, _ => 𝟙_ (Mon C)
  | _ + 1, A => A 0 ⊗ tensorAlgebra fun i => A i.succ

/-- All the actions one after the other, the last one first. -/
def jointAction : ∀ {n : ℕ} (A : Fin n → Mon C) {M : C}, (∀ i, (A i).X ⊗ M ⟶ M) →
    ((tensorAlgebra A).X ⊗ M ⟶ M)
  | 0, _, M, _ => (λ_ M).hom
  | _ + 1, A, _, act => jointAct (act 0) (jointAction (fun i => A i.succ) fun i => act i.succ)

/-- Two maps `X ⊗ M ⟶ M` and `Y ⊗ M ⟶ M` commute up to the braiding, `X` standing first. -/
def BraidCommute {X Y M : C} (a : X ⊗ M ⟶ M) (b : Y ⊗ M ⟶ M) : Prop :=
  Y ◁ a ≫ b = (α_ Y X M).inv ≫ (β_ Y X).hom ▷ M ≫ (α_ X Y M).hom ≫ X ◁ b ≫ a

/-- The unit of an algebra, as a map from the trivial algebra. -/
def unitHom (A : Mon C) : 𝟙_ (Mon C) ⟶ A :=
  (Mon.uniqueHomFromTrivial A).default

theorem unitHom_hom (A : Mon C) : (unitHom A).hom = η[A.X] :=
  rfl

/-- The first factor of a tensor product of algebras, included by the unit of the second. -/
def inclFst (A D : Mon C) : A ⟶ A ⊗ D :=
  (ρ_ A).inv ≫ A ◁ unitHom D

/-- The second factor, included by the unit of the first. -/
def inclSnd (A D : Mon C) : D ⟶ A ⊗ D :=
  (λ_ D).inv ≫ unitHom A ▷ D

theorem inclFst_hom (A D : Mon C) : (inclFst A D).hom = (ρ_ A.X).inv ≫ A.X ◁ η[D.X] :=
  rfl

theorem inclSnd_hom (A D : Mon C) : (inclSnd A D).hom = (λ_ D.X).inv ≫ η[A.X] ▷ D.X :=
  rfl

/-- The product of the two included factors is the identity. -/
theorem incl_mul (A D : Mon C) :
    ((inclFst A D).hom ⊗ₘ (inclSnd A D).hom) ≫ μ[(A ⊗ D : Mon C).X] = 𝟙 (A.X ⊗ D.X) := by
  have h : ((ρ_ A.X).inv ≫ A.X ◁ η[D.X]) ⊗ₘ ((λ_ D.X).inv ≫ η[A.X] ▷ D.X) =
      ((ρ_ A.X).inv ⊗ₘ (λ_ D.X).inv) ≫ ((𝟙 A.X ⊗ₘ η[D.X]) ⊗ₘ (η[A.X] ⊗ₘ 𝟙 D.X)) := by
    simp
  rw [inclFst_hom, inclSnd_hom, Mon.tensorObj_mul, h, Category.assoc, tensorμ_natural_assoc,
    tensorHom_comp_tensorHom, id_tensorHom, tensorHom_id, MonObj.mul_one, MonObj.one_mul, tensorμ,
    braiding_tensorUnit_left]
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- A map `A ⊗ M ⟶ M` is an action of the algebra `A`. -/
def IsAction (A : Mon C) {M : C} (a : A.X ⊗ M ⟶ M) : Prop :=
  η[A.X] ▷ M ≫ a = (λ_ M).hom ∧ μ[A.X] ▷ M ≫ a = (α_ _ _ M).hom ≫ A.X ◁ a ≫ a

omit [BraidedCategory C] in
/-- Restricting an action along a map of algebras gives an action. -/
theorem IsAction.restrict {A D : Mon C} (f : A ⟶ D) {M : C} {a : D.X ⊗ M ⟶ M}
    (h : IsAction D a) : IsAction A (f.hom ▷ M ≫ a) := by
  refine ⟨?_, ?_⟩
  · rw [← comp_whiskerRight_assoc, IsMonHom.one_hom, h.1]
  · rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom, comp_whiskerRight_assoc, h.2,
      MonoidalCategory.tensorHom_def]
    calc _ = 𝟙 _ ⊗≫ f.hom ▷ (A.X ⊗ M) ⊗≫ (D.X ◁ (f.hom ▷ M ≫ a) ≫ a) := by monoidal
      _ = 𝟙 _ ⊗≫ (f.hom ▷ (A.X ⊗ M) ≫ D.X ◁ (f.hom ▷ M ≫ a)) ≫ a := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

/-- An action of a tensor product is that of its first factor after that of its second. -/
theorem IsAction.eq_jointAct {A D : Mon C} {M : C} {m : (A ⊗ D : Mon C).X ⊗ M ⟶ M}
    (h : IsAction (A ⊗ D) m) :
    m = jointAct ((inclFst A D).hom ▷ M ≫ m) ((inclSnd A D).hom ▷ M ≫ m) := by
  have h2 := congrArg (((inclFst A D).hom ⊗ₘ (inclSnd A D).hom) ▷ M ≫ ·) h.2
  rw [← comp_whiskerRight_assoc, incl_mul] at h2
  calc m = 𝟙 (A.X ⊗ D.X) ▷ M ≫ m := by rw [id_whiskerRight]; exact (Category.id_comp m).symm
    _ = _ := h2
    _ = 𝟙 _ ⊗≫ ((inclFst A D).hom ▷ (D.X ⊗ M) ≫ (A ⊗ D : Mon C).X ◁ ((inclSnd A D).hom ▷ M ≫ m)) ≫
        m := by
      rw [MonoidalCategory.tensorHom_def]; monoidal
    _ = _ := by rw [← whisker_exchange, jointAct]; monoidal

/-- Two actions that commute up to the braiding are an action of the tensor product. -/
theorem IsAction.joint {A D : Mon C} {M : C} {a : A.X ⊗ M ⟶ M} {b : D.X ⊗ M ⟶ M}
    (ha : IsAction A a) (hb : IsAction D b) (h : BraidCommute a b) :
    IsAction (A ⊗ D) (jointAct a b) := by
  refine ⟨?_, tensor_action _ _ a b ha.2 hb.2 h⟩
  rw [Mon.tensorObj_one, jointAct, MonoidalCategory.tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ (η[A.X] ▷ (𝟙_ C ⊗ M) ≫ A.X ◁ (η[D.X] ▷ M ≫ b)) ≫ a := by monoidal
    _ = 𝟙 _ ⊗≫ (η[D.X] ▷ M ≫ b) ⊗≫ (η[A.X] ▷ M ≫ a) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ha.1, hb.1]; monoidal

/-- The two factors of a tensor product act by actions that commute up to the braiding. -/
theorem IsAction.comm {A D : Mon C} {M : C} {m : (A ⊗ D : Mon C).X ⊗ M ⟶ M}
    (h : IsAction (A ⊗ D) m) :
    BraidCommute ((inclFst A D).hom ▷ M ≫ m) ((inclSnd A D).hom ▷ M ≫ m) := by
  refine comm_of_tensor_action μ[A.X] μ[D.X] η[A.X] η[D.X] _ _ (h.restrict (inclFst A D)).1
    (h.restrict (inclSnd A D)).1 (MonObj.one_mul _) (MonObj.mul_one _) ?_
  rw [← h.eq_jointAct]
  exact h.2

/-- The first factor acts through the first action. -/
theorem inclFst_jointAct {A D : Mon C} {M : C} (a : A.X ⊗ M ⟶ M) {b : D.X ⊗ M ⟶ M}
    (hb : η[D.X] ▷ M ≫ b = (λ_ M).hom) : (inclFst A D).hom ▷ M ≫ jointAct a b = a := by
  rw [inclFst_hom, jointAct]
  calc _ = 𝟙 _ ⊗≫ A.X ◁ (η[D.X] ▷ M ≫ b) ≫ a := by monoidal
    _ = _ := by rw [hb]; monoidal

/-- The second factor acts through the second action. -/
theorem inclSnd_jointAct {A D : Mon C} {M : C} {a : A.X ⊗ M ⟶ M} (b : D.X ⊗ M ⟶ M)
    (ha : η[A.X] ▷ M ≫ a = (λ_ M).hom) : (inclSnd A D).hom ▷ M ≫ jointAct a b = b := by
  rw [inclSnd_hom, jointAct]
  calc _ = 𝟙 _ ⊗≫ (η[A.X] ▷ (D.X ⊗ M) ≫ A.X ◁ b) ≫ a := by monoidal
    _ = 𝟙 _ ⊗≫ b ⊗≫ (η[A.X] ▷ M ≫ a) := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ha]; monoidal

/-- An action that commutes with two others commutes with their joint action. -/
theorem BraidCommute.joint {X Y Z M : C} {a : X ⊗ M ⟶ M} {b : Y ⊗ M ⟶ M} {c : Z ⊗ M ⟶ M}
    (hb : BraidCommute a b) (hc : BraidCommute a c) : BraidCommute a (jointAct b c) := by
  simp only [BraidCommute, jointAct] at hb hc ⊢
  calc _ = 𝟙 _ ⊗≫ Y ◁ (Z ◁ a ≫ c) ≫ b := by monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (β_ Z X).hom ▷ M ⊗≫ (Y ⊗ X) ◁ c ⊗≫ (Y ◁ a ≫ b) := by rw [hc]; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (β_ Z X).hom ▷ M ⊗≫ ((Y ⊗ X) ◁ c ≫ (β_ Y X).hom ▷ M) ⊗≫ X ◁ b ≫ a := by
      rw [hb]; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (β_ Z X).hom ▷ M ⊗≫ (β_ Y X).hom ▷ (Z ⊗ M) ⊗≫ X ◁ (Y ◁ c ≫ b) ≫ a := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [BraidedCategory.braiding_tensor_left_hom]; monoidal

omit [BraidedCategory C] in
/-- Commuting is kept by restriction along a map into the second object. -/
theorem BraidCommute.restrict [BraidedCategory C] {X Y Z M : C} {a : X ⊗ M ⟶ M} {b : Y ⊗ M ⟶ M}
    (h : BraidCommute a b) (f : Z ⟶ Y) : BraidCommute a (f ▷ M ≫ b) := by
  simp only [BraidCommute] at h ⊢
  calc _ = (Z ◁ a ≫ f ▷ M) ≫ b := by rw [Category.assoc]
    _ = 𝟙 _ ⊗≫ f ▷ (X ⊗ M) ⊗≫ (Y ◁ a ≫ b) := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ X ≫ (β_ Y X).hom) ▷ M ⊗≫ X ◁ b ≫ a := by rw [h]; monoidal
    _ = _ := by rw [BraidedCategory.braiding_naturality_left]; monoidal

/-- A factor of the tensor product of a list, included by the units of the others. -/
def factorHom : ∀ {n : ℕ} (A : Fin n → Mon C) (i : Fin n), A i ⟶ tensorAlgebra A
  | _ + 1, A, i => i.cases (motive := fun i => A i ⟶ tensorAlgebra A)
      (inclFst (A 0) (tensorAlgebra fun i => A i.succ))
      fun j => factorHom (fun i => A i.succ) j ≫ inclSnd (A 0) (tensorAlgebra fun i => A i.succ)

/-- An action that commutes with all the actions of a list commutes with their joint action. -/
theorem braidCommute_jointAction {X M : C} {a : X ⊗ M ⟶ M} :
    ∀ {n : ℕ} (A : Fin n → Mon C) {act : ∀ i, (A i).X ⊗ M ⟶ M},
      (∀ i, BraidCommute a (act i)) → BraidCommute a (jointAction A act)
  | 0, _, _, _ => by
    simp only [BraidCommute, jointAction]
    change 𝟙_ C ◁ a ≫ (λ_ M).hom =
      (α_ (𝟙_ C) X M).inv ≫ (β_ (𝟙_ C) X).hom ▷ M ≫ (α_ X (𝟙_ C) M).hom ≫ X ◁ (λ_ M).hom ≫ a
    rw [braiding_tensorUnit_left]
    monoidal
  | _ + 1, A, _, h => (h 0).joint (braidCommute_jointAction (fun i => A i.succ) fun i => h i.succ)

/-- Actions that commute up to the braiding in the order of the list are together an action of the
tensor product. -/
theorem isAction_jointAction {M : C} :
    ∀ {n : ℕ} (A : Fin n → Mon C) {act : ∀ i, (A i).X ⊗ M ⟶ M},
      (∀ i, IsAction (A i) (act i)) → (∀ i j, i < j → BraidCommute (act i) (act j)) →
      IsAction (tensorAlgebra A) (jointAction A act)
  | 0, _, _, _, _ => by
    refine ⟨?_, ?_⟩
    · change 𝟙 (𝟙_ C) ▷ M ≫ (λ_ M).hom = (λ_ M).hom
      simp
    · change (λ_ (𝟙_ C)).hom ▷ M ≫ (λ_ M).hom =
        (α_ (𝟙_ C) (𝟙_ C) M).hom ≫ 𝟙_ C ◁ (λ_ M).hom ≫ (λ_ M).hom
      monoidal
  | _ + 1, A, _, h, hc => (h 0).joint
      (isAction_jointAction (fun i => A i.succ) (fun i => h i.succ)
        fun _ _ hij => hc _ _ (Fin.succ_lt_succ_iff.2 hij))
      (braidCommute_jointAction _ fun i => hc _ _ i.succ_pos)

/-- Restricted to one factor, the joint action is the action of this factor. -/
theorem factorHom_jointAction {M : C} :
    ∀ {n : ℕ} (A : Fin n → Mon C) {act : ∀ i, (A i).X ⊗ M ⟶ M},
      (∀ i, IsAction (A i) (act i)) → (∀ i j, i < j → BraidCommute (act i) (act j)) →
      ∀ i, (factorHom A i).hom ▷ M ≫ jointAction A act = act i
  | _ + 1, A, act, h, hc, i => by
    have hr := isAction_jointAction (fun i => A i.succ) (fun i => h i.succ)
        fun _ _ hij => hc _ _ (Fin.succ_lt_succ_iff.2 hij)
    refine i.cases ?_ fun j => ?_
    · exact inclFst_jointAct (act 0) hr.1
    · change ((factorHom (fun i => A i.succ) j).hom ≫ (inclSnd _ _).hom) ▷ M ≫
        jointAct (act 0) (jointAction (fun i => A i.succ) fun i => act i.succ) = act j.succ
      rw [comp_whiskerRight_assoc, inclSnd_jointAct _ (h 0).1]
      exact factorHom_jointAction (fun i => A i.succ) (fun i => h i.succ)
        (fun _ _ hij => hc _ _ (Fin.succ_lt_succ_iff.2 hij)) j

/-- An action of the tensor product is the joint action of its restrictions. -/
theorem IsAction.eq_jointAction {M : C} :
    ∀ {n : ℕ} (A : Fin n → Mon C) {m : (tensorAlgebra A).X ⊗ M ⟶ M}, IsAction (tensorAlgebra A) m →
      m = jointAction A fun i => (factorHom A i).hom ▷ M ≫ m
  | 0, _, m, h => by
    have := h.1
    change 𝟙 (𝟙_ C) ▷ M ≫ m = (λ_ M).hom at this
    rw [id_whiskerRight] at this
    exact (Category.id_comp m).symm.trans this
  | _ + 1, A, m, h => by
    refine h.eq_jointAct.trans ?_
    refine congrArg (jointAct _) (((h.restrict (inclSnd _ _)).eq_jointAction _).trans ?_)
    exact congrArg (jointAction _) (funext fun i => (comp_whiskerRight_assoc _ _ M m).symm)

/-- The restrictions of an action of the tensor product commute up to the braiding. -/
theorem IsAction.comm_factorHom {M : C} :
    ∀ {n : ℕ} (A : Fin n → Mon C) {m : (tensorAlgebra A).X ⊗ M ⟶ M}, IsAction (tensorAlgebra A) m →
      ∀ i j, i < j → BraidCommute ((factorHom A i).hom ▷ M ≫ m) ((factorHom A j).hom ▷ M ≫ m)
  | _ + 1, A, m, h, i, j, hij => by
    have hs : ∀ j, (factorHom A j.succ).hom ▷ M ≫ m =
        (factorHom (fun i => A i.succ) j).hom ▷ M ≫ (inclSnd _ _).hom ▷ M ≫ m := fun j =>
      comp_whiskerRight_assoc _ _ M m
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
    rw [hs]
    obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
    · exact h.comm.restrict _
    · rw [hs]
      exact (h.restrict (inclSnd _ _)).comm_factorHom _ i j (Fin.succ_lt_succ_iff.1 hij)

/-- A map `X ⊗ D ⟶ X` is a right action of the algebra `D`. -/
def IsRightAction (D : Mon C) {X : C} (r : X ⊗ D.X ⟶ X) : Prop :=
  X ◁ η[D.X] ≫ r = (ρ_ X).hom ∧ X ◁ μ[D.X] ≫ r = (α_ X _ _).inv ≫ r ▷ D.X ≫ r

/-- A right action is an action of the opposite algebra after the braiding. -/
theorem isAction_braidedOpposite_iff (D : Mon C) {X : C} (r : X ⊗ D.X ⟶ X) :
    IsAction (Mon.braidedOpposite D) ((β_ D.X X).hom ≫ r) ↔ IsRightAction D r := by
  have h1 : η[D.X] ▷ X ≫ (β_ D.X X).hom ≫ r = (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ η[D.X] ≫ r := by
    rw [BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left]
    simp
  have h2 : ((β_ D.X D.X).hom ≫ μ[D.X]) ▷ X ≫ (β_ D.X X).hom ≫ r =
      ((β_ D.X D.X).hom ▷ X ≫ (β_ (D.X ⊗ D.X) X).hom) ≫ X ◁ μ[D.X] ≫ r := by
    rw [comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left_assoc, Category.assoc]
  have h3 : (α_ D.X D.X X).hom ≫ D.X ◁ ((β_ D.X X).hom ≫ r) ≫ (β_ D.X X).hom ≫ r =
      ((β_ D.X D.X).hom ▷ X ≫ (β_ (D.X ⊗ D.X) X).hom) ≫ (α_ X _ _).inv ≫ r ▷ D.X ≫ r := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_right_hom,
      BraidedCategory.braiding_tensor_left_hom]
    simp only [Category.assoc]
  refine and_congr ?_ ?_
  · change η[D.X] ▷ X ≫ (β_ D.X X).hom ≫ r = (λ_ X).hom ↔ _
    rw [h1, ← Iso.eq_inv_comp, Iso.inv_hom_id, Iso.inv_comp_eq, Category.comp_id]
  · change ((β_ D.X D.X).hom ≫ μ[D.X]) ▷ X ≫ (β_ D.X X).hom ≫ r =
      (α_ D.X D.X X).hom ≫ D.X ◁ ((β_ D.X X).hom ≫ r) ≫ (β_ D.X X).hom ≫ r ↔ _
    rw [h2, h3, cancel_epi]

/-- A right action is compatible with a left one exactly when the action of the opposite algebra
commutes with it up to the braiding. -/
theorem braidCommute_iff {A D X : C} (l : A ⊗ X ⟶ X) (r : X ⊗ D ⟶ X) :
    BraidCommute l ((β_ D X).hom ≫ r) ↔ l ▷ D ≫ r = (α_ A X D).hom ≫ A ◁ r ≫ l := by
  have h1 : D ◁ l ≫ (β_ D X).hom ≫ r = (β_ D (A ⊗ X)).hom ≫ l ▷ D ≫ r := by
    rw [BraidedCategory.braiding_naturality_right_assoc]
  have h2 : (α_ D A X).inv ≫ (β_ D A).hom ▷ X ≫ (α_ A D X).hom ≫ A ◁ ((β_ D X).hom ≫ r) ≫ l =
      (β_ D (A ⊗ X)).hom ≫ (α_ A X D).hom ≫ A ◁ r ≫ l := by
    rw [BraidedCategory.braiding_tensor_right_hom]
    simp
  rw [BraidCommute, h1, h2, cancel_epi]

end FurtherTheory.RTDefect
