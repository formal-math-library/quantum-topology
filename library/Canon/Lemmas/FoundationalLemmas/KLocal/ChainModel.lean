import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Fin.Basic

/-!
# A model structure on a chain of four points

On the chain `0 → 1 → 2 → 3` invert the two outer steps. With all maps but `0 → 1` as cofibrations
and all maps but `2 → 3` as fibrations this is a model category, in which `1` is not cofibrant,
`2` is not fibrant and the homotopy category is the chain `0 → 1`. The middle step induces a
bijection on homotopy classes of maps into `3`, but none on those into `0`, although `0` is both
fibrant and cofibrant. So locality must look at maps between arbitrary objects.

## Main results

* `FoundationalLemmas.KLocal.Chain.not_bijective_middle`: the classes of maps into `0` see the
  middle step.
* `FoundationalLemmas.KLocal.Chain.not_isCofibrant_one`, `not_isFibrant_two`: neither end of the
  middle step is bifibrant.
-/

open CategoryTheory Limits HomotopicalAlgebra

namespace FoundationalLemmas.KLocal

/-- The chain of four points, as the carrier of a model structure. -/
def Chain : Type := Fin 4

namespace Chain

/-- The order of the chain. -/
instance linearOrder : LinearOrder Chain := inferInstanceAs (LinearOrder (Fin 4))

/-- The chain is bounded. -/
instance boundedOrder : BoundedOrder Chain := inferInstanceAs (BoundedOrder (Fin 4))

/-- A point of the chain. -/
def pt (i : Fin 4) : Chain := i

/-- The level of a point: the step it lies on after the collapse. -/
def levelOf (x : Fin 4) : Fin 2 := ⟨x.val / 2, Nat.div_lt_of_lt_mul x.isLt⟩

/-- The largest point of a level. -/
def topOf (x : Fin 2) : Fin 4 := ⟨2 * x.val + 1, by omega⟩

/-- The collapse is left adjoint to the largest point. -/
theorem levelOf_le_iff : ∀ (x : Fin 4) (y : Fin 2), levelOf x ≤ y ↔ x ≤ topOf y := by decide

/-- The functor that collapses the two outer steps. -/
def level : Chain ⥤ Fin 2 :=
  Monotone.functor (f := fun x : Chain => levelOf x)
    (show Monotone levelOf from fun _ _ h => Fin.le_def.2 (Nat.div_le_div_right (Fin.le_def.1 h)))

/-- The largest point of each level. -/
def top₂ : Fin 2 ⥤ Chain :=
  Monotone.functor (f := fun x : Fin 2 => pt (topOf x))
    (show Monotone topOf from fun _ _ h => Fin.le_def.2 (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Fin.le_def.1 h)) 1))

/-- Taking the largest point of a level is right adjoint to the collapse. -/
def levelAdj : level ⊣ top₂ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x y =>
        { toFun := fun h => homOfLE ((levelOf_le_iff x y).1 (leOfHom h))
          invFun := fun h => homOfLE ((levelOf_le_iff x y).2 (leOfHom h))
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ } }

/-- The fibrations of the chain. -/
instance fibrations : CategoryWithFibrations Chain :=
  ⟨fun a b _ => ¬(a = pt 2 ∧ b = pt 3)⟩

/-- The cofibrations of the chain. -/
instance cofibrations : CategoryWithCofibrations Chain :=
  ⟨fun a b _ => ¬(a = pt 0 ∧ b = pt 1)⟩

/-- The weak equivalences of the chain. -/
instance weakEquivalences : CategoryWithWeakEquivalences Chain :=
  ⟨(MorphismProperty.isomorphisms (Fin 2)).inverseImage level⟩

/-- All maps but the first step are cofibrations. -/
theorem cofibrations_iff {a b : Chain} (f : a ⟶ b) :
    HomotopicalAlgebra.cofibrations Chain f ↔ ¬(a = pt 0 ∧ b = pt 1) :=
  Iff.rfl

/-- All maps but the last step are fibrations. -/
theorem fibrations_iff {a b : Chain} (f : a ⟶ b) :
    HomotopicalAlgebra.fibrations Chain f ↔ ¬(a = pt 2 ∧ b = pt 3) :=
  Iff.rfl

/-- The weak equivalences stay inside a level. -/
theorem weakEquivalences_iff {a b : Chain} (f : a ⟶ b) :
    HomotopicalAlgebra.weakEquivalences Chain f ↔ levelOf a = levelOf b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨⟨g, -, -⟩⟩ := h
    exact le_antisymm (leOfHom (level.map f)) (leOfHom g)
  exact show IsIso (level.map f) from
    ⟨⟨homOfLE h.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- A retract of arrows of the chain has the same ends. -/
theorem isStableUnderRetracts (P : Chain → Chain → Prop) :
    MorphismProperty.IsStableUnderRetracts (fun a b (_ : a ⟶ b) => P a b) where
  of_retract {X Y Z W f g} h hg := by
    have h₁ : X = Z := le_antisymm (leOfHom h.i.left) (leOfHom h.r.left)
    have h₂ : Y = W := le_antisymm (leOfHom h.i.right) (leOfHom h.r.right)
    change P X Y
    rw [h₁, h₂]
    exact hg

/-- A square of the chain has a lift as soon as the orders allow one. -/
theorem hasLiftingProperty {a b x y : Chain} (i : a ⟶ b) (p : x ⟶ y)
    (h : a ≤ x → b ≤ y → b ≤ x) : HasLiftingProperty i p :=
  ⟨fun {f g} _ => ⟨⟨⟨homOfLE (h (leOfHom f) (leOfHom g)), Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩⟩⟩⟩

/-- The orders allow lifts of trivial cofibrations against fibrations. -/
theorem lift_trivialCofibration : ∀ a b x y : Fin 4, ¬(a = 0 ∧ b = 1) → levelOf a = levelOf b →
    ¬(x = 2 ∧ y = 3) → a ≤ b → x ≤ y → a ≤ x → b ≤ y → b ≤ x := by decide

/-- The orders allow lifts of cofibrations against trivial fibrations. -/
theorem lift_trivialFibration : ∀ a b x y : Fin 4, ¬(a = 0 ∧ b = 1) → levelOf x = levelOf y →
    ¬(x = 2 ∧ y = 3) → a ≤ b → x ≤ y → a ≤ x → b ≤ y → b ≤ x := by decide

/-- A map factors as a trivial cofibration followed by a fibration. -/
theorem exists_factor_trivialCofibration : ∀ a b : Fin 4, a ≤ b → ∃ m : Fin 4, a ≤ m ∧ m ≤ b ∧
    ¬(a = 0 ∧ m = 1) ∧ levelOf a = levelOf m ∧ ¬(m = 2 ∧ b = 3) := by decide

/-- A map factors as a cofibration followed by a trivial fibration. -/
theorem exists_factor_trivialFibration : ∀ a b : Fin 4, a ≤ b → ∃ m : Fin 4, a ≤ m ∧ m ≤ b ∧
    ¬(a = 0 ∧ m = 1) ∧ levelOf m = levelOf b ∧ ¬(m = 2 ∧ b = 3) := by decide

/-- The chain is a model category. -/
instance modelCategory : ModelCategory Chain where
  cm2 := by
    change ((MorphismProperty.isomorphisms (Fin 2)).inverseImage level).HasTwoOutOfThreeProperty
    infer_instance
  cm3a := by
    change ((MorphismProperty.isomorphisms (Fin 2)).inverseImage level).IsStableUnderRetracts
    infer_instance
  cm3b := isStableUnderRetracts _
  cm3c := isStableUnderRetracts _
  cm4a {a b x y} i p hi hw hp :=
    hasLiftingProperty i p (lift_trivialCofibration a b x y
      ((cofibrations_iff i).1 ((cofibration_iff i).1 hi))
      ((weakEquivalences_iff i).1 ((weakEquivalence_iff i).1 hw))
      ((fibrations_iff p).1 ((fibration_iff p).1 hp)) (leOfHom i) (leOfHom p))
  cm4b {a b x y} i p hi hp hw :=
    hasLiftingProperty i p (lift_trivialFibration a b x y
      ((cofibrations_iff i).1 ((cofibration_iff i).1 hi))
      ((weakEquivalences_iff p).1 ((weakEquivalence_iff p).1 hw))
      ((fibrations_iff p).1 ((fibration_iff p).1 hp)) (leOfHom i) (leOfHom p))
  cm5a := ⟨fun {a b} f => by
    obtain ⟨m, h₁, h₂, h₃, h₄, h₅⟩ :=
      exists_factor_trivialCofibration a b (leOfHom f)
    exact ⟨MorphismProperty.MapFactorizationData.mk (pt m) (homOfLE h₁) (homOfLE h₂)
      (Subsingleton.elim _ _) ⟨(cofibrations_iff _).2 h₃, (weakEquivalences_iff _).2 h₄⟩
      ((fibrations_iff _).2 h₅)⟩⟩
  cm5b := ⟨fun {a b} f => by
    obtain ⟨m, h₁, h₂, h₃, h₄, h₅⟩ :=
      exists_factor_trivialFibration a b (leOfHom f)
    exact ⟨MorphismProperty.MapFactorizationData.mk (pt m) (homOfLE h₁) (homOfLE h₂)
      (Subsingleton.elim _ _) ((cofibrations_iff _).2 h₃)
      ⟨(fibrations_iff _).2 h₅, (weakEquivalences_iff _).2 h₄⟩⟩⟩

/-- The collapse presents the homotopy category. -/
instance isLocalization_level :
    level.IsLocalization (HomotopicalAlgebra.weakEquivalences Chain) :=
  have : top₂.Full := ⟨fun {a b} f => ⟨homOfLE (by
    have h : ∀ a b : Fin 2, topOf a ≤ topOf b → a ≤ b := by decide
    exact h a b (leOfHom f)), Subsingleton.elim _ _⟩⟩
  have : top₂.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  levelAdj.isLocalization

/-- The middle step `1 → 2`. -/
def middle : pt 1 ⟶ pt 2 := homOfLE (show (1 : Fin 4) ≤ 2 by decide)

/-- The least point is fibrant. -/
theorem isFibrant_zero : IsFibrant (pt 0) :=
  (fibration_iff _).2 ((fibrations_iff _).2 fun h =>
    absurd h.1 (show (0 : Fin 4) ≠ 2 by decide))

/-- The greatest point is fibrant. -/
theorem isFibrant_three : IsFibrant (pt 3) :=
  (fibration_iff _).2 ((fibrations_iff _).2 fun h =>
    absurd h.1 (show (3 : Fin 4) ≠ 2 by decide))

/-- The source of the middle step is not cofibrant. -/
theorem not_isCofibrant_one : ¬ IsCofibrant (pt 1) := fun h =>
  (cofibrations_iff _).1 ((cofibration_iff _).1 h)
    ⟨le_antisymm (leOfHom (initial.to (pt 0))) (Fin.zero_le _), rfl⟩

/-- The target of the middle step is not fibrant. -/
theorem not_isFibrant_two : ¬ IsFibrant (pt 2) := fun h =>
  (fibrations_iff _).1 ((fibration_iff _).1 h)
    ⟨rfl, le_antisymm (Fin.le_last _) (leOfHom (terminal.from (pt 3)))⟩

/-- The middle step induces no bijection on homotopy classes of maps into the least point. -/
theorem not_bijective_middle :
    ¬ Function.Bijective fun g : level.obj (pt 2) ⟶ level.obj (pt 0) ↦ level.map middle ≫ g :=
  fun h => absurd
    (leOfHom (h.2 (homOfLE (show level.obj (pt 1) ≤ level.obj (pt 0) by decide))).choose)
    (by decide)

/-- The middle step induces a bijection on homotopy classes of maps into the greatest point. -/
theorem bijective_middle :
    Function.Bijective fun g : level.obj (pt 2) ⟶ level.obj (pt 3) ↦ level.map middle ≫ g :=
  ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨homOfLE (show level.obj (pt 2) ≤ level.obj (pt 3) by decide),
      Subsingleton.elim _ _⟩⟩

end Chain

end FoundationalLemmas.KLocal
