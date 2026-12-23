import Canon.Lemmas.FoundationalLemmas.KLocal.ChainModel

/-!
# A second model structure on the chain of four points

On the chain `0 → 1 → 2 → 3` with the two outer steps inverted, take as fibrations the maps that
leave `0` only by the identity and as cofibrations the maps that reach `3` only by the identity.
This is a model category in which `0` is not fibrant and `3` is not cofibrant. The long map
`0 → 3` runs from the one to the other, is neither a fibration nor a cofibration, and induces no
bijection on homotopy classes of maps into the fibrant point `1`. So locality is tested on all
maps of the class, whatever their ends.

## Main results

* `FoundationalLemmas.KLocal.FoldedChain.not_bijective_long`: the classes of maps into `1` see the
  long map.
* `FoundationalLemmas.KLocal.FoldedChain.isFibrant_one`: the point `1` is fibrant.
-/

open CategoryTheory Limits HomotopicalAlgebra

namespace FoundationalLemmas.KLocal

/-- The chain of four points, as the carrier of the second model structure. -/
def FoldedChain : Type := Fin 4

namespace FoldedChain

/-- The order of the chain. -/
instance linearOrder : LinearOrder FoldedChain := inferInstanceAs (LinearOrder (Fin 4))

/-- The chain is bounded. -/
instance boundedOrder : BoundedOrder FoldedChain := inferInstanceAs (BoundedOrder (Fin 4))

/-- A point of the chain. -/
def pt (i : Fin 4) : FoldedChain := i

/-- The functor that collapses the two outer steps. -/
def level : FoldedChain ⥤ Fin 2 :=
  Monotone.functor (f := fun x : FoldedChain => Chain.levelOf x)
    (show Monotone Chain.levelOf from fun _ _ h =>
      Fin.le_def.2 (Nat.div_le_div_right (Fin.le_def.1 h)))

/-- The largest point of each level. -/
def top₂ : Fin 2 ⥤ FoldedChain :=
  Monotone.functor (f := fun x : Fin 2 => pt (Chain.topOf x))
    (show Monotone Chain.topOf from fun _ _ h => Fin.le_def.2 (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Fin.le_def.1 h)) 1))

/-- Taking the largest point of a level is right adjoint to the collapse. -/
def levelAdj : level ⊣ top₂ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x y =>
        { toFun := fun h => homOfLE ((Chain.levelOf_le_iff x y).1 (leOfHom h))
          invFun := fun h => homOfLE ((Chain.levelOf_le_iff x y).2 (leOfHom h))
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ } }

/-- The fibrations: `0` is left only by the identity. -/
instance fibrations : CategoryWithFibrations FoldedChain :=
  ⟨fun a b _ => ¬(a = pt 0 ∧ b ≠ pt 0)⟩

/-- The cofibrations: `3` is reached only by the identity. -/
instance cofibrations : CategoryWithCofibrations FoldedChain :=
  ⟨fun a b _ => ¬(a ≠ pt 3 ∧ b = pt 3)⟩

/-- The weak equivalences of the chain. -/
instance weakEquivalences : CategoryWithWeakEquivalences FoldedChain :=
  ⟨(MorphismProperty.isomorphisms (Fin 2)).inverseImage level⟩

/-- The cofibrations, read on a map. -/
theorem cofibrations_iff {a b : FoldedChain} (f : a ⟶ b) :
    HomotopicalAlgebra.cofibrations FoldedChain f ↔ ¬(a ≠ pt 3 ∧ b = pt 3) :=
  Iff.rfl

/-- The fibrations, read on a map. -/
theorem fibrations_iff {a b : FoldedChain} (f : a ⟶ b) :
    HomotopicalAlgebra.fibrations FoldedChain f ↔ ¬(a = pt 0 ∧ b ≠ pt 0) :=
  Iff.rfl

/-- The weak equivalences stay inside a level. -/
theorem weakEquivalences_iff {a b : FoldedChain} (f : a ⟶ b) :
    HomotopicalAlgebra.weakEquivalences FoldedChain f ↔ Chain.levelOf a = Chain.levelOf b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨⟨g, -, -⟩⟩ := h
    exact le_antisymm (leOfHom (level.map f)) (leOfHom g)
  exact show IsIso (level.map f) from
    ⟨⟨homOfLE h.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- A retract of arrows of the chain has the same ends. -/
theorem isStableUnderRetracts (P : FoldedChain → FoldedChain → Prop) :
    MorphismProperty.IsStableUnderRetracts (fun a b (_ : a ⟶ b) => P a b) where
  of_retract {X Y Z W f g} h hg := by
    have h₁ : X = Z := le_antisymm (leOfHom h.i.left) (leOfHom h.r.left)
    have h₂ : Y = W := le_antisymm (leOfHom h.i.right) (leOfHom h.r.right)
    change P X Y
    rw [h₁, h₂]
    exact hg

/-- A square of the chain has a lift as soon as the orders allow one. -/
theorem hasLiftingProperty {a b x y : FoldedChain} (i : a ⟶ b) (p : x ⟶ y)
    (h : a ≤ x → b ≤ y → b ≤ x) : HasLiftingProperty i p :=
  ⟨fun {f g} _ => ⟨⟨⟨homOfLE (h (leOfHom f) (leOfHom g)), Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩⟩⟩⟩

/-- The orders allow lifts of trivial cofibrations against fibrations. -/
theorem lift_trivialCofibration : ∀ a b x y : Fin 4, ¬(a ≠ 3 ∧ b = 3) → Chain.levelOf a = Chain.levelOf b →
    ¬(x = 0 ∧ y ≠ 0) → a ≤ b → x ≤ y → a ≤ x → b ≤ y → b ≤ x := by decide

/-- The orders allow lifts of cofibrations against trivial fibrations. -/
theorem lift_trivialFibration : ∀ a b x y : Fin 4, ¬(a ≠ 3 ∧ b = 3) → Chain.levelOf x = Chain.levelOf y →
    ¬(x = 0 ∧ y ≠ 0) → a ≤ b → x ≤ y → a ≤ x → b ≤ y → b ≤ x := by decide

/-- A map factors as a trivial cofibration followed by a fibration. -/
theorem exists_factor_trivialCofibration : ∀ a b : Fin 4, a ≤ b → ∃ m : Fin 4, a ≤ m ∧ m ≤ b ∧
    ¬(a ≠ 3 ∧ m = 3) ∧ Chain.levelOf a = Chain.levelOf m ∧ ¬(m = 0 ∧ b ≠ 0) := by decide

/-- A map factors as a cofibration followed by a trivial fibration. -/
theorem exists_factor_trivialFibration : ∀ a b : Fin 4, a ≤ b → ∃ m : Fin 4, a ≤ m ∧ m ≤ b ∧
    ¬(a ≠ 3 ∧ m = 3) ∧ Chain.levelOf m = Chain.levelOf b ∧ ¬(m = 0 ∧ b ≠ 0) := by decide

/-- The chain is a model category. -/
instance modelCategory : ModelCategory FoldedChain where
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
    level.IsLocalization (HomotopicalAlgebra.weakEquivalences FoldedChain) :=
  have : top₂.Full := ⟨fun {a b} f => ⟨homOfLE (by
    have h : ∀ a b : Fin 2, Chain.topOf a ≤ Chain.topOf b → a ≤ b := by decide
    exact h a b (leOfHom f)), Subsingleton.elim _ _⟩⟩
  have : top₂.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  levelAdj.isLocalization

/-- The long map `0 → 3`. -/
def long : pt 0 ⟶ pt 3 := homOfLE (show (0 : Fin 4) ≤ 3 by decide)

/-- The point `1` is fibrant. -/
theorem isFibrant_one : IsFibrant (pt 1) :=
  (fibration_iff _).2 ((fibrations_iff _).2 fun h =>
    absurd h.1 (show (1 : Fin 4) ≠ 0 by decide))

/-- The source of the long map is not fibrant. -/
theorem not_isFibrant_zero : ¬ IsFibrant (pt 0) := fun h =>
  (fibrations_iff _).1 ((fibration_iff _).1 h)
    ⟨rfl, fun h' => absurd ((leOfHom (terminal.from (pt 3))).trans_eq h')
      (show ¬(3 : Fin 4) ≤ 0 by decide)⟩

/-- The target of the long map is not cofibrant. -/
theorem not_isCofibrant_three : ¬ IsCofibrant (pt 3) := fun h =>
  (cofibrations_iff _).1 ((cofibration_iff _).1 h)
    ⟨fun h' => absurd ((leOfHom (initial.to (pt 0))).trans' h'.ge)
      (show ¬(3 : Fin 4) ≤ 0 by decide), rfl⟩

/-- The long map is not a cofibration. -/
theorem not_cofibration_long : ¬ Cofibration long := fun h =>
  (cofibrations_iff _).1 ((cofibration_iff _).1 h)
    ⟨show (0 : Fin 4) ≠ 3 by decide, rfl⟩

/-- The long map is not a fibration. -/
theorem not_fibration_long : ¬ Fibration long := fun h =>
  (fibrations_iff _).1 ((fibration_iff _).1 h)
    ⟨rfl, show (3 : Fin 4) ≠ 0 by decide⟩

/-- The long map induces no bijection on homotopy classes of maps into `1`. -/
theorem not_bijective_long :
    ¬ Function.Bijective fun g : level.obj (pt 3) ⟶ level.obj (pt 1) ↦ level.map long ≫ g :=
  fun h => absurd
    (leOfHom (h.2 (homOfLE (show level.obj (pt 0) ≤ level.obj (pt 1) by decide))).choose)
    (by decide)

end FoldedChain

end FoundationalLemmas.KLocal
