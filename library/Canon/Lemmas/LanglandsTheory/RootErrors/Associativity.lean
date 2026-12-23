import Canon.Lemmas.LanglandsTheory.RootedMorphisms.Examples
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepOperations

/-!
# Products of roots need not associate

Over three steps at one point the unit lines with the product of an earlier and a later run negated
when the earlier is a single step have bijective products, compatible with the squares and the same
in either order, that are not associative: associativity is a condition of its own on roots.

## Main definitions

* `LanglandsTheory.RootErrors.threeSteps`: three steps at one point of the base, trivial bundles.
* `LanglandsTheory.RootErrors.negatedMul`: the product negated after a first single step.

## Main results

* `LanglandsTheory.RootErrors.bijective_negatedMul`, `isSquareMul_negatedMul`,
  `isSwappedMul_negatedMul`: the products have the other properties of products of roots.
* `LanglandsTheory.RootErrors.exists_not_isAssociativeMul`: they do not associate.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands TensorProduct

namespace LanglandsTheory.RootErrors

open LanglandsStatement LanglandsStatement.RootedPointFixtures RootedMorphisms

/-- Three steps at one label. -/
abbrev threeOperation : FactorisationOperation.{w} where
  src := UnitAssociative.steps 3
  tgt := UnitAssociative.steps 1
  root := (0 : Fin 1)
  hom := UnitAssociative.stepsMap (UnitAssociative.all 3) (UnitAssociative.surjective_all 2)

/-- A step comes before another exactly by position. -/
theorem lt_of_transGen {a b : Fin 3}
    (h : Relation.TransGen (FactorisationOperation.Precedes threeOperation.{w}) a b) :
    a.val < b.val := by
  induction h with
  | single h => obtain ⟨_, -, -, h⟩ := h; exact h
  | tail _ h ih => obtain ⟨_, -, -, h⟩ := h; exact ih.trans h

/-- The steps from position `i` to position `j`. -/
def stepsRun (i j : Fin 3) (h : i ≤ j) : RootSet threeOperation.{w} where
  carrier := Set.Icc i j
  subset_heckeInputs _ _ := ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  nonempty := ⟨i, le_rfl, h⟩
  mem_of_between ha hb h₁ h₂ :=
    ⟨ha.1.trans (le_of_lt (lt_of_transGen h₁)), (le_of_lt (lt_of_transGen h₂)).trans hb.2⟩

/-- Consecutive runs are split. -/
theorem isSplit_stepsRun (i j l m : Fin 3) (hij : i ≤ j) (hlm : l ≤ m) (e : l.val = j.val + 1) :
    RootSet.IsSplit (stepsRun.{w} i j hij) (stepsRun l m hlm)
      (stepsRun i m (hij.trans (Fin.le_def.2 (by omega) : j ≤ l) |>.trans hlm)) where
  union_eq := by
    ext a
    change (i ≤ a ∧ a ≤ j ∨ l ≤ a ∧ a ≤ m) ↔ i ≤ a ∧ a ≤ m
    simp only [Fin.le_def] at *
    omega
  disjoint := Set.disjoint_left.2 fun (a : Fin 3) (ha : i ≤ a ∧ a ≤ j) (hb : l ≤ a ∧ a ≤ m) => by
    simp only [Fin.le_def] at *
    omega
  not_precedes {a b} ha hb h := by
    have ha' : i ≤ a ∧ a ≤ j := ha
    have hb' : l ≤ b ∧ b ≤ m := hb
    have hlt := lt_of_transGen (.single h)
    simp only [Fin.le_def] at *
    omega

variable (k : Type u) [Field k]

/-- Three steps of trivial bundles over the base. -/
def threeSteps : ChainPoint.{u, w} (base k) (hopfGroup k k) :=
  ChainPoint.Sanity.trivialPoint (R := CommAlgCat.of k k) threeOperation
    (fun _ => Over.homMk (testScheme (CommAlgCat.of k k)).hom (Category.comp_id _))
    (fun _ _ h => absurd trivial h)

variable {k}

open Classical in
/-- The sign of a split: minus one when the earlier part is a single step. -/
def splitSign (D : RootSet (threeSteps.{u, w} k).operation) : (threeSteps.{u, w} k).algebra :=
  if D.carrier.ncard = 1 then -1 else 1

/-- The sign squares to one. -/
theorem splitSign_mul_self (D : RootSet (threeSteps.{u, w} k).operation) :
    splitSign D * splitSign D = 1 := by
  unfold splitSign
  split <;> simp

/-- The product of unit lines times the sign of the split. -/
def negatedMul (D₁ : RootSet (threeSteps.{u, w} k).operation) :
    (threeSteps.{u, w} k).algebra ⊗[(threeSteps.{u, w} k).algebra] (threeSteps.{u, w} k).algebra
      →ₗ[(threeSteps.{u, w} k).algebra] (threeSteps.{u, w} k).algebra :=
  splitSign D₁ • (TensorProduct.lid _ _).toLinearMap

theorem negatedMul_tmul (D₁ : RootSet (threeSteps.{u, w} k).operation)
    (x y : (threeSteps.{u, w} k).algebra) : negatedMul D₁ (x ⊗ₜ y) = splitSign D₁ * (x * y) :=
  rfl

/-- The negated products are bijective. -/
theorem bijective_negatedMul (D₁ : RootSet (threeSteps.{u, w} k).operation) :
    Function.Bijective (negatedMul D₁) := by
  refine Function.Bijective.comp (g := fun z => splitSign D₁ * z) ?_
    (TensorProduct.lid _ _).bijective
  exact Function.Involutive.bijective fun z => by rw [← mul_assoc, splitSign_mul_self, one_mul]

/-- The negated products respect the squares of the unit lines. -/
theorem isSquareMul_negatedMul {D₁ D₂ D₃ : RootSet (threeSteps.{u, w} k).operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) :
    (threeSteps.{u, w} k).IsSquareMul h (M₁ := ModuleCat.of _ (threeSteps.{u, w} k).algebra)
      (M₂ := ModuleCat.of _ (threeSteps.{u, w} k).algebra)
      (M₃ := ModuleCat.of _ (threeSteps.{u, w} k).algebra)
      (twistSquare _ 1 D₁) (twistSquare _ 1 D₂) (twistSquare _ 1 D₃)
      (negatedMul (k := k) D₁) := by
  intro x₁ y₁ x₂ y₂
  have := (twistRoots (threeSteps.{u, w} k) 1).square_mul h x₁ y₁ x₂ y₂
  have e : negatedMul D₁ (x₁ ⊗ₜ x₂) ⊗ₜ[(threeSteps.{u, w} k).algebra] negatedMul D₁ (y₁ ⊗ₜ y₂) =
      ((x₁ * x₂ : (threeSteps.{u, w} k).algebra) ⊗ₜ (y₁ * y₂ : (threeSteps.{u, w} k).algebra)) := by
    rw [negatedMul_tmul, negatedMul_tmul, ← smul_eq_mul, ← smul_eq_mul (splitSign D₁) (y₁ * y₂),
      smul_tmul_smul, splitSign_mul_self, one_smul]
  exact e ▸ this

/-- No two runs of steps in a line split in both orders, so the products are the same in either
order. -/
theorem isSwappedMul_negatedMul {D₁ D₂ D₃ : RootSet (threeSteps.{u, w} k).operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) (h' : RootSet.IsSplit D₂ D₁ D₃) :
    ChainPoint.IsSwappedMul (M₁ := ModuleCat.of _ (threeSteps.{u, w} k).algebra)
      (M₂ := ModuleCat.of _ (threeSteps.{u, w} k).algebra)
      (M₃ := ModuleCat.of _ (threeSteps.{u, w} k).algebra) (negatedMul (k := k) D₁)
      (negatedMul (k := k) D₂) := by
  obtain ⟨a, ha⟩ := D₁.nonempty
  obtain ⟨b, hb⟩ := D₂.nonempty
  have hne : (a : Fin 3) ≠ b := fun e => Set.disjoint_left.1 h.disjoint ha (e ▸ hb)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (h'.not_precedes hb ha ⟨(0 : Fin 1), rfl, rfl, hlt⟩).elim
  · exact (h.not_precedes ha hb ⟨(0 : Fin 1), rfl, rfl, hlt⟩).elim

/-- **The negated products are not associative** where `2` is invertible: on the three steps the
two bracketings differ by a sign. -/
theorem exists_not_isAssociativeMul (h2 : (2 : k) ≠ 0) :
    ∃ (D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet (threeSteps.{u, w} k).operation)
      (_ : RootSet.IsSplit D₁ D₂ D₁₂) (_ : RootSet.IsSplit D₁₂ D₃ D)
      (_ : RootSet.IsSplit D₂ D₃ D₂₃) (_ : RootSet.IsSplit D₁ D₂₃ D),
      ¬ ChainPoint.IsAssociativeMul (M₁ := ModuleCat.of _ (threeSteps.{u, w} k).algebra)
        (M₂ := ModuleCat.of _ (threeSteps.{u, w} k).algebra)
        (M₃ := ModuleCat.of _ (threeSteps.{u, w} k).algebra)
        (M₁₂ := ModuleCat.of _ (threeSteps.{u, w} k).algebra)
        (M₂₃ := ModuleCat.of _ (threeSteps.{u, w} k).algebra)
        (M := ModuleCat.of _ (threeSteps.{u, w} k).algebra)
        (negatedMul (k := k) D₁) (negatedMul (k := k) D₁₂) (negatedMul (k := k) D₂)
        (negatedMul (k := k) D₁) := by
  refine ⟨stepsRun 0 0 le_rfl, stepsRun 1 1 le_rfl, stepsRun 2 2 le_rfl, stepsRun 0 1 (by decide),
    stepsRun 1 2 (by decide), stepsRun 0 2 (by decide), isSplit_stepsRun 0 0 1 1 _ _ rfl,
    isSplit_stepsRun 0 1 2 2 _ _ rfl, isSplit_stepsRun 1 1 2 2 _ _ rfl,
    isSplit_stepsRun 0 0 1 2 _ _ rfl, fun h => ?_⟩
  have hs : ∀ (i : Fin 3), splitSign (k := k) (stepsRun i i le_rfl) = -1 := fun i =>
    if_pos (by
      simp only [stepsRun, Set.Icc_self]
      exact Set.ncard_singleton i)
  have hp : splitSign (k := k) (stepsRun 0 1 (by decide)) = 1 := if_neg (by
    have : (Set.Icc (0 : Fin 3) 1) = {0, 1} := by ext a; fin_cases a <;> simp
    simp only [stepsRun, this]
    exact (Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)).trans_ne (by decide))
  have e : negatedMul (k := k) (stepsRun 0 1 (by decide))
      (negatedMul (k := k) (stepsRun 0 0 le_rfl) ((1 : (threeSteps.{u, w} k).algebra) ⊗ₜ 1) ⊗ₜ 1) =
      negatedMul (k := k) (stepsRun 0 0 le_rfl) ((1 : (threeSteps.{u, w} k).algebra) ⊗ₜ
        negatedMul (k := k) (stepsRun 1 1 le_rfl) (1 ⊗ₜ 1)) := h 1 1 1
  have e₁ : splitSign (k := k) (stepsRun 0 1 (by decide)) *
      (splitSign (k := k) (stepsRun 0 0 le_rfl) * (1 * 1) * 1) =
      splitSign (k := k) (stepsRun 0 0 le_rfl) *
        (1 * (splitSign (k := k) (stepsRun 1 1 le_rfl) * (1 * 1))) := e
  rw [hs, hs, hp, one_mul, one_mul, mul_one, mul_one] at e₁
  refine h2 ?_
  have e₂ : (-1 : (threeSteps.{u, w} k).algebra) = 1 := by simpa using e₁
  have e' : (-1 : k) = 1 := e₂
  linear_combination -e'

end LanglandsTheory.RootErrors

end
