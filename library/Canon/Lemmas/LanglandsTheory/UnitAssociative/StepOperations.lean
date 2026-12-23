import Canon.LanglandsStatement.SatakeFunctor.IdentityOperation
import Mathlib.Order.Fin.Basic

/-!
# Successive convolution of steps with one label

Tuples of Hecke colours with one label each are composed along monotone surjections of their
positions, the inputs over one output in their order.  These operations compose as the surjections
do, so the two bracketings of three steps have one composite.

## Main definitions and results

* `LanglandsTheory.UnitAssociative.steps p`: `p` colours with one label;
* `LanglandsTheory.UnitAssociative.stepsMap f`: their convolution along `f`;
* `LanglandsTheory.UnitAssociative.stepsMap_comp`: composition;
* `LanglandsTheory.UnitAssociative.leftSteps`, `rightSteps`, `whiskerLeft_bracketings`: the two
  bracketings of three steps.
-/

noncomputable section

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad

namespace LanglandsTheory.UnitAssociative

/-- `p` colours of Hecke kind with one label each. -/
abbrev steps (p : ℕ) : FactorisationOperad.{w} where
  index := FinPtd.of p
  colour _ := FactorisationColour.whole 0 true

variable {p q r : ℕ}

/-- Convolution along a monotone surjection of positions. -/
def stepsMap (f : Fin p →o Fin q) (hf : Function.Surjective f) : steps.{w} p ⟶ steps q where
  index := (fun a => some (f a) : Fin p → Option (Fin q))
  label _ _ _ i := i
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j := ⟨(hf b).choose, congrArg some (hf b).choose_spec, j, rfl, rfl⟩
  before (b : Fin q) _ (a a' : Fin p) := f a = b ∧ f a' = b ∧ a < a'
  before_congr _ _ _ _ := rfl
  meets_of_before _ j _ _ h :=
    ⟨⟨rfl, congrArg some h.1, j, trivial⟩, rfl, congrArg some h.2.1, j, trivial⟩
  acyclic (a : Fin p) h := by
    suffices ∀ x y : Fin p, Relation.TransGen
        (fun a a' : Fin p => ∃ (b : Fin q) (_ : Fin 1), f a = b ∧ f a' = b ∧ a < a') x y → x < y from
      lt_irrefl a (this a a h)
    intro x y h
    induction h with
    | single h => obtain ⟨_, _, -, -, h⟩ := h; exact h
    | tail _ h ih => obtain ⟨_, _, -, -, h⟩ := h; exact ih.trans h
  before_trans _ _ (_ _ _ : Fin p) h h' := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩
  before_total (b : Fin q) _ (a a' : Fin p) h h' hne := by
    obtain ⟨-, ha, -⟩ := h
    obtain ⟨-, ha', -⟩ := h'
    have ha₁ : f a = b := Option.some_injective _ ha
    have ha₂ : f a' = b := Option.some_injective _ ha'
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨ha₁, ha₂, h⟩
    · exact Or.inr ⟨ha₂, ha₁, h⟩

/-- The position of an input. -/
theorem positionMap_stepsMap (f : Fin p →o Fin q) (hf : Function.Surjective f) (a : Fin p) :
    positionMap toFinPtd.{w} (stepsMap f hf) a = some (f a) :=
  rfl

/-- Convolutions compose as the maps of positions. -/
theorem stepsMap_comp (f : Fin p →o Fin q) (hf : Function.Surjective f) (g : Fin q →o Fin r)
    (hg : Function.Surjective g) :
    stepsMap.{w} f hf ≫ stepsMap g hg = stepsMap (g.comp f) (hg.comp hf) := by
  refine Hom.ext_of rfl (fun a c h h' i => ?_) fun c j a a' => ?_
  · exact (compLabel_eq (stepsMap f hf) (stepsMap g hg) (a := a) (b := f a) rfl h' i).trans rfl
  · change Fin p at a a'
    change Fin r at c
    constructor
    · rintro ⟨-, -, ⟨b, hb, -, ha, ha', -, -, -, hlt⟩ | ⟨b, b', ha, ha', hb, hb', hlt⟩⟩
      · obtain rfl : f a = b := Option.some_injective _ ha
        have hc : g (f a) = c := Option.some_injective _ hb
        have h₂ : f a' = f a := Option.some_injective _ ha'
        exact ⟨hc, show g (f a') = c by rw [h₂]; exact hc, hlt⟩
      · obtain rfl : f a = b := Option.some_injective _ ha
        obtain rfl : f a' = b' := Option.some_injective _ ha'
        exact ⟨hb, hb', lt_of_not_ge fun h => (f.monotone h).not_gt hlt⟩
    · rintro ⟨ha, ha', hlt⟩
      refine ⟨(meets_comp_iff (stepsMap f hf) (stepsMap g hg)).2
          ⟨rfl, f a, rfl, congrArg some ha, j, trivial⟩,
        (meets_comp_iff (stepsMap f hf) (stepsMap g hg)).2
          ⟨rfl, f a', rfl, congrArg some ha', j, trivial⟩, ?_⟩
      rcases (f.monotone hlt.le).eq_or_lt with he | hl
      · exact Or.inl ⟨f a, congrArg some ha, j, rfl, congrArg some he.symm, trivial,
          rfl, he.symm, hlt⟩
      · exact Or.inr ⟨f a, f a', rfl, rfl, ha, ha', hl⟩

/-- All steps at once. -/
abbrev all (p : ℕ) : Fin p →o Fin 1 := OrderHom.const _ 0

theorem surjective_all (p : ℕ) : Function.Surjective (all (p + 1)) :=
  fun b => ⟨0, Subsingleton.elim _ b⟩

/-- The first two of three steps together. -/
def joinFirst : Fin 3 →o Fin 2 := ⟨![0, 0, 1], by decide⟩

/-- The last two of three steps together. -/
def joinLast : Fin 3 →o Fin 2 := ⟨![0, 1, 1], by decide⟩

theorem surjective_joinFirst : Function.Surjective joinFirst := by decide

theorem surjective_joinLast : Function.Surjective joinLast := by decide

/-- The convolution of two steps. -/
abbrev pairSteps : ComposableArrows FactorisationOperad.{w} 1 :=
  ComposableArrows.mk₁ (stepsMap (all 2) (surjective_all 1))

/-- Three steps, bracketed to the left. -/
abbrev leftSteps : ComposableArrows FactorisationOperad.{w} 2 :=
  ComposableArrows.mk₂ (stepsMap joinFirst surjective_joinFirst) (stepsMap (all 2) (surjective_all 1))

/-- Three steps, bracketed to the right. -/
abbrev rightSteps : ComposableArrows FactorisationOperad.{w} 2 :=
  ComposableArrows.mk₂ (stepsMap joinLast surjective_joinLast) (stepsMap (all 2) (surjective_all 1))

/-- Both bracketings have the convolution of all three steps as composite. -/
theorem whiskerLeft_bracketings :
    (leftSteps.{w}).whiskerLeft (SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone.functor =
        ComposableArrows.mk₁ (stepsMap (all 3) (surjective_all 2)) ∧
      (rightSteps.{w}).whiskerLeft (SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone.functor =
        ComposableArrows.mk₁ (stepsMap (all 3) (surjective_all 2)) := by
  constructor <;>
    refine ComposableArrows.ext₁ rfl rfl (Eq.trans ?_
      (((Category.id_comp _).trans (Category.comp_id _)).symm))
  · exact stepsMap_comp joinFirst surjective_joinFirst (all 2) (surjective_all 1)
  · exact stepsMap_comp joinLast surjective_joinLast (all 2) (surjective_all 1)

end LanglandsTheory.UnitAssociative

end
