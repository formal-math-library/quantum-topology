import Canon.Lemmas.LanglandsTheory.Translations.Proofs.StepPoints
import Canon.Lemmas.LanglandsTheory.UnitAssociative.TranslationRestrictions

/-!
# The cocharacters of convolutions of steps along regroupings

A monotone surjection of positions maps the convolution of the steps to that of the groups, and
every step is below the part.  So the translation chain of the steps goes to that of the sums over
the groups: of three equal steps, to twice the cocharacter and once, or once and twice.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main definitions

* `LanglandsTheory.UnitAssociative.regroup j hj`: the map of operations of a regrouping.

## Main results

* `LanglandsTheory.UnitAssociative.regroup_toOutputPart`: it keeps the map to the output.
* `LanglandsTheory.UnitAssociative.partCocharacters_regroup`: the sums over the groups.
-/

noncomputable section

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation
open LanglandsTheory.Translations (stepsOperation stepsSum partCocharacters lift_inputs_toOutputPart)

namespace LanglandsTheory.UnitAssociative

variable {p q : ℕ} (j : Fin (p + 1) →o Fin (q + 1)) (hj : Function.Surjective j)

/-- **Regrouping successive steps**: a map of their convolutions. -/
abbrev regroup : stepsOperation.{u} p ⟶ stepsOperation q :=
  ⟨stepsMap j hj, 𝟙 _, by
    rw [Category.comp_id]
    refine (stepsMap_comp j hj (all (q + 1)) (surjective_all q)).trans ?_
    congr 1, rfl⟩

/-- It keeps the map to the output. -/
theorem regroup_toOutputPart :
    regroup.{u} j hj ≫ Hecke.toOutputPart (stepsOperation q) =
      Hecke.toOutputPart (stepsOperation p) :=
  Operation.Hom.ext (stepsMap_comp j hj (all (q + 1)) (surjective_all q)) (Category.id_comp _)

/-- The steps over a set of groups. -/
theorem inputsOver_regroup (U : Set (Fin (q + 1))) :
    inputsOver (regroup.{u} j hj) U = {a : Fin (p + 1) | j a ∈ U} :=
  Set.ext fun a => ⟨fun ⟨_, b, hb, hab, _⟩ => by
      obtain rfl : j a = b := Option.some_injective _ hab
      exact hb,
    fun h => ⟨rfl, j a, h, rfl, rfl⟩⟩

/-- Every step is below. -/
theorem inputsBelow_regroup : inputsBelow (regroup.{u} j hj) = heckeInputs (stepsOperation p) :=
  Set.Subset.antisymm inputsBelow_subset fun a _ => ⟨rfl, j a, trivial, rfl, rfl⟩

/-- Lifted steps: those over the groups. -/
theorem lift_inputs_regroup (n : ChainNode (stepsOperation.{u} q)) :
    (n.lift (regroup j hj)).inputs = {a : Fin (p + 1) | j a ∈ n.inputs} := by
  show inputsOver _ _ ∪ predecessors _ (inputsBelow _) = _
  rw [Hecke.predecessors_eq_empty (inputsBelow_regroup j hj), Set.union_empty, inputsOver_regroup]

/-- Lifting from the output in two stages makes the same steps. -/
theorem lift_inputs_regroup_toOutputPart
    (n : ChainNode (Hecke.outputPart (stepsOperation.{u} q))) :
    (n.lift (regroup j hj ≫ Hecke.toOutputPart (stepsOperation q))).inputs =
      ((n.lift (Hecke.toOutputPart (stepsOperation q))).lift (regroup j hj)).inputs := by
  rw [regroup_toOutputPart]
  refine (lift_inputs_toOutputPart (p := p) n).trans (Eq.symm ?_)
  rw [lift_inputs_regroup, lift_inputs_toOutputPart]
  rfl

variable {Λ : Type*} [AddCommGroup Λ] (l : Fin (p + 1) → (Λ →+ ℤ))

/-- **The cocharacters of the groups**: the sums over their steps. -/
theorem partCocharacters_regroup (b : Fin (q + 1)) :
    partCocharacters (regroup.{u} j hj) l b = ∑ a, if j a = b then l a else 0 := by
  classical
  show stepsSum l (inputsOver (regroup.{u} j hj) {b}) = _
  rw [inputsOver_regroup.{u}, stepsSum]
  exact Finset.sum_congr rfl fun a _ => by by_cases h : j a = b <;> simp [h]

/-- **That of the output**: the sum. -/
theorem partCocharacters_toOutputPart :
    partCocharacters (Hecke.toOutputPart (stepsOperation.{u} p)) l = fun _ => ∑ a, l a := by
  funext b
  show stepsSum l (inputsOver (Hecke.toOutputPart (stepsOperation.{u} p)) {b}) = _
  rw [← Translations.stepsSum_univ l]
  exact congrArg (stepsSum l) (Set.eq_univ_of_forall fun a =>
    ⟨rfl, b, rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _),
      congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩)

/-- Three equal steps joined to the left. -/
theorem partCocharacters_joinFirst (a : Λ →+ ℤ) :
    partCocharacters (regroup.{u} joinFirst surjective_joinFirst) ![a, a, a] = ![a + a, a] := by
  funext b
  rw [partCocharacters_regroup, Fin.sum_univ_three]
  fin_cases b <;> simp [joinFirst]

/-- Three equal steps joined to the right. -/
theorem partCocharacters_joinLast (a : Λ →+ ℤ) :
    partCocharacters (regroup.{u} joinLast surjective_joinLast) ![a, a, a] = ![a, a + a] := by
  funext b
  rw [partCocharacters_regroup, Fin.sum_univ_three]
  fin_cases b <;> simp [joinLast]

end LanglandsTheory.UnitAssociative

end
