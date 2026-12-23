import Canon.Lemmas.LanglandsTheory.Hecke.KeptParts.BijectiveParts
import Canon.Lemmas.LanglandsTheory.Translations.StepOperation

/-!
# The parts at single steps

For the convolution of steps with one label, the part at one step is reached from the whole, and
from the inert operation to that step both it and the identity operation of one colour are: the
first by a map with the same labels, nodes and runs.  So a chain of steps gives, at each step,
chains over the identity operation of one colour.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main definitions

* `LanglandsTheory.UnitAssociative.stepPart`, with `toStepPart`: the part at a step;
* `LanglandsTheory.UnitAssociative.stepSpan`, with `spanToPart` and `spanToIdentity`: the inert
  operation over it and over the identity.

## Main results

* `LanglandsTheory.UnitAssociative.isBijectivePart_spanToPart`
-/

noncomputable section

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation
open LanglandsTheory.Translations (stepsOperation)

namespace LanglandsTheory.UnitAssociative

variable {p : ℕ} (i : Fin (p + 1))

/-- **The inert map to a step.** -/
def stepInert :
    (stepsOperation.{u} p).src ⟶ FactorisationOperad.single (FactorisationColour.whole 0 true) where
  index (a : Fin (p + 1)) := (if a = i then some (0 : Fin 1) else none : Option (Fin 1))
  label _ _ _ j := j
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label z _ j := ⟨i, (if_pos rfl).trans
    (congrArg some (Subsingleton.elim (α := Fin 1) _ _)), j, rfl, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ (a a' : Fin (p + 1)) h h' hne := by
    obtain ⟨-, h, -⟩ := h
    obtain ⟨-, h', -⟩ := h'
    by_cases e : a = i <;> by_cases e' : a' = i <;> simp_all

/-- Only the step goes to it. -/
theorem stepInert_index_eq_some {a : Fin (p + 1)} {z : Fin 1} :
    (stepInert.{u} i).index a = some z ↔ a = i := by
  change (if a = i then some (0 : Fin 1) else none) = some z ↔ a = i
  by_cases h : a = i
  · simp [h, Subsingleton.elim z 0]
  · simp [h]

/-- The part at a step. -/
abbrev stepPart : FactorisationOperation.{u + 1} :=
  ⟨(stepsOperation p).src, (stepsOperation p).src, 𝟙 _, i⟩

/-- The whole goes to it. -/
abbrev toStepPart : stepsOperation.{u} p ⟶ stepPart i :=
  ⟨𝟙 _, (stepsOperation p).hom, by simp, rfl⟩

/-- The inert operation to a step. -/
abbrev stepSpan : FactorisationOperation.{u + 1} :=
  ⟨(stepsOperation p).src, _, stepInert.{u} i, (0 : Fin 1)⟩

/-- It goes to the part at the step. -/
abbrev spanToPart : stepSpan.{u} i ⟶ stepPart i :=
  ⟨𝟙 _, stepInert.{u} i, by simp, (stepInert_index_eq_some.{u} i).2 rfl⟩

/-- It goes to the identity of one colour. -/
abbrev spanToIdentity :
    stepSpan.{u} i ⟶ identity (FactorisationColour.whole 0 true) :=
  ⟨stepInert i, 𝟙 _, by simp [identity],
    congrFun (positionMap_id (π := FactorisationOperad.toFinPtd) _) _⟩

/-- The only input of the inert operation is the step. -/
theorem mem_heckeInputs_stepSpan {a : Fin (p + 1)} (h : a ∈ heckeInputs (stepSpan.{u} i)) :
    a = i :=
  (stepInert_index_eq_some.{u} i).1 h.2

/-- **The inert operation has the labels, nodes and runs of the part at the step.** -/
theorem isBijectivePart_spanToPart : Hecke.IsBijectivePart (spanToPart.{u} i) := by
  have hinj : ∀ {a b : Fin (p + 1)} {z : Fin (p + 1)}, a ∈ heckeInputs (stepSpan.{u} i) →
      b ∈ heckeInputs (stepSpan.{u} i) → (spanToPart.{u} i).pre.index a = some z →
        (spanToPart.{u} i).pre.index b = some z → a = b := fun ha hb _ _ =>
    (mem_heckeInputs_stepSpan i ha).trans (mem_heckeInputs_stepSpan i hb).symm
  refine Hecke.isBijectivePart_of_inputs hinj (fun _ _ _ => trivial) ?_ id
    (Set.Subset.antisymm inputsBelow_subset fun a ha => ?_)
  · exact Function.bijective_id
  · exact ⟨rfl, a, trivial, rfl, congrArg some (mem_heckeInputs_stepSpan i ha)⟩

end LanglandsTheory.UnitAssociative

end
