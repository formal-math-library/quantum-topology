import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.RootedBackLift
import Canon.Lemmas.LanglandsTheory.LoopFamilies.NodeTransport
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepParts

/-!
# The parts at the steps of a chain of steps

The part at a step of the operation of steps takes its ends to the cuts before and after the step,
and a map of chains with roots over a map of operations is a map of chains over it.

## Main results

* `LanglandsTheory.LoopFamilies.lift_stepPart`: ends of the part at a step.
* `LanglandsTheory.LoopFamilies.chain_of_isMapOver`: maps over maps of operations.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation
open LanglandsTheory.Hecke (topNode IsMapOver)
open LanglandsTheory.UnitAssociative
open LanglandsTheory.Translations (stepsOperation isHecke_stepsOperation precedes_stepsOperation)

namespace LanglandsTheory.LoopFamilies

section Parts

variable {p : ℕ} (i : Fin (p + 1))

/-- Only the step is below the part at it. -/
theorem inputsBelow_toStepPart :
    inputsBelow (toStepPart.{u} i) = ({i} : Set (Fin (p + 1))) := by
  refine Set.ext fun (a : Fin (p + 1)) => ⟨?_, ?_⟩
  · rintro ⟨-, b, -, hb, hi⟩
    obtain rfl : a = b := Option.some_injective _ hb
    exact Option.some_injective _ hi
  · rintro (rfl : a = i)
    exact ⟨rfl, a, trivial, rfl, rfl⟩

/-- The steps outside that precede it are the earlier ones. -/
theorem predecessors_toStepPart :
    predecessors (stepsOperation.{u} p) (inputsBelow (toStepPart.{u} i)) =
      {a : Fin (p + 1) | a < i} := by
  rw [inputsBelow_toStepPart]
  refine Set.ext fun (a : Fin (p + 1)) => ⟨?_, fun ha => ⟨ne_of_lt ha, i, rfl,
    .single (precedes_stepsOperation ha)⟩⟩
  rintro ⟨-, b, (rfl : b = i), h⟩
  suffices ∀ x y : Fin (p + 1), Relation.TransGen (Precedes (stepsOperation.{u} p)) x y → x < y from
    this a _ h
  intro x y h
  induction h with
  | single h => obtain ⟨_, -, -, h⟩ := h; exact h
  | tail _ h ih => obtain ⟨_, -, -, h⟩ := h; exact ih.trans h

/-- The part at a step takes its ends to the cuts before and after the step. -/
theorem lift_stepPart {c c' : ChainNode (stepsOperation.{u} p)}
    (hc : c.inputs = {a : Fin (p + 1) | a < i}) (hc' : c'.inputs = {a : Fin (p + 1) | a ≤ i}) :
    Function.Surjective (labelMap (toStepPart.{u} i)) ∧
      (aroundAll (ChainPoint.startNode (ρ := stepPart i) rfl) ∅).lift (toStepPart i) =
        aroundAll c ∅ ∧
      (aroundAll (ChainPoint.endNode (ρ := stepPart i) rfl) ∅).lift (toStepPart i) =
        aroundAll c' ∅ := by
  have hl : Function.Surjective (labelMap (toStepPart.{u} i)) := fun j =>
    ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩
  refine ⟨hl, ChainNode.ext (Set.image_univ.trans hl.range_eq) (Set.image_empty _) ?_,
    ChainNode.ext (Set.image_univ.trans hl.range_eq) (Set.image_empty _) ?_⟩
  · show inputsOver (toStepPart.{u} i) ∅ ∪ predecessors _ (inputsBelow (toStepPart.{u} i)) = c.inputs
    rw [predecessors_toStepPart, hc]
    exact Set.union_eq_right.2 fun a ⟨_, _, hU, _⟩ => hU.elim
  · show inputsOver (toStepPart.{u} i) (heckeInputs _) ∪
      predecessors _ (inputsBelow (toStepPart.{u} i)) = c'.inputs
    rw [predecessors_toStepPart, hc']
    refine Set.ext fun (a : Fin (p + 1)) => ⟨?_, fun (ha : a ≤ i) => ?_⟩
    · rintro (h | h)
      · have h' : a ∈ inputsBelow (toStepPart.{u} i) := mem_inputsBelow h
        rw [inputsBelow_toStepPart] at h'
        exact le_of_eq h'
      · exact le_of_lt (show a < i from h)
    · rcases ha.eq_or_lt with rfl | h
      · exact Or.inl ⟨rfl, a, ⟨rfl, rfl⟩, rfl, rfl⟩
      · exact Or.inr h

/-- Surjections on labels stay so under equalities of operations. -/
theorem surjective_transport {ρ ρ' σ σ' : FactorisationOperation.{u + 1}} {f : ρ ⟶ ρ'}
    {o : σ ⟶ σ'} (e : ρ = σ) (e' : ρ' = σ') (ho : o = eqToHom e.symm ≫ f ≫ eqToHom e')
    (hl : Function.Surjective (labelMap f)) : Function.Surjective (labelMap o) := by
  subst e e'
  obtain rfl : o = f := ho.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact hl

/-- Every input of the inert operation over a step is below the part and the identity. -/
theorem below_stepSpan :
    (inputsBelow (spanToPart.{u} i) = heckeInputs (stepSpan i) ∧
        Function.Surjective (labelMap (spanToPart.{u} i))) ∧
      inputsBelow (spanToIdentity.{u} i) = heckeInputs (stepSpan i) ∧
        Function.Surjective (labelMap (spanToIdentity.{u} i)) := by
  refine ⟨⟨Set.Subset.antisymm inputsBelow_subset fun a ha => ?_, fun j =>
      ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩⟩,
    Set.Subset.antisymm inputsBelow_subset fun a ha => ?_, fun j =>
      ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩⟩
  · exact ⟨rfl, a, trivial, rfl, congrArg some (mem_heckeInputs_stepSpan i ha)⟩
  · exact ⟨rfl, (0 : Fin 1), trivial, ha.2, rfl⟩

end Parts

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- A map over a map of operations, as a morphism of chains. -/
theorem chain_of_isMapOver {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ}
    {A B : RootedChainPoint.{u, u + 1} k H X} {m : A ⟶ B}
    (hm : IsMapOver (RootedChainPoint.toBase k H X) o m) :
    ∃ (eA : ρ = A.chain.operation) (eB : σ = B.chain.operation),
      m.chain.operation = eqToHom eA.symm ≫ o ≫ eqToHom eB ∧
        ∃ h : A.chain.algebra = B.chain.algebra, m.chain.map = eqToHom h := by
  obtain ⟨ha, hb, h, e⟩ := hm
  exact ⟨ha.symm, hb.symm, congrArg Prod.fst e, h, congrArg Prod.snd e⟩

end LanglandsTheory.LoopFamilies
