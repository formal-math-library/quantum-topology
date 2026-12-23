import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.CutMorphisms
import Canon.Lemmas.LanglandsTheory.Hecke.OutputPart

/-!
# Nodes of chains under equalities of operations

Nodes are carried along equalities of operations, and lifts of cuts, of the ends and of the node
with every label punctured are carried with them.

## Main definitions

* `LanglandsTheory.LoopFamilies.nodeAt`: a node under an equality of operations.

## Main results

* `LanglandsTheory.LoopFamilies.lift_ends`: a map over which every Hecke input lies takes the ends
  to the ends, read under equalities of operations.
-/

noncomputable section

universe u

open CategoryTheory ClassicalLanglands LanglandsStatement
  LanglandsStatement.FactorisationOperation
open LanglandsTheory.Hecke (topNode)

namespace LanglandsTheory.LoopFamilies

variable {ρ ρ' σ σ' : FactorisationOperation.{u + 1}}

/-- A node under an equality of operations. -/
abbrev nodeAt (e : ρ = ρ') (c : ChainNode ρ) : ChainNode ρ' :=
  cast (congrArg ChainNode e) c

/-- A cut lifts to the cut along a map that is an equality. -/
theorem lift_nodeAt (e : ρ = ρ') {o : ρ ⟶ ρ'} (ho : o = eqToHom e) (c : ChainNode ρ) :
    (aroundAll (nodeAt e c) ∅).lift o = aroundAll c ∅ := by
  subst e ho
  exact ChainNode.lift_id (aroundAll c ∅)

/-- The node with all labels punctured lifts to it along a map that is an equality. -/
theorem lift_topNode (e : ρ = ρ') {o : ρ ⟶ ρ'} (ho : o = eqToHom e)
    (h : (FactorisationOperation.colour ρ).isHecke = true)
    (h' : (FactorisationOperation.colour ρ').isHecke = true) :
    (topNode h').lift o = topNode h := by
  subst e ho
  exact ChainNode.lift_id (topNode h)

/-- Cuts correspond under an equality of operations. -/
theorem cuts_nodeAt (e : ρ = ρ') {c₀ c₁ c₂ : ChainNode ρ}
    (h : ∀ c, aroundAll c ∅ = aroundAll c₀ ∅ ∨ aroundAll c ∅ = aroundAll c₁ ∅ ∨
      aroundAll c ∅ = aroundAll c₂ ∅) (c : ChainNode ρ') :
    aroundAll c ∅ = aroundAll (nodeAt e c₀) ∅ ∨ aroundAll c ∅ = aroundAll (nodeAt e c₁) ∅ ∨
      aroundAll c ∅ = aroundAll (nodeAt e c₂) ∅ := by
  subst e
  exact h c

/-- The kind of the output under an equality of operations. -/
theorem isHecke_of_eq (e : σ = ρ) (h : (colour ρ).isHecke = true) :
    (colour σ).isHecke = true :=
  e ▸ h

/-- Nodes under equalities of operations compose. -/
theorem nodeAt_nodeAt {ρ'' : FactorisationOperation.{u + 1}} (e : ρ = ρ') (e' : ρ' = ρ'')
    (e'' : ρ = ρ'') (c : ChainNode ρ) : nodeAt e' (nodeAt e c) = nodeAt e'' c := by
  subst e e'
  rfl

/-- The start and the end under an equality of operations. -/
theorem nodeAt_endNodes (e : ρ = σ) (h : (colour ρ).isHecke = true)
    (h' : (colour σ).isHecke = true) :
    nodeAt e (ChainPoint.startNode h) = ChainPoint.startNode h' ∧
      nodeAt e (ChainPoint.endNode h) = ChainPoint.endNode h' := by
  subst e
  exact ⟨rfl, rfl⟩

/-- Lifts of cuts under equalities of operations. -/
theorem lift_transport {f : ρ ⟶ ρ'} {o : σ ⟶ σ'} (e : ρ = σ) (e' : ρ' = σ')
    (ho : o = eqToHom e.symm ≫ f ≫ eqToHom e') {n : ChainNode ρ} {n' : ChainNode ρ'}
    (h : (aroundAll n' ∅).lift f = aroundAll n ∅) :
    (aroundAll (nodeAt e' n') ∅).lift o = aroundAll (nodeAt e n) ∅ := by
  subst e e'
  obtain rfl : o = f := ho.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact h

/-- Every label punctured lifts to every label punctured when no input has a predecessor to add. -/
theorem lift_topNode_of_below {o : σ ⟶ σ'} (hb : inputsBelow o = heckeInputs σ)
    (hl : Function.Surjective (labelMap o)) (h : (colour σ).isHecke = true)
    (h' : (colour σ').isHecke = true) : (topNode h').lift o = topNode h := by
  refine ChainNode.ext (Set.image_univ.trans hl.range_eq) (Set.image_univ.trans hl.range_eq) ?_
  show inputsOver o ∅ ∪ predecessors σ (inputsBelow o) = ∅
  rw [Hecke.predecessors_eq_empty hb, Set.union_empty]
  exact Set.eq_empty_of_forall_notMem fun a ⟨_, _, hU, _⟩ => hU

/-- Under equalities of operations. -/
theorem facts_transport {f : ρ ⟶ ρ'} {o : σ ⟶ σ'} (e : ρ = σ) (e' : ρ' = σ')
    (ho : o = eqToHom e.symm ≫ f ≫ eqToHom e') (hb : inputsBelow f = heckeInputs ρ)
    (hl : Function.Surjective (labelMap f)) :
    inputsBelow o = heckeInputs σ ∧ Function.Surjective (labelMap o) := by
  subst e e'
  obtain rfl : o = f := ho.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact ⟨hb, hl⟩

/-- A map over which every Hecke input lies takes the ends to the ends. -/
theorem lift_ends {f : ρ ⟶ ρ'} {o : σ ⟶ σ'} (e : ρ = σ) (e' : ρ' = σ')
    (ho : o = eqToHom e.symm ≫ f ≫ eqToHom e') (hb : inputsBelow f = heckeInputs ρ)
    (hl : Function.Surjective (labelMap f)) (h : (colour σ).isHecke = true)
    (h' : (colour σ').isHecke = true) :
    Function.Surjective (labelMap o) ∧
      (aroundAll (ChainPoint.startNode h') ∅).lift o = aroundAll (ChainPoint.startNode h) ∅ ∧
      (aroundAll (ChainPoint.endNode h') ∅).lift o = aroundAll (ChainPoint.endNode h) ∅ ∧
      (topNode h').lift o = topNode h :=
  have hf := facts_transport e e' ho hb hl
  ⟨hf.2, Hecke.lift_startNode hf.1 hf.2 h', Hecke.lift_endNode hf.1 hf.2 h',
    lift_topNode_of_below hf.1 hf.2 h h'⟩

end LanglandsTheory.LoopFamilies
