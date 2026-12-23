import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe

/-!
# The part of an operation at its output

The output of an operation with the identity is a part of it: all inputs are merged and nothing
happens afterwards.  Its nodes lift to those of the whole where no modification or every one has
been made, so over a chain there one has its first and its last bundle.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `LanglandsTheory.Hecke.outputPart ρ`, with `LanglandsTheory.Hecke.toOutputPart ρ`.

## Main results

* `LanglandsTheory.Hecke.inputsBelow_toOutputPart`: every Hecke input is below the part.
* `LanglandsTheory.Hecke.lift_startNode`, `LanglandsTheory.Hecke.lift_endNode`: the lifts of the ends.
-/

noncomputable section

universe u

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperation

namespace LanglandsTheory.Hecke

variable (ρ : FactorisationOperation.{u + 1})

/-- The output of an operation with the identity. -/
abbrev outputPart : FactorisationOperation.{u + 1} :=
  ⟨ρ.tgt, ρ.tgt, 𝟙 ρ.tgt, ρ.root⟩

/-- The output is a part: merge all inputs. -/
abbrev toOutputPart : ρ ⟶ outputPart ρ :=
  ⟨ρ.hom, 𝟙 ρ.tgt, (congrArg (ρ.hom ≫ ·) (Category.comp_id _)).trans (Category.comp_id _),
    congrFun (positionMap_id (π := FactorisationOperad.toFinPtd) ρ.tgt) ρ.root⟩

/-- The labels of the part are those of the whole. -/
theorem labelMap_toOutputPart (i : Label (outputPart ρ)) : labelMap (toOutputPart ρ) i = i :=
  Fin.ext rfl

/-- Every Hecke input is below the part. -/
theorem inputsBelow_toOutputPart : inputsBelow (toOutputPart ρ) = heckeInputs ρ :=
  Set.Subset.antisymm inputsBelow_subset fun _ ha => ⟨ha.1, ρ.root, trivial, ha.2, rfl⟩

variable {ρ} {ρ' : FactorisationOperation.{u + 1}} {f : ρ ⟶ ρ'}

/-- With every Hecke input below, none precedes those below from outside. -/
theorem predecessors_eq_empty (h : inputsBelow f = heckeInputs ρ) :
    predecessors ρ (inputsBelow f) = ∅ :=
  Set.eq_empty_of_forall_notMem fun a ⟨ha, b, _, hab⟩ => by
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 hab
    exact ha (h ▸ (mem_heckeInputs_of_precedes hc).1)

/-- Then the lift of the start is the start. -/
theorem lift_startNode (h : inputsBelow f = heckeInputs ρ)
    (hl : Function.Surjective (labelMap f)) (h' : (colour ρ').isHecke = true) :
    ChainNode.lift f (ChainPoint.startNode h') =
      ChainPoint.startNode (f.post.hecke_of_meets f.map_root h') := by
  refine ChainNode.ext (Set.image_univ.trans hl.range_eq) (Set.image_empty _) ?_
  show inputsOver f ∅ ∪ predecessors ρ (inputsBelow f) = ∅
  rw [predecessors_eq_empty h, Set.union_empty]
  exact Set.eq_empty_of_forall_notMem fun a ⟨_, _, hU, _⟩ => hU

/-- And the lift of the end is the end. -/
theorem lift_endNode (h : inputsBelow f = heckeInputs ρ)
    (hl : Function.Surjective (labelMap f)) (h' : (colour ρ').isHecke = true) :
    ChainNode.lift f (ChainPoint.endNode h') =
      ChainPoint.endNode (f.post.hecke_of_meets f.map_root h') := by
  refine ChainNode.ext (Set.image_univ.trans hl.range_eq) (Set.image_empty _) ?_
  show inputsOver f (heckeInputs ρ') ∪ predecessors ρ (inputsBelow f) = heckeInputs ρ
  rw [predecessors_eq_empty h, Set.union_empty]
  refine Set.Subset.antisymm (fun a ha => h.le (mem_inputsBelow ha)) fun a ha => ?_
  obtain ⟨hk, a', -, hf, hr⟩ := h.ge ha
  exact ⟨hk, a', ⟨f.pre.hecke_of_meets hf hk, hr⟩, hf, hr⟩

end LanglandsTheory.Hecke
