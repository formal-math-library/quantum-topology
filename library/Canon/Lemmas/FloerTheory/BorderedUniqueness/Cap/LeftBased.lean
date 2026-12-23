/-
The left piece of a glued diagram, capped by the right piece, as a based diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.SplitPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.UpperStep

/-!
# The capped left piece

For an arc `i` of the right piece the capped left piece lies on the glued surface: its lower
circles are the glued lower circles outside the capped piece of `i`, its upper circles the
β-circles of the left piece, and its basepoint the one in the neck.  A pair of discs in the two
parts of the glued surface is a disc of this piece and one of the capped piece, so the two capped
pieces carry the two factors of the split quotient.

## Main definitions

* `FloerTheory.BorderedUniqueness.Cap.leftBased`: the capped left piece.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis Manifold3 BorderedFloer BorderedFloer.Gluing
open FarFloer.Based

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W) (i : Fin 2)

/-- **The capped left piece** of the arc `i`: on the glued surface, the glued lower circles
outside the capped piece of `i` and the β-circles of the left piece. -/
@[reducible] def leftBased : BasedDiagram where
  genus := L.genus + H.genus
  k := 1
  d := L.genus
  d_pos := by simp only [AnalyticBorderedDiagram.genus]; omega
  Surface := GluedSurface L H
  nonemptySurface := ⟨gluedBasepoint L H⟩
  isOfType := isOfType_gluedSurface L H
  lower := leftLower L H i
  upper := leftUpper L H
  w _ := gluedBasepoint L H
  lower_isSmoothEmbedding _ := (lowerCircle_spec L H).1 _
  upper_isSmoothEmbedding _ := (upperCircle_spec L H).1 _
  lower_disjoint _ _ h := (lowerCircle_spec L H).2
    (((lowerPlace_bijective L H i).1.comp Sum.inl_injective).ne h)
  upper_disjoint _ _ h := (upperCircle_spec L H).2 (Sum.inl_injective.ne h)
  transverse _ _ := crosses L H _ _
  w_injective _ _ _ := Subsingleton.elim _ _
  w_notMem _ := by
    rintro (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    · exact (isPreconnected_compl_lowerCircle L H).2 (mem_iUnion.2 ⟨_, hk⟩)
    · exact (isPreconnected_compl_upperCircle L H).2 (mem_iUnion.2 ⟨_, hk⟩)
  lower_component p hp := by
    refine existsUnique_basepoint (isPreconnected_of_subset_lower L H ?_) ?_ p hp
    · exact iUnion_subset fun k => subset_iUnion (fun a => range (lowerCircle L H a)) _
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact (isPreconnected_compl_lowerCircle L H).2 (mem_iUnion.2 ⟨_, hk⟩)
  upper_component p hp := by
    refine existsUnique_basepoint (isPreconnected_of_subset_upper L H ?_) ?_ p hp
    · exact iUnion_subset fun k => subset_iUnion (fun a => range (upperCircle L H a)) _
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact (isPreconnected_compl_upperCircle L H).2 (mem_iUnion.2 ⟨_, hk⟩)

end FloerTheory.BorderedUniqueness.Cap

end
