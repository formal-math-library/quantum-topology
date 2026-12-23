/-
A framed neat immersion of the flow category of the segment.
-/
import Canon.Lemmas.StatementNotions.FlowRealization.OppositeFrames
import Canon.Published3.Khovanov.FlowImmersion
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# A framed neat immersion of the flow category of the segment

The flow category of the segment has one morphism besides the identities.  It is placed at the point
`1` of the line, with the frame `1`.

* `Published3.SegmentFlow.isNeatImmersion`: this is a neat immersion.
* `Published3.SegmentFlow.isCoherentFraming`: the frame is coherent.
-/

open CategoryTheory StatementNotions StatementNotions.FlowCategory StatementNotions.OppositeFrames
open scoped ContDiff

namespace Published3.SegmentFlow

/-- The number of a sheet: `1` for the edge and `0` for the identities. -/
def number ⦃x y : CubeFlowCategory.{0} 1⦄ (_ : x.Sheet y) : ℝ :=
  ones x - ones y

/-- An identity has the number zero. -/
theorem number_id (x : CubeFlowCategory.{0} 1) : number (Sheet.id x) = 0 :=
  sub_self _

/-- The level of an object is its number of ones. -/
theorem level_zero (x : CubeFlowCategory.{0} 1) : x.level 0 = ones x :=
  zero_add _

/-- The points on the line form a neat immersion. -/
theorem isNeatImmersion : IsNeatImmersion 0 (points number) where
  mem_flowQuadrant x y f := by
    rw [level_zero, level_zero]
    exact ⟨isBetween_points number_id f, fun i => (points_inl number f i).ge⟩
  map_comp _ _ _ := points_comp number_id
  eq_zero_iff x y f i hy := by
    have := i.2
    omega
  exists_contDiffOn x y s := ⟨Set.univ, fun _ => number s • e, isOpen_univ, contDiffOn_const,
    fun p => ⟨trivial, rfl, fun τ hτ _ => by
      rw [vectorSpan_eq_bot] at hτ
      exact (Submodule.mem_bot ℝ).1 hτ, fun i hy => by
        have := i.2
        omega⟩⟩

/-- The frame is coherent. -/
theorem isCoherentFraming : IsCoherentFraming 0 (points number) (frames number) where
  isBetween x y f _ := by
    rw [level_zero, level_zero]
    exact isBetween_points number_id f
  eq_zero x y f k h := by
    rw [level_zero, level_zero] at h
    exact points_eq_zero number_id f fun h' => h (by have := k.1.2; omega)
  map_comp x y z f g := funext fun _ => points_comp number_id f g
  exists_contDiffOn x y s := by
    refine ⟨Set.univ, fun _ => number s • e, fun _ _ => number s • e, isOpen_univ, contDiffOn_const,
      fun _ => contDiffOn_const, fun p => ⟨trivial, rfl, fun _ => rfl, ?_⟩⟩
    have : Subsingleton (Σ _ : Fin 1, Fin 1) := ⟨fun ⟨_, _⟩ ⟨_, _⟩ =>
      Sigma.ext (Subsingleton.elim _ _) (heq_of_eq (Subsingleton.elim _ _))⟩
    refine (linearIndependent_subsingleton_index_iff _).2 fun k hk => ?_
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, vectorSpan_eq_bot, Submodule.map_bot,
      Submodule.mem_bot, smul_eq_zero_iff_left e_ne_zero, number, sub_eq_zero, Nat.cast_inj] at hk
    have h2 := k.2.1.trans_lt k.2.2
    have h3 := level_zero x
    have h4 := level_zero y
    omega

end Published3.SegmentFlow
