/-
The weights of the two words of the braid relation on the torus of an S-move.
-/
import Canon.Lemmas.FurtherTheory.Bordism.ParametrizedMorphismLaws
import Canon.Lemmas.FurtherTheory.SMoveTorus.SquareWeight

/-!
# The weights of the braid relation

The twists `t_a`, `t_b` of the torus with one hole are morphisms of integer `0`.  The word
`t_a t_b t_a` has integer `0`, so it is the morphism of the S-move, and the word `t_b t_a t_b` has
integer `-1`.

* `FurtherTheory.SMoveTorus.seamTwistMorphism`, `longitudeTwistMorphism`: the two twists.
* `FurtherTheory.SMoveTorus.comp_seam_longitude_seam`: the first word is the S-move.
* `FurtherTheory.SMoveTorus.weight_longitude_seam_longitude`: the integer of the second.
-/

open Set Function AlgebraicTopology
open scoped Manifold
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open Manifold.FlatTorus FurtherTheory.ParametrizedMorphism

noncomputable section

namespace FurtherTheory.SMoveTorus

theorem isDiscHomeo_seamTwist : IsDiscHomeo (_root_.Equiv.refl oneHoled.index) seamTwist :=
  ⟨preserves_seamTwist, fun _ _ hw => seamTwist_holeDisc (mem_closedBall_zero_iff.1 hw)⟩

theorem isDiscHomeo_longitudeTwist :
    IsDiscHomeo (_root_.Equiv.refl oneHoled.index) longitudeTwist :=
  ⟨preserves_longitudeTwist, fun _ _ hw => longitudeTwist_holeDisc (mem_closedBall_zero_iff.1 hw)⟩

/-- The twist about the seam, of integer `0`. -/
def seamTwistMorphism : Morphism oneHoled oneHoled where
  perm := _root_.Equiv.refl _
  isotopyClass := Quot.mk _ ⟨seamTwist, isDiscHomeo_seamTwist⟩
  weight := 0

/-- The twist about the longitude, of integer `0`. -/
def longitudeTwistMorphism : Morphism oneHoled oneHoled where
  perm := _root_.Equiv.refl _
  isotopyClass := Quot.mk _ ⟨longitudeTwist, isDiscHomeo_longitudeTwist⟩
  weight := 0

/-! ### Three lines in the first cohomology -/

/-- The line of the first winding class, the Lagrangian subspace of the torus. -/
def lineOne : Submodule ℝ (singularCohomologyB ℝ oneHoled.surface.carrier ℝ 1) :=
  ℝ ∙ windingClassOne ℝ

/-- The line of the second winding class. -/
def lineTwo : Submodule ℝ (singularCohomologyB ℝ oneHoled.surface.carrier ℝ 1) :=
  ℝ ∙ windingClassTwo ℝ

/-- The line of the difference. -/
def lineSub : Submodule ℝ (singularCohomologyB ℝ oneHoled.surface.carrier ℝ 1) :=
  ℝ ∙ (windingClassOne ℝ - windingClassTwo ℝ)

theorem mem_span_windingClassOne {v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} :
    v ∈ ℝ ∙ windingClassOne ℝ ↔ periodTwo ℝ v = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
    rw [map_smul, periodTwo_windingClassOne, smul_zero]
  · rw [eq_periodOne_smul_add_periodTwo_smul ℝ v, h, zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem mem_span_windingClassTwo {v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} :
    v ∈ ℝ ∙ windingClassTwo ℝ ↔ periodOne ℝ v = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
    rw [map_smul, periodOne_windingClassTwo, smul_zero]
  · rw [eq_periodOne_smul_add_periodTwo_smul ℝ v, h, zero_smul, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem mem_span_windingClass_sub {v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} :
    v ∈ ℝ ∙ (windingClassOne ℝ - windingClassTwo ℝ) ↔ periodOne ℝ v + periodTwo ℝ v = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
    simp [periodOne_windingClassOne, periodOne_windingClassTwo, periodTwo_windingClassOne,
      periodTwo_windingClassTwo]
  · rw [eq_periodOne_smul_add_periodTwo_smul ℝ v, eq_neg_of_add_eq_zero_right h, neg_smul,
      ← sub_eq_add_neg, ← smul_sub]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The twist about the seam keeps the Lagrangian subspace and takes the difference to the second
line. -/
theorem push_seamTwistMorphism :
    seamTwistMorphism.push lineOne = lineOne ∧ seamTwistMorphism.push lineSub = lineTwo := by
  constructor <;> ext v
  · refine (mem_span_windingClassOne (v := singularCohomologyB.map ℝ ℝ 1
      (seamTwist : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v)).trans ?_
    rw [(map_seamTwist v).2]
    exact mem_span_windingClassOne.symm
  · refine (mem_span_windingClass_sub (v := singularCohomologyB.map ℝ ℝ 1
      (seamTwist : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v)).trans ?_
    rw [(map_seamTwist v).1, (map_seamTwist v).2, sub_add_cancel]
    exact mem_span_windingClassTwo.symm

/-- The twist about the longitude takes the Lagrangian subspace to the difference and keeps the
second line. -/
theorem push_longitudeTwistMorphism :
    longitudeTwistMorphism.push lineOne = lineSub ∧ longitudeTwistMorphism.push lineTwo = lineTwo := by
  constructor <;> ext v
  · refine (mem_span_windingClassOne (v := singularCohomologyB.map ℝ ℝ 1
      (longitudeTwist : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v)).trans ?_
    rw [(map_longitudeTwist v).2]
    exact mem_span_windingClass_sub.symm
  · refine (mem_span_windingClassTwo (v := singularCohomologyB.map ℝ ℝ 1
      (longitudeTwist : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v)).trans ?_
    rw [(map_longitudeTwist v).1]
    exact mem_span_windingClassTwo.symm

/-! ### The weights -/

/-- The form of the torus is that of the periods. -/
theorem form_oneHoled : oneHoled.form = periodForm ℝ :=
  ClosedOrientedManifold.IsCupPairing.eq (k := 1) oneHoled.isLagrangian.choose_spec.1
    (isIntersectionForm_flatTorus_periodForm ℝ)

/-- The index of the three lines is `1`. -/
theorem maslovIndexB_three_lines : oneHoled.form.maslovIndexB lineTwo lineSub lineOne = 1 := by
  rw [form_oneHoled]
  exact maslovIndexB_lines_swap

/-- **The word `t_a t_b t_a` is the morphism of the S-move.** -/
theorem comp_seam_longitude_seam :
    seamTwistMorphism.comp (longitudeTwistMorphism.comp seamTwistMorphism) = sMorphism := by
  refine eq_of_rep rfl (comp_rep ⟨isDiscHomeo_seamTwist, rfl⟩ (comp_rep
    ⟨isDiscHomeo_longitudeTwist, rfl⟩ ⟨isDiscHomeo_seamTwist, rfl⟩)) sMorphism_isRepresentedBy ?_
  rw [comp_weight_of_push_eq _ _ push_seamTwistMorphism.1,
    comp_weight_of_push_eq_right _ _ push_seamTwistMorphism.1]
  rfl

/-- **The word `t_b t_a t_b` has the integer `-1`.** -/
theorem weight_longitude_seam_longitude :
    (longitudeTwistMorphism.comp (seamTwistMorphism.comp longitudeTwistMorphism)).weight = -1 := by
  rw [comp_weight, comp_weight_of_push_eq _ _ push_seamTwistMorphism.1, comp_push]
  change (0 : ℤ) + (0 + 0) - oneHoled.form.maslovIndexB
    (longitudeTwistMorphism.push (seamTwistMorphism.push (longitudeTwistMorphism.push lineOne)))
    (longitudeTwistMorphism.push lineOne) lineOne = -1
  rw [push_longitudeTwistMorphism.1, push_seamTwistMorphism.2, push_longitudeTwistMorphism.2,
    maslovIndexB_three_lines]
  rfl

end FurtherTheory.SMoveTorus

end
