/-
The rotation of the circles on the slices of the ends of the product of pants and a surface.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Space
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverMap

/-!
# The rotation of the ends

The circle acts on the slices of the ends of the product of the plane without two points and a
surface.  The rotations lift to the covering.  A full turn is an element of the group there.

## Main definitions

* `FurtherProofs.PropertyP.endTurn α s`: the rotation by the part `s` of a full turn.

## Main results

* `FurtherProofs.PropertyP.endTurn_one`: the full turn.
* `FurtherProofs.PropertyP.contMDiff_endTurn`
-/

open scoped Manifold ContDiff Topology
open Set Real Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type*}

/-- The rotation of the circles. -/
def EndSlices.turn (s : ℝ) (y : EndSlices R) : EndSlices R :=
  (y.index, (Circle.exp (2 * π * s) * y.proj.1, y.proj.2))

variable [TopologicalSpace R] (α : Fin 2 → C(R, Circle))

/-- The ratios of the functions are squares. -/
theorem endRoots_turn (s : ℝ) (i : Fin 2) (y : EndSlices R) :
    (endRoots α).toFun i (y.turn s) =
      (Circle.exp (π * (endDegree y.index i * s)) : ℂ) ^ 2 * (endRoots α).toFun i y := by
  show (((Circle.exp (2 * π * s) * y.proj.1) ^ endDegree y.index i * α i y.proj.2 : Circle) : ℂ) =
    _ * ((y.proj.1 ^ endDegree y.index i * α i y.proj.2 : Circle) : ℂ)
  rw [← Circle.coe_pow, ← Circle.coe_mul, mul_zpow, ← Circle.exp_zsmul, ← Circle.exp_nsmul,
    mul_assoc]
  congr 3
  simp
  ring

/-- The rotation of the circles on the covering. -/
def endTurn (s : ℝ) : (endRoots α).Cover → (endRoots α).Cover :=
  RootData.coverMap (endRoots_turn α s)

variable {α}

theorem index_endTurn (s : ℝ) (y : (endRoots α).Cover) :
    ((endRoots α).proj (endTurn α s y)).index = ((endRoots α).proj y).index := rfl

theorem endTurn_smul (s : ℝ) (g : Fin 2 → ℤˣ) (y : (endRoots α).Cover) :
    endTurn α s (g • y) = g • endTurn α s y :=
  RootData.coverMap_smul _ g y

theorem endTurn_zero (y : (endRoots α).Cover) : endTurn α 0 y = y := by
  refine RootData.Cover.ext ?_ fun i => ?_
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    show Circle.exp (2 * π * 0) * _ = _
    rw [mul_zero, Circle.exp_zero, one_mul]
    rfl
  · refine (RootData.root_coverMap _ i y).trans ?_
    rw [mul_zero, mul_zero, Circle.exp_zero, Circle.coe_one, one_mul]

theorem endTurn_neg_endTurn (s : ℝ) (y : (endRoots α).Cover) :
    endTurn α (-s) (endTurn α s y) = y := by
  refine RootData.Cover.ext ?_ fun i => ?_
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    show Circle.exp (2 * π * -s) * (Circle.exp (2 * π * s) * _) = _
    rw [← mul_assoc, ← Circle.exp_add, mul_neg, neg_add_cancel, Circle.exp_zero, one_mul]
    rfl
  · refine (RootData.root_coverMap _ i _).trans ((congrArg _ (RootData.root_coverMap _ i y)).trans
      ?_)
    rw [index_endTurn, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, mul_neg, mul_neg,
      neg_add_cancel, Circle.exp_zero, Circle.coe_one, one_mul]

/-- **The full turn** is an element of the group. -/
theorem endTurn_one (y : (endRoots α).Cover) :
    endTurn α 1 y = (fun i => (-1) ^ endDegree ((endRoots α).proj y).index i : Fin 2 → ℤˣ) • y := by
  refine RootData.Cover.ext ?_ fun i => ?_
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    show Circle.exp (2 * π * 1) * _ = _
    rw [mul_one, Circle.exp_two_pi, one_mul]
    rfl
  · refine (RootData.root_coverMap _ i y).trans ?_
    rw [RootData.root_smul]
    congr 1
    rw [mul_one, Circle.coe_exp]
    push_cast
    rw [mul_comm (π : ℂ), mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rcases Int.even_or_odd (endDegree ((endRoots α).proj y).index i) with h | h <;>
      simp [h.neg_one_zpow]

variable [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]

/-- The projection of the slices to the product. -/
theorem isLocalDiffeomorph_proj_proj : IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
    (EndSlices.proj ∘ (endRoots α).proj) := fun y =>
  (RootData.isLocalDiffeomorph_proj (𝓡 3) ∞ y).comp _ _ (EndSlices.isLocalDiffeomorph_proj _)

/-- **The rotation is smooth.** -/
theorem contMDiff_endTurn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
    fun p : ℝ × (endRoots α).Cover => endTurn α p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × (endRoots α).Cover => (endRoots α).proj p.2 :=
    RootData.continuous_proj.comp continuous_snd
  have h2 : Continuous fun p : ℝ × (endRoots α).Cover => endTurn α p.1 p.2 := by
    refine RootData.isClosedEmbedding_val.isInducing.continuous_iff.2 (Continuous.prodMk ?_
      (continuous_pi fun i => ?_))
    · exact (EndSlices.continuous_index.comp h1).prodMk (((Circle.exp.continuous.comp
        (continuous_const.mul continuous_fst)).mul (continuous_fst.comp
          (EndSlices.continuous_proj.comp h1))).prodMk (continuous_snd.comp
            (EndSlices.continuous_proj.comp h1)))
    · refine (continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.mul
        (Continuous.mul ?_ continuous_fst)))).mul ((RootData.continuous_root i).comp continuous_snd)
      exact (continuous_of_discreteTopology (f := fun k => (endDegree k i : ℝ))).comp
        (EndSlices.continuous_index.comp h1)
  refine (isLocalDiffeomorph_proj_proj.contMDiff_comp_iff_left h2).1 ?_
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun p : ℝ × (endRoots α).Cover => ((endRoots α).proj p.2).proj :=
    isLocalDiffeomorph_proj_proj.contMDiff.comp contMDiff_snd
  exact (((contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff).comp
    contMDiff_fst).mul (contMDiff_fst.comp h3)).prodMk (contMDiff_snd.comp h3)

end FurtherProofs.PropertyP
