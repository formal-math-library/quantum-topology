/-
Frames of `ℝ³` for a complex structure of `ℝ³ × ℝ`.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.TubeExtension
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SlicePair

/-!
# Frames for complex structures

Let `M` be a complex structure of `ℝ³ × ℝ`.  Its upright vector, a vector `y` of `ℝ³` that is not
parallel to it and the part of `M (y, 0)` in `ℝ³` are a frame of `ℝ³`, which is positive if `M` is.
A linear map of `ℝ³` that carries one structure to another compares two such frames by a map that
fixes the axis and is complex linear on the plane.

## Main definitions

* `FurtherNotions.QuadraticCorrection.IsUprightFrame M B`: the endomorphism `B` of `ℝ × ℂ` is such a
  frame.

## Main results

* `FurtherNotions.QuadraticCorrection.IsUprightFrame.det_pos`: the frame is positive.
* `FurtherNotions.QuadraticCorrection.IsUprightFrame.comparison`: the comparison.
-/

open Module Set Function FloerAnalysis FloerAnalysis.LoopSurgery Gauge
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ

/-- The endomorphism `B` of `ℝ × ℂ` sends the axis to the upright vector of `M`, and the plane to a
vector of `ℝ³` and the part of its image in `ℝ³`. -/
structure IsUprightFrame (M : TubeVector →L[ℝ] TubeVector) (B : V₃ →L[ℝ] V₃) : Prop where
  axis : B (1, 0) = tubeCoord (upright M)
  plane : B (0, Complex.I) = tubeCoord (M (tubeCoord.symm (B (0, 1)), 0)).1

variable {M M' : TubeVector →L[ℝ] TubeVector} {B B' g U : V₃ →L[ℝ] V₃}

/-- The standard vectors of `ℝ³` as vectors of `ℝ × ℂ`. -/
theorem tubeCoord_single (i : Fin 3) : tubeCoord (EuclideanSpace.single i 1) =
    (![(1, 0), (0, 1), (0, Complex.I)] : Fin 3 → V₃) i := by
  rw [Manifold3.KKT.tubeCoord_eq]
  fin_cases i <;> exact Prod.ext (by simp) (by apply Complex.ext <;> simp)

/-- A vector of `ℝ × ℂ` in the standard basis. -/
theorem prod_eq_sum (v : V₃) :
    v = v.1 • ((1, 0) : V₃) + v.2.re • ((0, 1) : V₃) + v.2.im • ((0, Complex.I) : V₃) :=
  Prod.ext (by simp) (by apply Complex.ext <;> simp)

/-- The values of an upright frame. -/
theorem IsUprightFrame.apply_eq (h : IsUprightFrame M B) (v : V₃) :
    B v = tubeCoord (v.1 • upright M + v.2.re • tubeCoord.symm (B (0, 1)) +
      v.2.im • (M (tubeCoord.symm (B (0, 1)), 0)).1) := by
  conv_lhs => rw [prod_eq_sum v]
  simp only [map_add, map_smul, h.axis, h.plane, ContinuousLinearEquiv.apply_symm_apply]

/-- **The frame is positive.** -/
theorem IsUprightFrame.det_pos (h : IsUprightFrame M B) (hM : ∀ v, M (M v) = -v)
    (hpos : IsPositiveTubeMap M) (hy : ∀ c : ℝ, tubeCoord.symm (B (0, 1)) ≠ c • upright M) :
    0 < B.det := by
  set y := tubeCoord.symm (B (0, 1))
  have h1 := hpos (0, 1) (y, 0)
  have h2 : tubeBasis.det ![((0 : E3), (1 : ℝ)), M (0, 1), (y, 0), M (y, 0)] ≠ 0 := by
    have h3 := linearIndependent_quadruple (J := (M : TubeVector →ₗ[ℝ] TubeVector)) hM
      (v := ((0 : E3), (1 : ℝ))) (w := (y, (0 : ℝ)))
      (fun e => one_ne_zero (congrArg Prod.snd e : (1 : ℝ) = 0)) fun a b e => hy (-b) (by
        have := congrArg Prod.fst e
        simp only [Prod.fst_add, Prod.smul_fst, smul_zero, zero_add] at this
        rw [← this]
        simp [upright])
    exact ((tubeBasis.is_basis_iff_det).1
      ⟨h3, h3.span_eq_top_of_card_eq_finrank' (by simp)⟩).ne_zero
  have h3 : tubeBasis.det ![((0 : E3), (1 : ℝ)), M (0, 1), (y, 0), M (y, 0)] = B.det := by
    have e1 : M (0, 1) = (-upright M, (M (0, 1)).2) := Prod.ext (by simp [upright]) rfl
    have e2 : M (y, 0) = ((M (y, 0)).1, (M (y, 0)).2) := rfl
    have e3 : Manifold3.KKT.coefficientFrames B = ![upright M, y, (M (y, 0)).1] := by
      funext i
      rw [Manifold3.KKT.coefficientFrames_apply, h.apply_eq, ContinuousLinearEquiv.symm_apply_apply,
        tubeCoord_single]
      fin_cases i <;> simp [y]
    rw [e1, e2, tubeBasis_det_upright, ← Manifold3.KKT.det_coefficientFrames, e3, Basis.det_apply,
      Matrix.det_fin_three, inner_neg_left, neg_neg]
    simp [PiLp.inner_apply, Fin.sum_univ_three, Basis.toMatrix_apply, crossBilin, crossProduct]
    ring
  exact lt_of_lt_of_eq (lt_of_le_of_ne h1 (Ne.symm h2)) h3

/-- **Comparison of two frames.**  Let `g` carry the structure `M'` to `M`, fixing the upright
direction, and let `U` compare a frame for `M'` with one for `M`.  Then `U` fixes the axis and is
complex linear on the plane, and the vector of the plane of the first frame is carried to the
complex combination with the same coefficient. -/
theorem IsUprightFrame.comparison (h : IsUprightFrame M B) (h' : IsUprightFrame M' B')
    (hM : ∀ v, M (M v) = -v) (hB : Injective B)
    (hg : ∀ v : TubeVector, M (tubeCoord.symm (g (tubeCoord v.1)), v.2) =
      (tubeCoord.symm (g (tubeCoord (M' v).1)), (M' v).2)) (hU : ∀ v, B (U v) = g (B' v)) :
    U (1, 0) = (1, 0) ∧ (∀ ζ, (U (0, ζ)).2 = (U (0, 1)).2 * ζ) ∧ ∃ α : ℂ,
      ((tubeCoord.symm (g (B' (0, 1))), 0) : TubeVector) = α.re • ((0 : E3), (1 : ℝ)) +
        α.im • M (0, 1) + (U (0, 1)).2.re • ((tubeCoord.symm (B (0, 1)), 0) : TubeVector) +
          (U (0, 1)).2.im • M (tubeCoord.symm (B (0, 1)), 0) := by
  set y := tubeCoord.symm (B (0, 1)) with hy
  set x := tubeCoord.symm (g (B' (0, 1))) with hx
  set β := (U (0, 1)).2 with hβ
  have h1 : U (1, 0) = (1, 0) := hB (by
    have e1 := congrArg Prod.fst (hg (0, 1))
    have e2 : tubeCoord.symm (g (tubeCoord (0 : E3))) = 0 := by simp
    rw [show (((0 : E3), (1 : ℝ)) : TubeVector).1 = 0 from rfl, e2] at e1
    rw [hU, h.axis, h'.axis, upright, upright, map_neg, map_neg, map_neg]
    refine congrArg Neg.neg ?_
    rw [← tubeCoord.symm_apply_eq]
    exact e1.symm)
  -- the image of the first vector of the plane
  have h2 : x = (U (0, 1)).1 • upright M + β.re • y + β.im • (M (y, 0)).1 := by
    rw [hx, ← hU, h.apply_eq, ContinuousLinearEquiv.symm_apply_apply]
  let α : ℂ := ⟨(U (0, 1)).1 * (M (0, 1)).2 - β.im * (M (y, 0)).2, -(U (0, 1)).1⟩
  have h3 : ((x, 0) : TubeVector) = α.re • ((0 : E3), (1 : ℝ)) + α.im • M (0, 1) +
      β.re • ((y, 0) : TubeVector) + β.im • M (y, 0) := by
    refine Prod.ext ?_ ?_
    · simp [h2, α, upright]
    · simp [α]
      ring
  -- the image of the second one
  have h4 : U (0, Complex.I) = (-α.re, β * Complex.I) := hB (by
    have e1 := congrArg Prod.fst (hg (tubeCoord.symm (B' (0, 1)), 0))
    simp only [ContinuousLinearEquiv.apply_symm_apply, ← h'.plane, ← hx] at e1
    rw [hU, tubeCoord.symm_apply_eq.1 e1.symm, h3, h.apply_eq, ← hy]
    refine congrArg tubeCoord ?_
    simp only [map_add, map_smul, hM]
    simp [upright]
    module)
  refine ⟨h1, fun ζ => ?_, α, h3⟩
  have e : ((0, ζ) : V₃) = ζ.re • ((0, 1) : V₃) + ζ.im • ((0, Complex.I) : V₃) :=
    Prod.ext (by simp) (by apply Complex.ext <;> simp)
  rw [e, map_add, map_smul, map_smul, h4, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, ← hβ]
  apply Complex.ext <;> simp <;> ring

end FurtherNotions.QuadraticCorrection

end
