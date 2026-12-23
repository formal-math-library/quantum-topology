/-
The term of order zero of the extended Hessian at the radial connections of the three-sphere.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedSphereRadialFlow

/-!
# The term of order zero at `s (i, j, k)`

At the connection `s (i, j, k)` of the three-sphere in its quaternion frame the extended Hessian
is the operator of Dirac type plus a constant symmetric matrix `radialTerm s`, and
`1 + radialTerm s` has norm at most `1 + 3 s` for `0 ≤ s ≤ 1`.

## Main results

* `FurtherNotions.PoincareGrade.norm_add_radialTerm_le`: the bound.
-/

open Module InstantonFloer.Closed FarTopology.InstantonClosed MeasureTheory GaugeAnalysis.SphereGrade
open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold (RoundThree)
open SingularInstanton (imUnit)

noncomputable section

namespace FurtherNotions.PoincareGrade

/-- The term of order zero at `s (i, j, k)`. -/
def radialTerm (s : ℝ) : PairSpace →L[ℝ] PairSpace :=
  orderZeroAt sphereModel (radialForm s) ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The first component of the term. -/
theorem radialTerm_apply_zero (s : ℝ) (p : PairSpace) :
    radialTerm s p 0 =
      -(s • ⁅imUnit 0, p 1⁆ + s • ⁅imUnit 1, p 2⁆ + s • ⁅imUnit 2, p 3⁆) := by
  simp only [radialTerm, orderZeroAt_apply_zero, frameDivergence_sphereModel, zero_smul, zero_add,
    Fin.sum_univ_three, radialForm, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
  rfl

/-- The other components of the term. -/
theorem radialTerm_apply_succ (s : ℝ) (p : PairSpace) (a : Fin 3) :
    radialTerm s p a.succ = s • ⁅imUnit a, p 0⁆ - (2 : ℝ) • p a.succ +
      s • ⁅imUnit (a + 1), p (a + 2).succ⁆ - s • ⁅imUnit (a + 2), p (a + 1).succ⁆ := by
  rw [radialTerm, orderZeroAt_apply_succ]
  rw [sum_structureFunction_sphere _ (fun k => p k.succ) a]
  simp only [radialForm, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- The term does not depend on the point. -/
theorem orderZeroAt_radialForm (s : ℝ) (x : RoundThree) :
    orderZeroAt sphereModel (radialForm s) x = radialTerm s := by
  ext p k : 2
  refine Fin.cases ?_ (fun a => ?_) k
  · simp only [radialTerm, orderZeroAt_apply_zero, frameDivergence_sphereModel, radialForm]
  · simp only [radialTerm, orderZeroAt_apply_succ, radialForm,
      sum_structureFunction_sphere _ (fun k => p k.succ) a]

/-- The last three components one by one. -/
theorem radialTerm_apply (s : ℝ) (p : PairSpace) :
    radialTerm s p 1 = s • ⁅imUnit 0, p 0⁆ - (2 : ℝ) • p 1 + s • ⁅imUnit 1, p 3⁆ -
        s • ⁅imUnit 2, p 2⁆ ∧
      radialTerm s p 2 = s • ⁅imUnit 1, p 0⁆ - (2 : ℝ) • p 2 + s • ⁅imUnit 2, p 1⁆ -
        s • ⁅imUnit 0, p 3⁆ ∧
      radialTerm s p 3 = s • ⁅imUnit 2, p 0⁆ - (2 : ℝ) • p 3 + s • ⁅imUnit 0, p 2⁆ -
        s • ⁅imUnit 1, p 1⁆ :=
  ⟨radialTerm_apply_succ s p 0, radialTerm_apply_succ s p 1, radialTerm_apply_succ s p 2⟩

/-- The term is symmetric. -/
theorem inner_radialTerm (s : ℝ) (p q : PairSpace) : ⟪radialTerm s p, q⟫ = ⟪p, radialTerm s q⟫ := by
  obtain ⟨p1, p2, p3⟩ := radialTerm_apply s p
  obtain ⟨q1, q2, q3⟩ := radialTerm_apply s q
  simp only [PiLp.inner_apply, Fin.sum_univ_four, radialTerm_apply_zero, p1, p2, p3, q1, q2, q3,
    Quaternion.inner_def, Ring.lie_def]
  simp [imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK]
  ring

/-- The bound at the flat connection. -/
theorem norm_add_radialTerm_one_le (p : PairSpace) : ‖p + radialTerm 1 p‖ ≤ 4 * ‖p‖ := by
  obtain ⟨p1, p2, p3⟩ := radialTerm_apply 1 p
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Fin.sum_univ_four, PiLp.add_apply, radialTerm_apply_zero, p1, p2, p3,
    Quaternion.inner_def, Ring.lie_def]
  simp [imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK]
  linarith [sq_nonneg (7 * (p 2).imK + 4 * (p 0).imI), sq_nonneg (7 * (p 3).imJ - 4 * (p 0).imI),
    sq_nonneg (7 * (p 3).imI + 4 * (p 0).imJ), sq_nonneg (7 * (p 1).imK - 4 * (p 0).imJ),
    sq_nonneg (7 * (p 1).imJ + 4 * (p 0).imK), sq_nonneg (7 * (p 2).imI - 4 * (p 0).imK),
    sq_nonneg (p 0).imI, sq_nonneg (p 0).imJ, sq_nonneg (p 0).imK, sq_nonneg (p 1).imI,
    sq_nonneg (p 2).imJ, sq_nonneg (p 3).imK, sq_nonneg (p 0).re, sq_nonneg (p 1).re,
    sq_nonneg (p 2).re, sq_nonneg (p 3).re]

/-- **The bound.** -/
theorem norm_add_radialTerm_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (p : PairSpace) :
    ‖p + radialTerm s p‖ ≤ (1 + 3 * s) * ‖p‖ := by
  have hz : ‖p + radialTerm 0 p‖ = ‖p‖ := by
    obtain ⟨p1, p2, p3⟩ := radialTerm_apply 0 p
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, Fin.sum_univ_four, PiLp.add_apply, radialTerm_apply_zero, p1, p2,
      p3, zero_smul, add_zero, zero_sub, sub_zero, neg_zero]
    have h : ∀ q : ℍ[ℝ], q + -((2 : ℝ) • q) = -q := fun q => by module
    simp only [h, inner_neg_neg]
  have hs : p + radialTerm s p = (1 - s) • (p + radialTerm 0 p) + s • (p + radialTerm 1 p) := by
    have h := orderZeroAt_segment sphereModel (radialForm 0) (radialForm 1) s
      ⟨EuclideanSpace.single 0 1, by simp⟩
    rw [show (1 - s) • radialForm 0 + s • radialForm 1 = radialForm s from
      funext fun a => funext fun x => by simp [radialForm]] at h
    rw [radialTerm, h]
    simp only [_root_.add_apply, _root_.smul_apply, radialTerm]
    module
  rw [hs]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hz, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (norm_add_radialTerm_one_le p) h0]

end FurtherNotions.PoincareGrade
