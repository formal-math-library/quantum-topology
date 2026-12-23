/-
The radial instanton on the cylinder over the three-sphere.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Canon.Lemmas.InstantonFloer.Closed.SphereModel
import Canon.Lemmas.InstantonFloer.StereographicDegree
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame

/-!
# The radial instanton over the three-sphere

In the quaternion frame of the three-sphere the constant form `c (i, j, k)` has curvature
`2 (c² - c) (i, j, k)`.  Hence `t ↦ f t (i, j, k)` with `f t = 1 / (1 + e^{2t})` satisfies
`∂A/∂t = *F_A`; it runs from the form `(i, j, k)`, a gauge transform of the trivial connection,
to the trivial connection.

* `GaugeAnalysis.starCurvature_sphereModel_const`: the curvature of `c (i, j, k)`.
* `GaugeAnalysis.sphereInstanton`: the path.
* `GaugeAnalysis.exists_bound_iterate_deriv_instantonProfile`: exponential decay of the
  derivatives of the profile `f`.
-/

open scoped Manifold ContDiff Quaternion
open InstantonFloer.Closed
open SingularInstanton (imUnit)
open Manifold (RoundThree)

noncomputable section

namespace GaugeAnalysis

/-- The curvature of the constant form `c (i, j, k)` in the quaternion frame. -/
theorem starCurvature_sphereModel_const (c : ℝ) (a : Fin 3) (p : RoundThree) :
    starCurvature sphereModel (fun b _ => c • imUnit b) a p =
      (2 * (c ^ 2 - c)) • imUnit a := by
  have hs : ∀ i j k, Manifold.structureFunction sphereModel.isFrame i j k p =
      2 * Manifold.epsVec j k i := fun i j k => Manifold.structureFunction_quatFrame i j k p
  rw [starCurvature]
  have h1 : sphereModel.deriv (a + 1) (fun _ => c • imUnit (a + 2)) p = 0 := by
    simp only [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const]; rfl
  have h2 : sphereModel.deriv (a + 2) (fun _ => c • imUnit (a + 1)) p = 0 := by
    simp only [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const]; rfl
  rw [h1, h2]
  have hsum : ∑ k, (2 * Manifold.epsVec (a + 2) k (a + 1)) • c • imUnit k =
      (2 * c) • imUnit a := by
    fin_cases a <;> simp [Manifold.epsVec, Fin.sum_univ_three, smul_smul]
  have hlie : imUnit (a + 1) * imUnit (a + 2) - imUnit (a + 2) * imUnit (a + 1) =
      imUnit a + imUnit a := by
    fin_cases a <;> ext <;> simp [imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK]
  simp only [hs, hsum, Ring.lie_def, smul_mul_smul_comm, ← smul_sub, hlie]
  module

/-- The profile `f t = 1 / (1 + e^{2t})` of the radial instanton. -/
def instantonProfile (t : ℝ) : ℝ := 1 / (1 + Real.exp (2 * t))

/-- The profile solves `f' = 2 (f² - f)`. -/
theorem hasDerivAt_instantonProfile (t : ℝ) :
    HasDerivAt instantonProfile (2 * (instantonProfile t ^ 2 - instantonProfile t)) t := by
  have h : (1 : ℝ) + Real.exp (2 * t) ≠ 0 := by positivity
  refine ((((hasDerivAt_id t).const_mul 2).exp.const_add 1).fun_inv h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_) |>.congr_deriv ?_
  · simp [instantonProfile]
  · simp only [instantonProfile, id, mul_one]
    field_simp
    ring

/-- The profile takes values in `(0, 1)`. -/
theorem instantonProfile_mem_Ioo (t : ℝ) : instantonProfile t ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := Real.exp_pos (2 * t)
  refine ⟨by unfold instantonProfile; positivity, ?_⟩
  rw [instantonProfile, div_lt_one (by positivity)]
  linarith

/-- The profile is exponentially small for positive times. -/
theorem instantonProfile_le (t : ℝ) : instantonProfile t ≤ Real.exp (-(2 * t)) := by
  rw [instantonProfile, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)

/-- The profile is exponentially close to one for negative times. -/
theorem one_sub_instantonProfile_le (t : ℝ) : 1 - instantonProfile t ≤ Real.exp (2 * t) := by
  have h := Real.exp_pos (2 * t)
  rw [instantonProfile, one_sub_div (by positivity), add_sub_cancel_left,
    div_le_iff₀ (by positivity)]
  nlinarith

/-- The higher derivatives of the profile are `f (1 - f)` times polynomials in `f`. -/
theorem exists_polynomial_iterate_deriv_instantonProfile (j : ℕ) :
    ∃ q : Polynomial ℝ, deriv^[j + 1] instantonProfile =
      fun t => ((Polynomial.X * (1 - Polynomial.X)) * q).eval (instantonProfile t) := by
  induction j with
  | zero =>
    refine ⟨Polynomial.C (-2), funext fun t => ?_⟩
    rw [zero_add, Function.iterate_one, (hasDerivAt_instantonProfile t).deriv]
    simp
    ring
  | succ j ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨-2 * Polynomial.derivative (Polynomial.X * (1 - Polynomial.X) * q), funext fun t => ?_⟩
    rw [Function.iterate_succ_apply', hq]
    have h := HasDerivAt.comp t (Polynomial.hasDerivAt (Polynomial.X * (1 - Polynomial.X) * q)
      (instantonProfile t)) (hasDerivAt_instantonProfile t)
    refine h.deriv.trans ?_
    simp
    ring

/-- The profile is smooth. -/
theorem contDiff_instantonProfile : ContDiff ℝ ∞ instantonProfile :=
  contDiff_const.div (contDiff_const.add (contDiff_const.mul contDiff_id).exp) fun t => by
    positivity

/-- The derivatives of the profile decay exponentially at both ends. -/
theorem exists_bound_iterate_deriv_instantonProfile (j : ℕ) :
    ∃ C : ℝ, ∀ t, |deriv^[j + 1] instantonProfile t| ≤ C * Real.exp (-2 * |t|) := by
  obtain ⟨q, hq⟩ := exists_polynomial_iterate_deriv_instantonProfile j
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    q.continuous.continuousOn
  refine ⟨C, fun t => ?_⟩
  obtain ⟨h0, h1⟩ := instantonProfile_mem_Ioo t
  have hprod : instantonProfile t * (1 - instantonProfile t) ≤ Real.exp (-2 * |t|) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, neg_mul]
      exact (mul_le_of_le_one_right h0.le (by linarith)).trans (instantonProfile_le t)
    · rw [abs_of_nonpos ht, neg_mul, mul_neg, neg_neg]
      exact (mul_le_of_le_one_left (by linarith) h1.le).trans (one_sub_instantonProfile_le t)
  rw [hq]
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  rw [abs_mul, abs_of_nonneg (mul_nonneg h0.le (by linarith)), mul_comm C]
  exact mul_le_mul hprod (hC _ ⟨h0.le, h1.le⟩) (abs_nonneg _) (Real.exp_pos _).le

/-- The radial instanton in temporal gauge. -/
def sphereInstanton (t : ℝ) : Form RoundThree := fun a _ => instantonProfile t • imUnit a

/-- The form `(i, j, k)` of the three-sphere. -/
def sphereMaurerCartan : Form RoundThree := fun a _ => imUnit a

/-- The radial instanton moves along its curvature. -/
theorem hasDerivAt_sphereInstanton (t : ℝ) (a : Fin 3) (p : RoundThree) :
    HasDerivAt (fun s => sphereInstanton s a p)
      (starCurvature sphereModel (sphereInstanton t) a p) t := by
  rw [show sphereInstanton t =
    (fun b _ => instantonProfile t • imUnit b : Form RoundThree) from rfl,
    starCurvature_sphereModel_const]
  exact (hasDerivAt_instantonProfile t).smul_const (imUnit a)

end GaugeAnalysis

end
