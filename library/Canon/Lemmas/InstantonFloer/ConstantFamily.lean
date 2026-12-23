/-
Families of perturbations with gradient zero.
-/
import Canon.InstantonFloer.Closed.Perturbation
import Canon.InstantonFloer.UnitQuaternion
import Canon.Lemmas.InstantonFloer.ClosedModels
import Canon.Lemmas.InstantonFloer.ConstantCylinder
import Canon.Lemmas.InstantonFloer.ModelTubes

/-!
# Constant cylinder functions

* `InstantonFloer.Closed.loopFreeData`: cylinder data without loops, a constant function.
* `InstantonFloer.Closed.constantFamily`: the family of perturbations of the flat torus with
  these data, whose gradients vanish.
* `InstantonFloer.Closed.loopFreeFamily e`: constant cylinder functions for any frame.
-/

open scoped Manifold ContDiff Quaternion
open MeasureTheory

noncomputable section

namespace InstantonFloer.Closed

/-- Data without loops, with the constant `c` as function. -/
def loopFreeData {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (c : ℝ) : CylinderData M where
  l := 0
  q j := j.elim0
  h _ := c
  contMDiff_q j := j.elim0
  periodic_q j := j.elim0
  immersion_q j := j.elim0
  base_q := ⟨1, one_pos, fun j => j.elim0⟩
  contDiff_h := contDiff_const
  invariant_h _ _ _ := rfl
  μ := discDensity
  contDiff_μ := ContDiffBump.contDiff_normed _
  nonneg_μ y := ContDiffBump.nonneg_normed _ y
  support_μ := ⟨1 / 2, by norm_num, fun y hy => Function.notMem_support.1 fun h => by
    rw [discDensity, ContDiffBump.support_normed_eq, mem_ball_zero_iff] at h
    exact absurd h hy.not_gt⟩
  integral_μ := ContDiffBump.integral_normed _

theorem eval_loopFreeData (c : ℝ) (A : Form (Manifold.FlatTorus 3)) :
    (loopFreeData c).eval torusModel A = c := by
  change ∫ y, c * discDensity y = c
  rw [integral_const_mul, show (∫ y, discDensity y) = 1 from ContDiffBump.integral_normed _,
    mul_one]

/-- A family of perturbations on the torus: constant cylinder functions, gradient zero, weights
one. -/
def constantFamily : PerturbationFamily torusModel :=
  PerturbationFamily.ofConstant torusModel (fun i => loopFreeData (1 / (i + 1)))
    (fun i => 1 / (i + 1)) (fun _ => 1) (fun i A => eval_loopFreeData _ A) (fun _ => one_pos)
    fun i => by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

/-- The constant family has gradient zero. -/
theorem gradient_constantFamily (π : constantFamily.Element) (A : Form (Manifold.FlatTorus 3)) :
    constantFamily.gradient π A = 0 := by
  funext a x
  simp [PerturbationFamily.gradient, constantFamily, PerturbationFamily.ofConstant]

/-- The constant family has derivative of the gradient zero. -/
theorem gradientDeriv_constantFamily (π : constantFamily.Element)
    (A b : Form (Manifold.FlatTorus 3)) : constantFamily.gradientDeriv π A b = 0 := by
  funext a x
  simp [PerturbationFamily.gradientDeriv, gradient_constantFamily]

/-- A family of constant cylinder functions, with gradient zero, for any frame. -/
def loopFreeFamily {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) : PerturbationFamily e :=
  PerturbationFamily.ofConstant e (fun _ => loopFreeData 0) 0 (fun _ => 1)
    (fun _ A => by simp [CylinderData.eval, loopFreeData]) (fun _ => one_pos) fun _ => by simp

end InstantonFloer.Closed
