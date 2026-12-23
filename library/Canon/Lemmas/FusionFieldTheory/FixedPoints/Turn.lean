/-
The rotation group of the plane as the circle, covered by the real line.
-/
import Canon.Topology.RotationGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Turns of the plane

* `FusionFieldTheory.circleRotationHomeomorph`: the rotation group of the plane is the circle.
* `FusionFieldTheory.turn`: the rotation by a number of full turns, a covering of the rotation
  group by the real line.
* `FusionFieldTheory.exists_turn_lift`: lifts of curves through the covering.
-/

noncomputable section

open Matrix

namespace FusionFieldTheory

/-- The rotation of the plane given by a number on the unit circle. -/
def circleRotation (z : Circle) : rotationGroup 2 :=
  ⟨⟨!![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re], by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    refine (mem_orthogonalGroup_iff _ _).2 ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first
        | ring1
        | linear_combination h⟩, by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    change Matrix.det !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] = 1
    rw [det_fin_two_of]
    linear_combination h⟩

/-- Rotations multiply as the numbers do. -/
theorem circleRotation_mul (z w : Circle) :
    circleRotation (z * w) = circleRotation z * circleRotation w := by
  refine Subtype.ext (Subtype.ext ?_)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circleRotation] <;> ring

/-- A rotation of the plane is given by its first column. -/
theorem rotationGroup_two_entries (g : rotationGroup 2) :
    g.1.1 1 1 = g.1.1 0 0 ∧ g.1.1 0 1 = -g.1.1 1 0 ∧
      g.1.1 0 0 * g.1.1 0 0 + g.1.1 1 0 * g.1.1 1 0 = 1 := by
  have hd : g.1.1.det = 1 := g.2
  rw [det_fin_two] at hd
  have h := (mem_orthogonalGroup_iff' _ _).1 g.1.2
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  refine ⟨?_, ?_, h00⟩
  · linear_combination g.1.1 0 0 * hd - g.1.1 1 1 * h00 + g.1.1 1 0 * h01
  · linear_combination -g.1.1 1 0 * hd - g.1.1 0 1 * h00 + g.1.1 0 0 * h01

/-- The rotation group of the plane is homeomorphic to the circle. -/
def circleRotationHomeomorph : Circle ≃ₜ rotationGroup 2 where
  toFun := circleRotation
  invFun g := ⟨⟨g.1.1 0 0, g.1.1 1 0⟩, by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [Complex.norm_def, Complex.normSq_mk, (rotationGroup_two_entries g).2.2, Real.sqrt_one]⟩
  left_inv z := by
    refine Circle.ext (Complex.ext ?_ ?_) <;> simp [circleRotation]
  right_inv g := by
    obtain ⟨h₁, h₂, -⟩ := rotationGroup_two_entries g
    refine Subtype.ext (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [circleRotation, h₁, h₂]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hv : Continuous fun g : rotationGroup 2 =>
        (g : orthogonalGroup (Fin 2) ℝ).1 :=
      continuous_subtype_val.comp continuous_subtype_val
    have h : ∀ i j, Continuous fun g : rotationGroup 2 => g.1.1 i j := fun i j =>
      hv.matrix_elem i j
    exact Complex.equivRealProdCLM.symm.continuous.comp ((h 0 0).prodMk (h 1 0))

/-- The rotation of the plane by `x` full turns. -/
def turn : C(ℝ, rotationGroup 2) :=
  ⟨fun x => circleRotation (Circle.exp (2 * Real.pi * x)),
    circleRotationHomeomorph.continuous.comp (Circle.exp.continuous.comp (continuous_const_mul _))⟩

/-- Turns add as rotations multiply. -/
theorem turn_add (x y : ℝ) : turn (x + y) = turn x * turn y := by
  change circleRotation _ = circleRotation _ * circleRotation _
  rw [mul_add, Circle.exp_add, circleRotation_mul]

/-- Two numbers of turns give one rotation exactly when they differ by an integer. -/
theorem turn_eq_turn_iff (x y : ℝ) : turn x = turn y ↔ ∃ n : ℤ, x = y + n := by
  refine (circleRotationHomeomorph.injective.eq_iff.trans Circle.exp_eq_exp).trans
    (exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩)
  · refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
    linear_combination h
  · rw [h]
    ring

/-- No turn is the unit. -/
theorem turn_zero : turn 0 = 1 := by
  have h := turn_add 0 0
  rw [add_zero] at h
  exact mul_eq_left.1 h.symm

/-- A whole number of turns is the unit. -/
theorem turn_intCast (n : ℤ) : turn n = 1 :=
  ((turn_eq_turn_iff n 0).2 ⟨n, (zero_add _).symm⟩).trans turn_zero

/-- The turns cover the rotation group. -/
theorem isCoveringMap_turn : IsCoveringMap turn :=
  (Circle.isCoveringMap_exp.comp_homeomorph
    (Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne')).homeomorph_comp
      circleRotationHomeomorph

/-- Every rotation is a turn. -/
theorem turn_surjective : Function.Surjective turn :=
  (circleRotationHomeomorph.surjective.comp Circle.exp_surjective).comp
    (Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne').surjective

/-- A curve of rotations lifts to a curve of turns with any starting value over its start. -/
theorem exists_turn_lift (f : C(ℝ, rotationGroup 2)) (x : ℝ) (h : turn x = f 0) :
    ∃ F : C(ℝ, ℝ), F 0 = x ∧ ∀ t, turn (F t) = f t := by
  obtain ⟨F, ⟨h₀, hF⟩, -⟩ := isCoveringMap_turn.existsUnique_continuousMap_lifts f 0 x h
  exact ⟨F, h₀, fun t => congrFun hF t⟩

end FusionFieldTheory
