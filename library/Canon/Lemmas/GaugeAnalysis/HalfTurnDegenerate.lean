/-
The irreducible flat connection of the half-turn manifold moves in a family.
-/
import Canon.Lemmas.GaugeAnalysis.HalfTurnFlatConnection
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear

/-!
# A degenerate irreducible flat connection

The flat connection of the half-turn manifold with holonomy the quaternion group keeps flat and
irreducible while its part along the torus is stretched.  The velocity of that stretch is the part
itself, a smooth 1-form in the kernel of the extended Hessian.  So the irreducible critical point
is degenerate, and there is no shift: an eigenvalue there is zero.

* `GaugeAnalysis.HalfTurnFlat.extendedHessian_stretch`: the form is in the kernel.
* `GaugeAnalysis.HalfTurnFlat.exists_ne_zero_hessian_eq_zero`: the connection is degenerate.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed
open Manifold (HalfTurn)
open Manifold.HalfTurn (proj)

noncomputable section

namespace GaugeAnalysis.HalfTurnFlat

/-- The part of the connection along the torus. -/
def stretch : Form HalfTurn := fun a Q => if a = 0 then 0 else connection a Q

/-- It is a connection form. -/
theorem isConnection_stretch : IsConnection stretch := fun a => by
  by_cases ha : a = 0
  · rw [show stretch a = fun _ => 0 from funext fun _ => if_pos ha]
    exact ⟨contMDiff_const, fun _ => rfl⟩
  · rw [show stretch a = connection a from funext fun _ => if_neg ha]
    exact isConnection_connection a

/-- It is not zero. -/
theorem stretch_ne_zero : stretch ≠ 0 := fun h => by
  have h1 := congrArg QuaternionAlgebra.imI (congrFun (congrFun h 1) (proj 0))
  rw [show stretch 1 (proj 0) = connection 1 (proj 0) from rfl, connection_proj] at h1
  simp [component, Real.pi_ne_zero, units_coordinates] at h1

/-- **The extended Hessian kills the stretch.** -/
theorem extendedHessian_stretch :
    extendedHessian halfTurnModel connection (0, stretch) = 0 := by
  have hd : ∀ b a Q, halfTurnModel.deriv b (stretch a) Q =
      if a = 0 then 0 else halfTurnModel.deriv b (connection a) Q := fun b a Q => by
    by_cases ha : a = 0
    · rw [if_pos ha, show stretch a = fun _ => 0 from funext fun _ => if_pos ha]
      simp [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const]
      rfl
    · rw [if_neg ha, show stretch a = connection a from funext fun _ => if_neg ha]
  have hz : ∀ b Q, halfTurnModel.deriv b (0 : HalfTurn → ℍ[ℝ]) Q = 0 := fun b Q => by
    simp [OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const]
    rfl
  refine Prod.ext (funext fun Q => ?_) (funext fun a => funext fun Q => ?_) <;>
    obtain ⟨z, rfl⟩ := Manifold.HalfTurn.proj_surjective Q
  · simp only [extendedHessian, covAdjoint, hd, Manifold.frameDivergence,
      halfTurnModel_structureFunction, deriv_connection_proj, Ring.lie_def]
    simp [Fin.sum_univ_three, stretch, Manifold.HalfTurn.structureConst,
      Manifold.HalfTurn.twistDeriv, connection_proj]
  · have hsc := Real.sin_sq_add_cos_sq (4 * Real.pi * z 0)
    simp only [extendedHessian, covDeriv, starCovCurl, hd, hz, halfTurnModel_structureFunction,
      Ring.lie_def, deriv_connection_proj]
    fin_cases a <;> ext <;>
      simp [stretch, connection_proj, component, Manifold.HalfTurn.structureConst,
        Manifold.HalfTurn.twistDeriv, Fin.sum_univ_three, units_coordinates] <;>
      (first | ring1 | linear_combination (Real.pi ^ 2 / 8) * hsc |
        linear_combination (-(Real.pi ^ 2 / 8)) * hsc |
        linear_combination (Real.pi ^ 2 / 4) * hsc |
        linear_combination (-(Real.pi ^ 2 / 4)) * hsc)

/-- **The irreducible critical point is degenerate**: with loop-free perturbations a smooth pair
that is not zero is sent to zero. -/
theorem exists_ne_zero_hessian_eq_zero (π : (loopFreeFamily halfTurnModel).Element) :
    ∃ u, IsSmoothPair u ∧ u ≠ 0 ∧
      hessian (loopFreeFamily halfTurnModel) π connection u = 0 := by
  refine ⟨(0, stretch), ⟨contMDiff_const, fun _ => rfl, isConnection_stretch⟩,
    fun h => stretch_ne_zero (congrArg Prod.snd h), ?_⟩
  rw [hessian, extendedHessian_stretch]
  refine Prod.ext (funext fun Q => ?_) (funext fun a => funext fun Q => ?_) <;>
    simp [PerturbationFamily.gradientDeriv, PerturbationFamily.gradient, loopFreeFamily,
      PerturbationFamily.ofConstant]

end GaugeAnalysis.HalfTurnFlat
