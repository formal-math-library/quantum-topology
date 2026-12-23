/-
A complex structure that does not commute with the operator of the flat torus.
-/
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Canon.Lemmas.InstantonFloer.PhaseForm

/-!
# A complex structure on pairs over the flat torus

At the trivial connection of the flat torus the extended Hessian is its symbol.  The structure
`(γ, b) ↦ (-b 0, (γ, -b 2, b 1))`, which has the wrong orientation of the plane of the last two
fields, squares to minus one but does not commute with it.

* `GaugeAnalysis.ClosedComplex.exists_not_commute_leftMul`: the failure to commute.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed
open Manifold.FlatTorus (torusPhase)

noncomputable section

namespace GaugeAnalysis.ClosedComplex

/-- The derivative of the negative of a smooth function. -/
theorem deriv_neg_apply {f : Manifold.FlatTorus 3 → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (a : Fin 3) (x : Manifold.FlatTorus 3) :
    torusModel.deriv a (-f) x = -torusModel.deriv a f x := by
  have h : torusModel.deriv a ((-1 : ℝ) • f) x = (-1 : ℝ) • torusModel.deriv a f x :=
    torusModel.deriv_const_smul a (-1) ((hf x).mdifferentiableAt (by simp))
  simpa only [neg_one_smul] using h

/-- At the trivial connection of the torus the extended Hessian is made of the derivatives along
the three coordinates. -/
theorem extendedHessian_zero_apply (u : Pair (Manifold.FlatTorus 3)) :
    extendedHessian torusModel 0 u =
      (fun x => -∑ a, torusModel.deriv a (u.2 a) x, fun a x => torusModel.deriv a u.1 x +
        (torusModel.deriv (a + 1) (u.2 (a + 2)) x - torusModel.deriv (a + 2) (u.2 (a + 1)) x)) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    simp [extendedHessian, covAdjoint, covDeriv, starCovCurl, torusModel_frameDivergence,
      torusModel_structureFunction, Ring.lie_def]

/-- The wave `sin (2π q₁) j`. -/
def wave (q : Manifold.FlatTorus 3) : ℍ[ℝ] :=
  Complex.imCLM.smulRight (SingularInstanton.imUnit 1) (torusPhase ![0, 1, 0] q)

/-- **With the other orientation of the plane the structure does not commute**: on one smooth
pair the two sides differ. -/
theorem exists_not_commute_leftMul :
    ∃ u : Pair (Manifold.FlatTorus 3), (ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u.1 ∧
      (∀ x, (u.1 x).re = 0) ∧ IsConnection u.2) ∧
      extendedHessian torusModel 0 (-u.2 0, ![u.1, -u.2 2, u.2 1]) ≠
        (-(extendedHessian torusModel 0 u).2 0, ![(extendedHessian torusModel 0 u).1,
          -(extendedHessian torusModel 0 u).2 2, (extendedHessian torusModel 0 u).2 1]) := by
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ wave :=
    (Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).2
      ((ContinuousLinearMap.contDiff _).comp (Manifold.FlatTorus.contDiff_torusPhase _))
  have hd : torusModel.deriv 1 wave 0 = (2 * Real.pi) • (SingularInstanton.imUnit 1) := by
    change Manifold.frameDeriv Manifold.FlatTorus.torusFrame 1
      (fun x => (_ : ℂ →L[ℝ] ℍ[ℝ]) (torusPhase ![0, 1, 0] x)) 0 = _
    rw [Manifold.FlatTorus.frameDeriv_torusFrame_clm_comp _
      ((Manifold.FlatTorus.contDiff_torusPhase _).of_le (by simp)),
      Manifold.FlatTorus.frameDeriv_torusPhase]
    simp [Manifold.FlatTorus.torusPhase, UnitAddTorus.mFourier, Fin.prod_univ_three,
      show (0 : Manifold.FlatTorus 3) 1 = 0 from rfl, AddCircle.toCircle_zero]
  have hz : ∀ (a : Fin 3), torusModel.deriv a (0 : Manifold.FlatTorus 3 → ℍ[ℝ]) 0 = 0 :=
    fun a => torusModel_deriv_const a 0 0
  refine ⟨(0, ![0, 0, wave]), ⟨contMDiff_const, fun _ => rfl, fun a => ?_⟩, fun h => ?_⟩
  · fin_cases a
    · exact ⟨contMDiff_const, fun _ => rfl⟩
    · exact ⟨contMDiff_const, fun _ => rfl⟩
    · exact ⟨hw, fun x => by
        change ((torusPhase ![0, 1, 0] x).im • SingularInstanton.imUnit 1).re = 0
        rw [Quaternion.re_smul]
        simp [SingularInstanton.imUnit]⟩
  · have h0 := congrFun (congrArg Prod.fst h) 0
    simp only [extendedHessian_zero_apply] at h0
    simp [Fin.sum_univ_three, deriv_neg_apply hw, hz, hd] at h0
    have h1 := congrArg QuaternionAlgebra.imJ h0
    rw [Quaternion.imJ_smul, Quaternion.imJ_neg, Quaternion.imJ_smul] at h1
    simp [SingularInstanton.imUnit] at h1
    linarith [Real.pi_pos]

end GaugeAnalysis.ClosedComplex
