/-
A perturbation on the flat three-torus with sixteen critical classes, all reducible.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.FlatDirac

/-!
# A flow with sixteen critical classes on the flat three-torus

In the flow of `cubePerturbation ν β` the spinor does not act on the connection, and the connection
acts on the spinor by a number.  The mean of the one-form moves in a cube, and the operator on the
spinors has two real eigenvalues.  So all trajectories are known.

## Main definition

* `TorusCube.cubePerturbation`: the perturbation.

## Main results

* `TorusCube.blownGradient_cube`: the vector field on the blow-up.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)

noncomputable section

namespace FurtherTheory.TorusCube

/-- The operator `φ ↦ D φ + (φ - φ̄) i + i φ̄ i`: `D` is the Dirac operator of the trivial
connection and `φ̄` the mean. -/
def turnedDirac (φ : FlatTorus 3 → ℍ[ℝ]) : FlatTorus 3 → ℍ[ℝ] := fun y =>
  flatDirac φ y + (φ y - ∫ z, φ z ∂haar 3) * unitI + unitI * (∫ z, φ z ∂haar 3) * unitI

/-- The one-form `∗da + (a - m) + ∑ 2 (m k² - 1) dx k`, with `m` the mean of `a`. -/
def formDrift (a : FlatTorus 3 → Fin 3 → ℝ) : FlatTorus 3 → Fin 3 → ℝ := fun y =>
  starCurvature isLocalFrameOn_torus (torusFrame 0) a y + (a y - ∫ z, a z ∂haar 3) +
    fun k => 2 * ((∫ z, a z ∂haar 3) k ^ 2 - 1)

/-- The perturbation that leaves the gradient
`(∗da + (a - m) + ∑ 2 (m k² - 1) dx k, T Φ + (ν ⬝ m + β) Φ)`, with `T` the operator `turnedDirac`
and `m` the mean of `a`. -/
def cubePerturbation (ν : Fin 3 → ℝ) (β : ℝ) :
    MonopoleFloer.Field (FlatTorus 3) → MonopoleFloer.Field (FlatTorus 3) := fun x =>
  (fun y k => formDrift x.1 y k - starCurvature isLocalFrameOn_torus (torusFrame 0) x.1 y k +
      2 * (quadratic (direction isLocalFrameOn_torus (torusFrame 0) y) (x.2 y)
        (Pi.single k 1)).im,
    fun y => turnedDirac x.2 y + (ν ⬝ᵥ (∫ z, x.1 z ∂haar 3) + β) • x.2 y -
      diracOperator isLocalFrameOn_torus (torusFrame 0) x.1 x.2 y)

variable {ν : Fin 3 → ℝ} {β : ℝ} {φ η : FlatTorus 3 → ℍ[ℝ]}

/-- The operator is homogeneous. -/
theorem turnedDirac_smul (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (r : ℝ) :
    turnedDirac (r • φ) = r • turnedDirac φ := by
  have hd (i : Fin 3) (y : FlatTorus 3) :
      frameDeriv torusFrame i (r • φ) y = r • frameDeriv torusFrame i φ y :=
    frameDeriv_clm_apply torusFrame i (r • ContinuousLinearMap.id ℝ ℍ[ℝ])
      (hφ.mdifferentiableAt (by simp))
  funext y
  simp only [turnedDirac, flatDirac, hd, Pi.smul_apply, integral_smul, mul_smul_comm,
    smul_mul_assoc, Fin.sum_univ_three]
  rw [← smul_sub, smul_mul_assoc]
  module

/-- The operator is additive. -/
theorem turnedDirac_add (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) :
    turnedDirac (φ + η) = turnedDirac φ + turnedDirac η := by
  funext y
  have h := flatDirac_add hφ hη y
  simp only [turnedDirac, Pi.add_apply, show φ + η = fun y => φ y + η y from rfl, h, integral_add
    (integrable_of_continuous_torus hφ.continuous) (integrable_of_continuous_torus hη.continuous),
    mul_add, add_mul, sub_mul]
  abel

/-- The spinor of the vector field. -/
theorem spinorGradient_cube {c : BlownUp (FlatTorus 3)}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) :
    spinorGradient isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) c =
      turnedDirac c.spinor + (ν ⬝ᵥ (∫ z, c.form z ∂haar 3) + β) • c.spinor := by
  funext y
  have h (r : ℝ) : (cubePerturbation ν β (c.form, r • c.spinor)).2 y =
      r • (turnedDirac c.spinor y + (ν ⬝ᵥ (∫ z, c.form z ∂haar 3) + β) • c.spinor y -
        diracOperator isLocalFrameOn_torus (torusFrame 0) c.form c.spinor y) := by
    show turnedDirac (r • c.spinor) y + (ν ⬝ᵥ (∫ z, c.form z ∂haar 3) + β) • (r • c.spinor) y -
      diracOperator isLocalFrameOn_torus (torusFrame 0) c.form (r • c.spinor) y = _
    rw [turnedDirac_smul hφ, diracOperator_torus_smul c.form hφ, Pi.smul_apply, Pi.smul_apply]
    module
  have hb : blownPerturbation (cubePerturbation ν β) c y = turnedDirac c.spinor y +
      (ν ⬝ᵥ (∫ z, c.form z ∂haar 3) + β) • c.spinor y -
      diracOperator isLocalFrameOn_torus (torusFrame 0) c.form c.spinor y := by
    unfold blownPerturbation
    split_ifs with h0
    · rw [BlownUp.blowDown, h, inv_smul_smul₀ h0]
    · simp only [h]
      exact ((hasDerivAt_id (0 : ℝ)).smul_const _).deriv.trans (one_smul _ _)
  rw [spinorGradient, hb, add_sub_cancel]
  rfl

/-- The number `∫ ⟨φ, T φ⟩`. -/
def turnedRate (φ : FlatTorus 3 → ℍ[ℝ]) : ℝ := ∫ y, ⟪φ y, turnedDirac φ y⟫ ∂haar 3

/-- The operator preserves smoothness. -/
theorem contMDiff_turnedDirac (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (turnedDirac φ) :=
  ((contMDiff_flatDirac hφ).add (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip unitI).contMDiff.comp
    (hφ.sub contMDiff_const))).add contMDiff_const

/-- The number `Λ`. -/
theorem rate_cube {c : BlownUp (FlatTorus 3)} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) :
    rate isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) c =
      turnedRate c.spinor + (ν ⬝ᵥ (∫ z, c.form z ∂haar 3) + β) * ∫ y, ‖c.spinor y‖ ^ 2 ∂haar 3 := by
  have hc := hφ.continuous
  have hd := (contMDiff_turnedDirac hφ).continuous
  rw [rate, spinorGradient_cube hφ, frameVolume_torusFrame_eq_haar, turnedRate,
    ← integral_const_mul, ← integral_add (integrable_of_continuous_torus (hc.inner hd))
      (integrable_of_continuous_torus (by fun_prop))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]

/-- The vector field on the blow-up, also away from the unit sphere. -/
theorem blownGradient_cube_eq {c : BlownUp (FlatTorus 3)}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) {R : ℝ}
    (hR : turnedRate c.spinor +
      (ν ⬝ᵥ (∫ z, c.form z ∂haar 3) + β) * ∫ y, ‖c.spinor y‖ ^ 2 ∂haar 3 = R) :
    blownGradient isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) c =
      (formDrift c.form, R * c.radius, fun y => turnedDirac c.spinor y +
        (ν ⬝ᵥ (∫ z, c.form z ∂haar 3) + β - R) • c.spinor y) := by
  have hr := (rate_cube (ν := ν) (β := β) hφ).trans hR
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext y k
    simp only [blownGradient, gradient, cubePerturbation, BlownUp.blowDown]
    ring
  · simp only [blownGradient, hr]
  · funext y
    simp only [blownGradient, hr, spinorGradient_cube hφ, Pi.add_apply, Pi.smul_apply]
    module

/-- **The vector field on the blow-up.** -/
theorem blownGradient_cube {c : BlownUp (FlatTorus 3)}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) (h1 : ∫ y, ‖c.spinor y‖ ^ 2 ∂haar 3 = 1) :
    blownGradient isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) c =
      (formDrift c.form, (turnedRate c.spinor + ν ⬝ᵥ (∫ z, c.form z ∂haar 3) + β) * c.radius,
        fun y => turnedDirac c.spinor y - turnedRate c.spinor • c.spinor y) := by
  rw [blownGradient_cube_eq hφ (by rw [h1, mul_one, ← add_assoc])]
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  dsimp only
  module

end FurtherTheory.TorusCube
