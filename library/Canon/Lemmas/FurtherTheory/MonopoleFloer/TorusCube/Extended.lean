/-
The extended linearised equation along paths of constant data on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Kernel
import Canon.MonopoleFloer.Orientation

/-!
# The extended linearised equation at constant data

## Main result

* `TorusCube.extendedHessian_cubePoint`: the operator that orients the trajectories, at constant
  data in the boundary of the blow-up.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

variable {ν m : Fin 3 → ℝ} {β : ℝ} {p : ℍ[ℝ]}

/-- **The extended Hessian** at constant data in the boundary of the blow-up. -/
theorem extendedHessian_cubePoint (hp : ‖p‖ = 1) {x : Extended (FlatTorus 3)}
    (hx : IsSmoothField x.2) :
    extendedHessian isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) (cubePoint m 0 p) x =
      (fun y => (1 / 2) * (∑ i, frameDeriv torusFrame i (fun z => x.2.1 z i) y) -
          ⟪p * unitI, ∫ z, x.2.2 z ∂haar 3⟫,
        (fun y k => formDriftDeriv (fun _ => m) x.2.1 y k - 2 * frameDeriv torusFrame k x.1 y,
          fun y => turnedDirac x.2.2 y - ⟪p, unitI * p * unitI⟫ • x.2.2 y -
            (2 * ⟪∫ z, x.2.2 z ∂haar 3, unitI * p * unitI⟫) • p +
            ((3 * ⟪p, unitI * p * unitI⟫ + ν ⬝ᵥ m + β) * ⟪p, ∫ z, x.2.2 z ∂haar 3⟫) • p -
              x.1 y • (p * unitI))) := by
  obtain ⟨hb, hΦ⟩ := hx
  have iΦ := integrable_of_continuous_torus hΦ.continuous
  set Λ := ⟪p, unitI * p * unitI⟫ with hΛ
  set n := ∫ z, x.2.2 z ∂haar 3 with hn
  set τ := ⟪p, n⟫ with hτ
  have hin (q : ℍ[ℝ]) : ∫ y, ⟪q, x.2.2 y⟫ ∂haar 3 = ⟪q, n⟫ := integral_inner iΦ q
  have hv : toTangent (torusFrame (d := 3)) (cubePoint m 0 p) x.2 =
      (x.2.1, τ, fun y => x.2.2 y - τ • p) := by
    simp only [toTangent, cubePoint, frameVolume_torusFrame_eq_haar, hin]
    rfl
  have hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => x.2.2 y - τ • p := hΦ.sub contMDiff_const
  have hη' : ∫ y, x.2.2 y - τ • p ∂haar 3 = n - τ • p := by
    rw [integral_sub iΦ (integrable_const _)]
    simp [hn]
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have ht : IsTangent (torusFrame (d := 3)) (cubePoint m 0 p)
      (x.2.1, τ, fun y => x.2.2 y - τ • p) := by
    refine ⟨⟨hb, hη⟩, ?_⟩
    rw [frameVolume_torusFrame_eq_haar]
    refine (integral_inner (𝕜 := ℝ) (integrable_of_continuous_torus hη.continuous) p).trans ?_
    rw [hη', inner_sub_right, real_inner_smul_right, hpp, mul_one, sub_self]
  have hT : turnedDirac (fun y => x.2.2 y - τ • p) =
      fun y => turnedDirac x.2.2 y - τ • (unitI * p * unitI) := by
    have h1 : (fun y => x.2.2 y - τ • p) = x.2.2 + fun _ => -τ • p :=
      funext fun y => by simp [sub_eq_add_neg]
    rw [h1, turnedDirac_add hΦ contMDiff_const, turnedDirac_const]
    funext y
    simp [sub_eq_add_neg]
  have hR : turnedRateDeriv (fun _ => p) (fun y => x.2.2 y - τ • p) =
      2 * ⟪n, unitI * p * unitI⟫ - 2 * τ * Λ := by
    rw [turnedRateDeriv_const p hη, hη', inner_sub_left, real_inner_smul_left]
    ring
  have hm : ∫ _ : FlatTorus 3, m ∂haar 3 = m := by simp
  have hg := blownGradient_cubePoint (ν := ν) (β := β) m 0 hp
  have hH := hessian_cube (ν := ν) (β := β) (isConfiguration_cubePoint (m := m) le_rfl hp) ht
  simp only [extendedHessian, hv, hH, hg]
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
    (funext fun y => ?_))
  · simp only [gaugeFixing, spinorSMul_I_torus, frameDivergence_torusFrame,
      frameVolume_torusFrame_eq_haar, zero_mul, add_zero]
    show _ + 0 ^ 2 * _ + ‖p‖ ^ 2 * ∫ z, ⟪-(p * unitI), x.2.2 z⟫ ∂haar 3 = _
    rw [hin, hp, inner_neg_left (p * unitI) n]
    ring
  · show formDriftDeriv (fun _ => m) x.2.1 y k + -2 * frameDeriv torusFrame k x.1 y = _
    ring
  · show turnedDirac (fun y => x.2.2 y - τ • p) y - turnedRate (fun _ => p) • (x.2.2 y - τ • p) -
      turnedRateDeriv (fun _ => p) (fun y => x.2.2 y - τ • p) • p + x.1 y •
        spinorSMul (direction isLocalFrameOn_torus (torusFrame 0) y) Complex.I p +
      ((turnedRate (fun _ => p) + ν ⬝ᵥ (∫ _ : FlatTorus 3, m ∂haar 3) + β) * τ +
        (turnedRateDeriv (fun _ => p) (fun y => x.2.2 y - τ • p) + _) * 0 + 0) • p +
      τ • (unitI * p * unitI - Λ • p) = _
    rw [hT, turnedRate_const, hR, spinorSMul_I_torus, hm]
    module

end FurtherTheory.TorusCube
