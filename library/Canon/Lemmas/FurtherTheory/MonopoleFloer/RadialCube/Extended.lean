/-
The extended Hessian at irreducible constant data on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.Flow
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Extended

/-!
# The extended Hessian at irreducible constant data

## Main result

* `RadialCube.extendedHessian_radialCube`: the operator that orients the trajectories, at constant
  data with a positive radius.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherTheory.TorusCube

noncomputable section

namespace FurtherTheory.RadialCube

variable {β κ r s : ℝ} {m : Fin 3 → ℝ} {p : ℍ[ℝ]}

/-- **The extended Hessian** at constant data in an eigenspace: the radius changes the number `β`
and adds a term to the gauge fixing. -/
theorem extendedHessian_radialCube (hr : 0 ≤ r) (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p)
    {x : Extended (FlatTorus 3)} (hx : IsSmoothField x.2) :
    extendedHessian isLocalFrameOn_torus (torusFrame 0) (radialCube β κ) (cubePoint m r p) x =
      extendedHessian isLocalFrameOn_torus (torusFrame 0)
          (cubePerturbation 0 (β + 3 * κ * r ^ 2)) (cubePoint m 0 p) x +
        (fun y => -(r ^ 2 * ⟪p * unitI, x.2.2 y⟫), 0) := by
  rw [extendedHessian_cubePoint hp hx]
  obtain ⟨hb, hΦ⟩ := hx
  have iΦ := integrable_of_continuous_torus hΦ.continuous
  set n := ∫ z, x.2.2 z ∂haar 3 with hn
  set τ := ⟪p, n⟫ with hτ
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hL : ⟪p, unitI * p * unitI⟫ = s := by rw [hs, real_inner_smul_right, hpp, mul_one]
  have hin (q : ℍ[ℝ]) : ∫ y, ⟪q, x.2.2 y⟫ ∂haar 3 = ⟪q, n⟫ := integral_inner iΦ q
  have hv : toTangent (torusFrame (d := 3)) (cubePoint m r p) x.2 =
      (x.2.1, τ, fun y => x.2.2 y - τ • p) := by
    simp only [toTangent, cubePoint, frameVolume_torusFrame_eq_haar, hin]
    rfl
  have hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => x.2.2 y - τ • p := hΦ.sub contMDiff_const
  have hη' : ∫ y, x.2.2 y - τ • p ∂haar 3 = n - τ • p := by
    rw [integral_sub iΦ (integrable_const _)]
    simp [hn]
  have h0 : ⟪p, n - τ • p⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hpp, mul_one, sub_self]
  have ht : IsTangent (torusFrame (d := 3)) (cubePoint m r p)
      (x.2.1, τ, fun y => x.2.2 y - τ • p) := by
    refine ⟨⟨hb, hη⟩, ?_⟩
    rw [frameVolume_torusFrame_eq_haar]
    exact (integral_inner (𝕜 := ℝ) (integrable_of_continuous_torus hη.continuous) p).trans
      (hη' ▸ h0)
  have hT : turnedDirac (fun y => x.2.2 y - τ • p) =
      fun y => turnedDirac x.2.2 y - τ • (unitI * p * unitI) := by
    have h1 : (fun y => x.2.2 y - τ • p) = x.2.2 + fun _ => -τ • p :=
      funext fun y => by simp [sub_eq_add_neg]
    rw [h1, turnedDirac_add hΦ contMDiff_const, turnedDirac_const]
    funext y
    simp [sub_eq_add_neg]
  have hR : turnedRateDeriv (fun _ => p) (fun y => x.2.2 y - τ • p) = 0 := by
    rw [turnedRateDeriv_const p hη, hη', hs, real_inner_smul_right, real_inner_comm, h0, mul_zero,
      mul_zero]
  have hc := isConfiguration_cubePoint (m := m) hr hp
  have hg := blownGradient_radialCube_cubePoint (β := β) (κ := κ) m r hp
  simp only [extendedHessian, hv, hessian_radialCube hc ht, hessian_cube hc ht, hg]
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
    (funext fun y => ?_))
  · simp only [gaugeFixing, spinorSMul_I_torus, frameDivergence_torusFrame,
      frameVolume_torusFrame_eq_haar, zero_mul, add_zero]
    show _ + r ^ 2 * ⟪-(p * unitI), x.2.2 y⟫ + ‖p‖ ^ 2 * ∫ z, ⟪-(p * unitI), x.2.2 z⟫ ∂haar 3 =
      (1 / 2) * (∑ i, frameDeriv torusFrame i (fun z => x.2.1 z i) y) - ⟪p * unitI, n⟫ +
        -(r ^ 2 * ⟪p * unitI, x.2.2 y⟫)
    rw [hin, hp, inner_neg_left (p * unitI) n, inner_neg_left]
    ring
  · show formDriftDeriv (fun _ => m) x.2.1 y k + 0 + -2 * frameDeriv torusFrame k x.1 y =
      formDriftDeriv (fun _ => m) x.2.1 y k - 2 * frameDeriv torusFrame k x.1 y + 0
    ring
  · show turnedDirac (fun y => x.2.2 y - τ • p) y - turnedRate (fun _ => p) • (x.2.2 y - τ • p) -
      turnedRateDeriv (fun _ => p) (fun y => x.2.2 y - τ • p) • p + 0 + x.1 y •
        spinorSMul (direction isLocalFrameOn_torus (torusFrame 0) y) Complex.I p +
      ((turnedRate (fun _ => p) + 0 ⬝ᵥ (∫ _ : FlatTorus 3, m ∂haar 3) + β) * τ +
        (turnedRateDeriv (fun _ => p) (fun y => x.2.2 y - τ • p) + _) * r +
          3 * κ * r ^ 2 * τ + 0) • p + τ • (unitI * p * unitI - ⟪p, unitI * p * unitI⟫ • p) =
      turnedDirac x.2.2 y - ⟪p, unitI * p * unitI⟫ • x.2.2 y -
        (2 * ⟪n, unitI * p * unitI⟫) • p +
          ((3 * ⟪p, unitI * p * unitI⟫ + 0 ⬝ᵥ m + (β + 3 * κ * r ^ 2)) * ⟪p, n⟫) • p -
            x.1 y • (p * unitI) + 0
    rw [hT, hR, turnedRate_const, hL, spinorSMul_I_torus, hs, real_inner_smul_right,
      real_inner_comm, ← hτ, zero_dotProduct, zero_dotProduct]
    simp only [zero_dotProduct]
    module

end FurtherTheory.RadialCube
