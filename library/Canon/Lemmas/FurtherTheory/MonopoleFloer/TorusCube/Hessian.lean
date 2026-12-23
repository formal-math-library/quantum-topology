/-
The linearised flow with sixteen critical classes on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Classes

/-!
# The derivative of the vector field

## Main result

* `TorusCube.hessian_cube`: the derivative of the vector field on the blow-up.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

/-- The derivative of the rate at `φ` in the direction `η`. -/
def turnedRateDeriv (φ η : FlatTorus 3 → ℍ[ℝ]) : ℝ :=
  ∫ y, ⟪η y, turnedDirac φ y⟫ + ⟪φ y, turnedDirac η y⟫ ∂haar 3

variable {ν : Fin 3 → ℝ} {β : ℝ} {φ η : FlatTorus 3 → ℍ[ℝ]} {a b : FlatTorus 3 → Fin 3 → ℝ}

/-- The derivative of the drift at the form `a` in the direction `b`. -/
def formDriftDeriv (a b : FlatTorus 3 → Fin 3 → ℝ) : FlatTorus 3 → Fin 3 → ℝ := fun y =>
  starCurvature isLocalFrameOn_torus (torusFrame 0) b y + (b y - ∫ z, b z ∂haar 3) +
    fun k => 4 * (∫ z, a z ∂haar 3) k * (∫ z, b z ∂haar 3) k

/-- The mean along a line. -/
theorem integral_add_smul (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (s : ℝ) :
    ∫ z, (a + s • b) z ∂haar 3 = (∫ z, a z ∂haar 3) + s • ∫ z, b z ∂haar 3 := by
  have i1 := integrable_of_continuous_torus ha.continuous
  have i2 := integrable_of_continuous_torus hb.continuous
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [integral_add i1 (i2.fun_smul s), integral_smul]

/-- The drift along a line. -/
theorem formDrift_add_smul (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (s : ℝ) (y : FlatTorus 3) (k : Fin 3) :
    formDrift (a + s • b) y k = formDrift a y k + s * formDriftDeriv a b y k +
      s * s * (2 * (∫ z, b z ∂haar 3) k ^ 2) := by
  have hd (i j : Fin 3) : frameDeriv torusFrame i (fun z => a z j + s * b z j) y =
      frameDeriv torusFrame i (fun z => a z j) y +
        s * frameDeriv torusFrame i (fun z => b z j) y := by
    have h1 := (contMDiff_pi_space.1 ha j).mdifferentiableAt (x := y) (by simp)
    have h2 := (contMDiff_pi_space.1 hb j).mdifferentiableAt (x := y) (by simp)
    have h3 := frameDeriv_clm_apply torusFrame i (s • ContinuousLinearMap.id ℝ ℝ) h2
    have h4 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => s * b z j) y :=
      ((s • ContinuousLinearMap.id ℝ ℝ).mdifferentiableAt).comp y h2
    refine (frameDeriv_fun_add torusFrame i h1 h4).trans (congrArg (_ + ·) h3)
  rw [formDrift, integral_add_smul ha hb]
  simp only [formDrift, formDriftDeriv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    starCurvature_torus, hd, smul_eq_mul]
  ring

/-- The rate along a line. -/
theorem turnedRate_add_smul (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) (s : ℝ) :
    turnedRate (φ + s • η) = turnedRate φ + s * turnedRateDeriv φ η + s * s * turnedRate η := by
  have hc := hφ.continuous
  have hn := hη.continuous
  have hTc := (contMDiff_turnedDirac hφ).continuous
  have hTn := (contMDiff_turnedDirac hη).continuous
  have hT : turnedDirac (φ + s • η) = turnedDirac φ + s • turnedDirac η := by
    rw [turnedDirac_add (η := s • η) hφ ((s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hη),
      turnedDirac_smul hη]
  have i0 : Integrable (fun y => ⟪φ y, turnedDirac φ y⟫) (haar 3) :=
    integrable_of_continuous_torus (hc.inner hTc)
  have i1 : Integrable (fun y => ⟪η y, turnedDirac φ y⟫ + ⟪φ y, turnedDirac η y⟫) (haar 3) :=
    integrable_of_continuous_torus ((hn.inner hTc).add (hc.inner hTn))
  have i2 : Integrable (fun y => ⟪η y, turnedDirac η y⟫) (haar 3) :=
    integrable_of_continuous_torus (hn.inner hTn)
  have e (y : FlatTorus 3) : ⟪(φ + s • η) y, turnedDirac (φ + s • η) y⟫ =
      ⟪φ y, turnedDirac φ y⟫ + s * (⟪η y, turnedDirac φ y⟫ + ⟪φ y, turnedDirac η y⟫) +
        s * s * ⟪η y, turnedDirac η y⟫ := by
    rw [hT]
    simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  rw [turnedRate]
  simp only [e]
  rw [integral_add (i0.fun_add (i1.const_mul _)) (i2.const_mul _),
    integral_add i0 (i1.const_mul _), integral_const_mul, integral_const_mul]
  rfl

/-- **The derivative of the vector field** at a configuration in a tangent direction. -/
theorem hessian_cube {c : BlownUp (FlatTorus 3)} {v : Tangent (FlatTorus 3)}
    (hc : IsConfiguration (torusFrame (d := 3)) c) (hv : IsTangent (torusFrame (d := 3)) c v) :
    hessian isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) c v =
      (formDriftDeriv c.form v.1,
        (turnedRate c.spinor + ν ⬝ᵥ (∫ z, c.form z ∂haar 3) + β) * v.2.1 +
          (turnedRateDeriv c.spinor v.2.2 + ν ⬝ᵥ (∫ z, v.1 z ∂haar 3)) * c.radius,
        fun y => turnedDirac v.2.2 y - turnedRate c.spinor • v.2.2 y -
          turnedRateDeriv c.spinor v.2.2 • c.spinor y) := by
  obtain ⟨⟨ha, hφ⟩, -, h1⟩ := hc
  obtain ⟨⟨hb, hη⟩, h0⟩ := hv
  dsimp only at ha hφ hb hη
  rw [frameVolume_torusFrame_eq_haar] at h1 h0
  set N : ℝ := ∫ y, ‖v.2.2 y‖ ^ 2 ∂haar 3
  set k : ℝ := ν ⬝ᵥ (∫ z, c.form z ∂haar 3) + β
  have hsη (s : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (s • v.2.2) :=
    (s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hη
  have hN (s : ℝ) : ∫ y, ‖(c.spinor + s • v.2.2) y‖ ^ 2 ∂haar 3 = 1 + s * s * N := by
    have hc := hφ.continuous
    have hn := hη.continuous
    have i0 : Integrable (fun y => ‖c.spinor y‖ ^ 2) (haar 3) :=
      integrable_of_continuous_torus (by fun_prop)
    have i1 : Integrable (fun y => ⟪c.spinor y, v.2.2 y⟫) (haar 3) :=
      integrable_of_continuous_torus (by fun_prop)
    have i2 : Integrable (fun y => ‖v.2.2 y‖ ^ 2) (haar 3) :=
      integrable_of_continuous_torus (by fun_prop)
    have e (y : FlatTorus 3) : ‖(c.spinor + s • v.2.2) y‖ ^ 2 =
        ‖c.spinor y‖ ^ 2 + 2 * s * ⟪c.spinor y, v.2.2 y⟫ + s * s * ‖v.2.2 y‖ ^ 2 := by
      rw [Pi.add_apply, Pi.smul_apply, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      ring
    simp only [e]
    rw [integral_add (i0.fun_add (i1.const_mul _)) (i2.const_mul _),
      integral_add i0 (i1.const_mul _), integral_const_mul, integral_const_mul, h1, h0, mul_zero,
      add_zero]
  set R : ℝ → ℝ := fun s => turnedRate c.spinor + s * turnedRateDeriv c.spinor v.2.2 +
    s * s * turnedRate v.2.2 + (k + s * (ν ⬝ᵥ (∫ z, v.1 z ∂haar 3))) * (1 + s * s * N)
  have hg (s : ℝ) := blownGradient_cube_eq (ν := ν) (β := β) (c := c.move s v) (hφ.add (hsη s))
    (R := R s) (by
      show turnedRate (c.spinor + s • v.2.2) + (ν ⬝ᵥ (∫ z, (c.form + s • v.1) z ∂haar 3) + β) *
        ∫ y, ‖(c.spinor + s • v.2.2) y‖ ^ 2 ∂haar 3 = R s
      rw [turnedRate_add_smul hφ hη, integral_add_smul ha hb, hN, dotProduct_add, dotProduct_smul]
      simp only [R, k]
      ring)
  have hid := hasDerivAt_id (0 : ℝ)
  have hq (A : ℝ) : HasDerivAt (fun s : ℝ => s * s * A) 0 0 :=
    ((hid.fun_mul hid).mul_const A).congr_deriv (by simp)
  have hR : HasDerivAt R (turnedRateDeriv c.spinor v.2.2 + ν ⬝ᵥ (∫ z, v.1 z ∂haar 3)) 0 := by
    refine ((((hid.mul_const _).const_add _).fun_add (hq _)).fun_add
      (((hid.mul_const _).const_add _).fun_mul ((hq N).const_add 1))).congr_deriv ?_
    simp
  refine Prod.ext (funext fun y => funext fun j => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · simp only [hessian, hg]
    show deriv (fun s => formDrift (c.form + s • v.1) y j) 0 = _
    simp only [formDrift_add_smul ha hb]
    exact (((hid.mul_const _).const_add _).fun_add (hq _)).deriv.trans (by simp)
  · simp only [hessian, hg]
    refine (hR.fun_mul ((hid.mul_const v.2.1).const_add c.radius)).deriv.trans ?_
    simp [R, k]
    ring
  · simp only [hessian, hg]
    have hT (s : ℝ) : turnedDirac (c.move s v).spinor y = turnedDirac c.spinor y +
        s • turnedDirac v.2.2 y := by
      show turnedDirac (c.spinor + s • v.2.2) y = _
      rw [turnedDirac_add hφ (hsη s), turnedDirac_smul hη]
      rfl
    have hm (s : ℝ) : ν ⬝ᵥ (∫ z, (c.move s v).form z ∂haar 3) =
        ν ⬝ᵥ (∫ z, c.form z ∂haar 3) + s * (ν ⬝ᵥ (∫ z, v.1 z ∂haar 3)) := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← dotProduct_add, ← integral_add_smul ha hb]
      rfl
    simp only [hT, hm]
    refine (((hid.smul_const (turnedDirac v.2.2 y)).const_add (turnedDirac c.spinor y)).fun_add
      (((((hid.mul_const _).const_add _).add_const β).fun_sub hR).fun_smul
          ((hid.smul_const (v.2.2 y)).const_add (c.spinor y)))).deriv.trans ?_
    simp [R, k]
    module

end FurtherTheory.TorusCube
