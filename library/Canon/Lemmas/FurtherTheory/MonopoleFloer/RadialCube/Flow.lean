/-
A flow with irreducible critical points on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Hessian

/-!
# A flow with irreducible critical points on the flat three-torus

The flow of `cubePerturbation 0 β` has sixteen critical classes, all of them reducible.  After the
multiple `κ ‖Φ‖² Φ` of the spinor is added, the one-form and the direction of the spinor move as
before, and the radius rests at a positive value, too.

## Main definition

* `RadialCube.radialCube`: the perturbation.

## Main results

* `RadialCube.blownGradient_radialCube`: the vector field on the blow-up.
* `RadialCube.isCriticalPoint_radialCube_iff`: the critical points.
* `RadialCube.hessian_radialCube`: the derivative of the vector field.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherTheory.TorusCube

noncomputable section

namespace FurtherTheory.RadialCube

/-- The perturbation `cubePerturbation 0 β` with the spinor `κ ‖Φ‖² Φ` added. -/
def radialCube (β κ : ℝ) :
    MonopoleFloer.Field (FlatTorus 3) → MonopoleFloer.Field (FlatTorus 3) := fun x =>
  cubePerturbation 0 β x + (0, (κ * ∫ z, ‖x.2 z‖ ^ 2 ∂haar 3) • x.2)

variable {β κ : ℝ} {c : BlownUp (FlatTorus 3)}

/-- The spinor of the vector field is that of the flow without the new term, after the number `β`
is changed with the radius. -/
theorem spinorGradient_radialCube (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) :
    spinorGradient isLocalFrameOn_torus (torusFrame 0) (radialCube β κ) c =
      spinorGradient isLocalFrameOn_torus (torusFrame 0) (cubePerturbation 0
        (β + κ * (c.radius ^ 2 * ∫ z, ‖c.spinor z‖ ^ 2 ∂haar 3))) c := by
  rw [spinorGradient_cube hφ]
  funext y
  set N := ∫ z, ‖c.spinor z‖ ^ 2 ∂haar 3 with hN
  set D := diracOperator isLocalFrameOn_torus (torusFrame 0) c.form c.spinor y with hD
  have h (r : ℝ) : (radialCube β κ (c.form, r • c.spinor)).2 y =
      r • (turnedDirac c.spinor y + β • c.spinor y - D) + (r * r * r * (κ * N)) • c.spinor y := by
    have h1 : ∫ z, ‖(r • c.spinor) z‖ ^ 2 ∂haar 3 = r * r * N := by
      simp only [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]
      ring
    show turnedDirac (r • c.spinor) y + (0 ⬝ᵥ (∫ z, c.form z ∂haar 3) + β) • (r • c.spinor) y -
      diracOperator isLocalFrameOn_torus (torusFrame 0) c.form (r • c.spinor) y +
        (κ * ∫ z, ‖(r • c.spinor) z‖ ^ 2 ∂haar 3) • (r • c.spinor) y = _
    rw [h1, turnedDirac_smul hφ, diracOperator_torus_smul c.form hφ, Pi.smul_apply, Pi.smul_apply,
      zero_dotProduct]
    module
  have hb : blownPerturbation (radialCube β κ) c y =
      turnedDirac c.spinor y + (β + κ * (c.radius ^ 2 * N)) • c.spinor y - D := by
    unfold blownPerturbation
    split_ifs with h0
    · rw [BlownUp.blowDown, h, smul_add, inv_smul_smul₀ h0, smul_smul,
        show c.radius⁻¹ * (c.radius * c.radius * c.radius * (κ * N)) = κ * (c.radius ^ 2 * N) by
          field_simp]
      module
    · have hid := hasDerivAt_id' (0 : ℝ)
      simp only [h]
      refine ((hid.smul_const _).fun_add ((((hid.fun_mul hid).fun_mul hid).mul_const
        (κ * N)).smul_const (c.spinor y))).deriv.trans ?_
      simp [not_ne_iff.1 h0]
  rw [spinorGradient, hb, Pi.add_apply, Pi.smul_apply, zero_dotProduct, zero_add,
    add_sub_cancel]

/-- **The vector field on the blow-up** is that of the flow without the new term, after the number
`β` is changed with the radius. -/
theorem blownGradient_radialCube (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) :
    blownGradient isLocalFrameOn_torus (torusFrame 0) (radialCube β κ) c =
      blownGradient isLocalFrameOn_torus (torusFrame 0) (cubePerturbation 0
        (β + κ * (c.radius ^ 2 * ∫ z, ‖c.spinor z‖ ^ 2 ∂haar 3))) c := by
  have h := spinorGradient_radialCube (β := β) (κ := κ) hφ
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · simp [blownGradient, gradient, radialCube, cubePerturbation]
  · simp only [blownGradient, rate, h]
  · simp only [blownGradient, rate, h]

variable {m : Fin 3 → ℝ} {r s : ℝ} {p : ℍ[ℝ]}

/-- **The vector field at constant data.** -/
theorem blownGradient_radialCube_cubePoint (m : Fin 3 → ℝ) (r : ℝ) (hp : ‖p‖ = 1) :
    blownGradient isLocalFrameOn_torus (torusFrame 0) (radialCube β κ) (cubePoint m r p) =
      (fun _ k => 2 * (m k ^ 2 - 1), (⟪p, unitI * p * unitI⟫ + β + κ * r ^ 2) * r,
        fun _ => unitI * p * unitI - ⟪p, unitI * p * unitI⟫ • p) := by
  have h : ∫ z, ‖(cubePoint m r p).spinor z‖ ^ 2 ∂haar 3 = 1 := by simp [cubePoint, hp]
  rw [blownGradient_radialCube contMDiff_const, h, blownGradient_cubePoint m r hp]
  simp [cubePoint, add_assoc]

/-- **The critical points** are constant. -/
theorem isCriticalPoint_radialCube_iff :
    IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (radialCube β κ) c ↔
      ∃ (m : Fin 3 → ℝ) (r s : ℝ) (p : ℍ[ℝ]), (∀ k, m k ^ 2 = 1) ∧ 0 ≤ r ∧ ‖p‖ = 1 ∧
        unitI * p * unitI = s • p ∧ (s + β + κ * r ^ 2) * r = 0 ∧ c = cubePoint m r p := by
  constructor
  · rintro ⟨⟨⟨ha, hφ⟩, hr, h1⟩, h⟩
    dsimp only at ha hφ
    rw [frameVolume_torusFrame_eq_haar] at h1
    rw [blownGradient_radialCube hφ, blownGradient_cube hφ h1, h1] at h
    obtain ⟨h2, h3⟩ := eq_const_of_formDrift_eq_zero ha (congrArg Prod.fst h)
    obtain ⟨h4, h5⟩ := eq_const_of_turnedDirac hφ (funext fun y =>
      sub_eq_zero.1 (congrFun (congrArg (fun v => v.2.2) h) y))
    have hp : ‖∫ z, c.spinor z ∂haar 3‖ = 1 := by
      rw [h5] at h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa using h1)
    refine ⟨_, c.radius, _, _, h2, hr, hp, h4, ?_, BlownUp.ext h3 rfl h5⟩
    have h6 := congrArg (fun v => v.2.1) h
    simpa [add_assoc] using h6
  · rintro ⟨m, r, s, p, hm, hr, hp, hs, h0, rfl⟩
    refine ⟨isConfiguration_cubePoint hr hp, ?_⟩
    rw [blownGradient_radialCube_cubePoint m r hp, hs, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hp, one_pow, mul_one, h0]
    simp only [hm, sub_self, mul_zero]
    rfl

/-- **The derivative of the vector field** at a configuration in a tangent direction. -/
theorem hessian_radialCube {v : Tangent (FlatTorus 3)}
    (hc : IsConfiguration (torusFrame (d := 3)) c) (hv : IsTangent (torusFrame (d := 3)) c v) :
    hessian isLocalFrameOn_torus (torusFrame 0) (radialCube β κ) c v =
      hessian isLocalFrameOn_torus (torusFrame 0) (cubePerturbation 0 β) c v +
        (0, 3 * κ * c.radius ^ 2 * v.2.1, 0) := by
  rw [hessian_cube hc hv]
  obtain ⟨⟨ha, hφ⟩, -, h1⟩ := hc
  obtain ⟨⟨hb, hη⟩, h0⟩ := hv
  dsimp only at ha hφ hb hη
  rw [frameVolume_torusFrame_eq_haar] at h1 h0
  set N : ℝ := ∫ y, ‖v.2.2 y‖ ^ 2 ∂haar 3
  have hsη (s : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (s • v.2.2) :=
    (s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hη
  have hN (s : ℝ) : ∫ y, ‖(c.move s v).spinor y‖ ^ 2 ∂haar 3 = 1 + s * s * N := by
    have hc := hφ.continuous
    have hn := hη.continuous
    have i0 : Integrable (fun y => ‖c.spinor y‖ ^ 2) (haar 3) :=
      integrable_of_continuous_torus (by fun_prop)
    have i1 : Integrable (fun y => ⟪c.spinor y, v.2.2 y⟫) (haar 3) :=
      integrable_of_continuous_torus (by fun_prop)
    have i2 : Integrable (fun y => ‖v.2.2 y‖ ^ 2) (haar 3) :=
      integrable_of_continuous_torus (by fun_prop)
    have e (y : FlatTorus 3) : ‖(c.move s v).spinor y‖ ^ 2 =
        ‖c.spinor y‖ ^ 2 + 2 * s * ⟪c.spinor y, v.2.2 y⟫ + s * s * ‖v.2.2 y‖ ^ 2 := by
      show ‖c.spinor y + s • v.2.2 y‖ ^ 2 = _
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    simp only [e]
    rw [integral_add (i0.fun_add (i1.const_mul _)) (i2.const_mul _),
      integral_add i0 (i1.const_mul _), integral_const_mul, integral_const_mul, h1, h0, mul_zero,
      add_zero]
  set b : ℝ → ℝ := fun s => β + κ * ((c.radius + s * v.2.1) ^ 2 * (1 + s * s * N)) with hb'
  set R : ℝ → ℝ := fun s => turnedRate c.spinor + s * turnedRateDeriv c.spinor v.2.2 +
    s * s * turnedRate v.2.2 + b s * (1 + s * s * N) with hR'
  have hg (s : ℝ) : blownGradient isLocalFrameOn_torus (torusFrame 0) (radialCube β κ)
      (c.move s v) = (formDrift (c.form + s • v.1), R s * (c.radius + s * v.2.1), fun y =>
        turnedDirac (c.spinor + s • v.2.2) y + (b s - R s) • (c.spinor y + s • v.2.2 y)) := by
    rw [blownGradient_radialCube (hφ.add (hsη s)), hN, blownGradient_cube_eq (R := R s)
      (hφ.add (hsη s))]
    · refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
      rw [zero_dotProduct, zero_add]
      rfl
    · rw [hN, zero_dotProduct, zero_add]
      exact congrArg (· + _) (turnedRate_add_smul hφ hη s)
  have hid := hasDerivAt_id (0 : ℝ)
  have hq (A : ℝ) : HasDerivAt (fun s : ℝ => s * s * A) 0 0 :=
    ((hid.fun_mul hid).mul_const A).congr_deriv (by simp)
  have hr : HasDerivAt (fun s : ℝ => c.radius + s * v.2.1) v.2.1 0 :=
    ((hid.mul_const v.2.1).const_add c.radius).congr_deriv (by simp)
  have hb0 : HasDerivAt b (2 * κ * c.radius * v.2.1) 0 := by
    refine ((((hr.fun_pow 2).fun_mul ((hq N).const_add 1)).const_mul κ).const_add β).congr_deriv ?_
    simp
    ring
  have hR : HasDerivAt R (turnedRateDeriv c.spinor v.2.2 + 2 * κ * c.radius * v.2.1) 0 := by
    refine ((((hid.mul_const _).const_add _).fun_add (hq _)).fun_add
      (hb0.fun_mul ((hq N).const_add 1))).congr_deriv ?_
    simp
  have e0 : b 0 = β + κ * c.radius ^ 2 := by simp [hb']
  have e1 : R 0 = turnedRate c.spinor + β + κ * c.radius ^ 2 := by
    simp [hR', e0]
    ring
  refine Prod.ext (funext fun y => funext fun j => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · simp only [hessian, hg, formDrift_add_smul ha hb]
    exact (((hid.mul_const _).const_add _).fun_add (hq _)).deriv.trans (by simp)
  · simp only [hessian, hg]
    refine (hR.fun_mul hr).deriv.trans ?_
    simp [e1]
    ring
  · simp only [hessian, hg]
    have hT (s : ℝ) : turnedDirac (c.spinor + s • v.2.2) y = turnedDirac c.spinor y +
        s • turnedDirac v.2.2 y := by
      rw [turnedDirac_add hφ (hsη s), turnedDirac_smul hη]
      rfl
    simp only [hT]
    refine (((hid.smul_const (turnedDirac v.2.2 y)).const_add (turnedDirac c.spinor y)).fun_add
      ((hb0.fun_sub hR).fun_smul ((hid.smul_const (v.2.2 y)).const_add (c.spinor y)))).deriv.trans
        ?_
    simp [e0, e1]
    module

end FurtherTheory.RadialCube
