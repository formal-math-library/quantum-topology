/-
The critical points of the perturbation with sixteen critical classes on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Flow

/-!
# The sixteen critical classes

The critical points are the unit vectors in the two eigenspaces of `p ↦ i p i` over the eight forms
with components one and minus one.

## Main definitions

* `TorusCube.cubePoint m r p`: the point with constant data.
* `TorusCube.HasRates ν β`: no critical point has the rate zero.

## Main results

* `TorusCube.blownGradient_cubePoint`: the vector field at constant data.
* `TorusCube.isCriticalPoint_cube_iff`: the critical points.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

/-- The point with the constant one-form `m`, the radius `r` and the constant spinor `p`. -/
def cubePoint (m : Fin 3 → ℝ) (r : ℝ) (p : ℍ[ℝ]) : BlownUp (FlatTorus 3) :=
  ⟨fun _ => m, r, fun _ => p⟩

/-- No critical point has the rate zero. -/
def HasRates (ν : Fin 3 → ℝ) (β : ℝ) : Prop :=
  ∀ (m : Fin 3 → ℝ) (s : ℝ), (∀ k, m k ^ 2 = 1) → s ^ 2 = 1 → s + ν ⬝ᵥ m + β ≠ 0

section Form

variable {b : FlatTorus 3 → Fin 3 → ℝ} (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
include hb

/-- The curl of a smooth form is smooth. -/
theorem contMDiff_starCurvature_torus : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (starCurvature isLocalFrameOn_torus (torusFrame 0) b) := by
  refine contMDiff_pi_space.2 fun k => ?_
  have h (i j : Fin 3) := contMDiff_frameDeriv_torusFrame (contMDiff_pi_space.1 hb j) i
  exact ((h _ _).sub (h _ _)).congr fun y => starCurvature_torus b y k

/-- The curl has mean zero. -/
theorem integral_starCurvature_torus :
    ∫ y, starCurvature isLocalFrameOn_torus (torusFrame 0) b y ∂haar 3 = 0 := by
  funext k
  have h (i : Fin 3) := contMDiff_pi_space.1 hb i
  have i1 (i j : Fin 3) : Integrable (frameDeriv torusFrame i fun y => b y j) (haar 3) :=
    integrable_of_continuous_torus (contMDiff_frameDeriv_torusFrame (h j) i).continuous
  rw [eval_integral fun k => integrable_of_continuous_torus
    (contMDiff_pi_space.1 (contMDiff_starCurvature_torus hb) k).continuous]
  simp only [starCurvature_torus]
  rw [integral_sub (i1 _ _) (i1 _ _), integral_frameDeriv_eq_zero (h _),
    integral_frameDeriv_eq_zero (h _), sub_zero]
  rfl

/-- The curl does not see constants. -/
theorem starCurvature_torus_sub_const (c : Fin 3 → ℝ) :
    starCurvature isLocalFrameOn_torus (torusFrame 0) (fun y => b y - c) =
      starCurvature isLocalFrameOn_torus (torusFrame 0) b := by
  funext y k
  have h (i j : Fin 3) : frameDeriv torusFrame i (fun z => (b z - c) j) y =
      frameDeriv torusFrame i (fun z => b z j) y := by
    simp only [Pi.sub_apply, sub_eq_add_neg]
    rw [frameDeriv_fun_add _ _ ((contMDiff_pi_space.1 hb j).mdifferentiableAt (by simp))
      mdifferentiableAt_const, frameDeriv_fun_const, add_zero]
  simp only [starCurvature_torus, h]

/-- The mean of the drift. -/
theorem integral_formDrift : ∫ y, formDrift b y ∂haar 3 =
    fun k => 2 * ((∫ y, b y ∂haar 3) k ^ 2 - 1) := by
  have i1 := integrable_of_continuous_torus (contMDiff_starCurvature_torus hb).continuous
  have i2 := integrable_of_continuous_torus hb.continuous
  have i3 : Integrable (fun y => b y - ∫ z, b z ∂haar 3) (haar 3) := i2.sub (integrable_const _)
  unfold formDrift
  rw [integral_add (i1.fun_add i3) (integrable_const _), integral_add i1 i3,
    integral_starCurvature_torus hb, integral_sub i2 (integrable_const _)]
  simp

/-- **The zeros of the form part** are the constant forms with components one and minus one. -/
theorem eq_const_of_formDrift_eq_zero (h : formDrift b = 0) :
    (∀ k, (∫ y, b y ∂haar 3) k ^ 2 = 1) ∧ b = fun _ => ∫ y, b y ∂haar 3 := by
  set m := ∫ y, b y ∂haar 3 with hm
  have h1 (k : Fin 3) : 2 * (m k ^ 2 - 1) = 0 := by
    have h3 := congrFun (integral_formDrift hb) k
    rw [h] at h3
    simpa using h3.symm
  refine ⟨fun k => by linarith [h1 k], funext fun y => ?_⟩
  have h4 := eq_zero_of_starCurvature_eq_neg (b := fun y => b y - m) (hb.sub contMDiff_const) ?_ ?_
  · exact sub_eq_zero.1 (congrFun h4 y)
  · rw [integral_sub (integrable_of_continuous_torus hb.continuous) (integrable_const _), ← hm]
    simp
  · rw [starCurvature_torus_sub_const hb]
    funext y
    have h5 := congrFun h y
    rw [formDrift, ← hm, funext h1] at h5
    rw [Pi.neg_apply, eq_neg_iff_add_eq_zero]
    exact (add_zero _).symm.trans h5

end Form

/-- **No spinor of mean zero** is an eigenvector of the Dirac operator plus multiplication by
`i`. -/
theorem eq_zero_of_flatDirac_add_mul {F : FlatTorus 3 → ℍ[ℝ]}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ F) {s : ℝ}
    (h : ∀ y, flatDirac F y + F y * unitI - s • F y = 0) (y : FlatTorus 3) : F y = 0 := by
  have h3 (y : FlatTorus 3) : ⟪F y * unitI, F y⟫ = 0 := by
    have h4 := inner_mul_unitI (F y) (F y)
    rw [real_inner_comm] at h4
    exact self_eq_neg.1 h4
  have h2 (y : FlatTorus 3) : ‖F y * unitI‖ ^ 2 = -⟪F y * unitI, flatDirac F y⟫ := by
    have h5 := congrArg (fun z => ⟪F y * unitI, z⟫) (h y)
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, h3, mul_zero, sub_zero,
      inner_zero_right, real_inner_self_eq_norm_sq] at h5
    linarith
  have h4 : ∫ y, ‖F y * unitI‖ ^ 2 ∂haar 3 = 0 := by
    simp only [h2]
    rw [integral_neg, integral_inner_mul_unitI_flatDirac hF, neg_zero]
  have h5 := eq_zero_of_integral_eq_zero
    ((hF.continuous.mul continuous_const).norm.pow 2) (fun y => sq_nonneg _) h4 y
  have h6 : F y * unitI = 0 := by simpa using h5
  simpa [mul_assoc, unitI_mul_unitI] using congrArg (· * unitI) h6

section Spinor

variable {φ : FlatTorus 3 → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
include hφ

/-- The spinor without its mean has mean zero. -/
theorem integral_sub_mean : ∫ y, φ y - ∫ z, φ z ∂haar 3 ∂haar 3 = 0 := by
  rw [integral_sub (integrable_of_continuous_torus hφ.continuous) (integrable_const _)]
  simp

/-- The Dirac operator does not see constants. -/
theorem flatDirac_sub_const (p : ℍ[ℝ]) : flatDirac (fun y => φ y - p) = flatDirac φ := by
  funext y
  have h (i : Fin 3) :
      frameDeriv torusFrame i (fun z => φ z - p) y = frameDeriv torusFrame i φ y := by
    simp only [sub_eq_add_neg]
    rw [frameDeriv_fun_add _ _ (hφ.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      frameDeriv_fun_const, add_zero]
  simp only [flatDirac, h]

/-- The mean of the image. -/
theorem integral_turnedDirac :
    ∫ y, turnedDirac φ y ∂haar 3 = unitI * (∫ z, φ z ∂haar 3) * unitI := by
  have i1 := integrable_of_continuous_torus (contMDiff_flatDirac hφ).continuous
  have hc := hφ.continuous
  have i2 : Integrable (fun y => (φ y - ∫ z, φ z ∂haar 3) * unitI) (haar 3) :=
    integrable_of_continuous_torus (by fun_prop)
  unfold turnedDirac
  rw [integral_add (i1.fun_add i2) (integrable_const _), integral_add i1 i2, integral_flatDirac hφ]
  have h := ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip unitI).integral_comp_comm
    (integrable_of_continuous_torus (f := fun y => φ y - ∫ z, φ z ∂haar 3) (by fun_prop))
  rw [integral_sub_mean hφ, map_zero] at h
  rw [show ∫ y, (φ y - ∫ z, φ z ∂haar 3) * unitI ∂haar 3 = 0 from h]
  simp

/-- **The eigenspinors are constant.** -/
theorem eq_const_of_turnedDirac {s : ℝ} (h : turnedDirac φ = s • φ) :
    unitI * (∫ z, φ z ∂haar 3) * unitI = s • ∫ z, φ z ∂haar 3 ∧ φ = fun _ => ∫ z, φ z ∂haar 3 := by
  set p := ∫ z, φ z ∂haar 3 with hp
  have h1 : unitI * p * unitI = s • p := by
    rw [hp, ← integral_turnedDirac hφ, h, ← integral_smul]
    rfl
  set F : FlatTorus 3 → ℍ[ℝ] := fun y => φ y - p
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ F := hφ.sub contMDiff_const
  refine ⟨h1, funext fun y =>
    sub_eq_zero.1 (eq_zero_of_flatDirac_add_mul hF (s := s) (fun y => ?_) y)⟩
  have h4 := congrFun h y
  rw [turnedDirac, ← hp, h1, ← flatDirac_sub_const hφ p, Pi.smul_apply] at h4
  rw [show s • F y = s • φ y - s • p from smul_sub _ _ _, ← h4]
  abel

end Spinor

variable {ν m : Fin 3 → ℝ} {β s : ℝ} {p : ℍ[ℝ]}

/-- The eigenvalues of the operator on constant spinors are one and minus one. -/
theorem sq_eq_one_of_unitI (hp : p ≠ 0) (h : unitI * p * unitI = s • p) : s ^ 2 = 1 := by
  have h1 : unitI * (unitI * p * unitI) * unitI = p := by
    rw [show unitI * (unitI * p * unitI) * unitI = unitI * unitI * p * (unitI * unitI) by
      simp only [mul_assoc], unitI_mul_unitI]
    simp
  rw [h, mul_smul_comm, smul_mul_assoc, h, smul_smul, ← sq] at h1
  exact smul_left_injective ℝ hp (h1.trans (one_smul ℝ p).symm)

/-- The operator on constant spinors. -/
theorem turnedDirac_const (p : ℍ[ℝ]) : turnedDirac (fun _ => p) = fun _ => unitI * p * unitI := by
  funext y
  simp [turnedDirac, flatDirac, frameDeriv_fun_const]

/-- The rate of a constant spinor. -/
theorem turnedRate_const (p : ℍ[ℝ]) : turnedRate (fun _ => p) = ⟪p, unitI * p * unitI⟫ := by
  simp [turnedRate, turnedDirac_const]

/-- The drift of a constant form. -/
theorem formDrift_const (m : Fin 3 → ℝ) :
    formDrift (fun _ => m) = fun _ k => 2 * (m k ^ 2 - 1) := by
  funext y k
  simp [formDrift, starCurvature_torus, frameDeriv_fun_const]

/-- Constant data give a configuration. -/
theorem isConfiguration_cubePoint {r : ℝ} (hr : 0 ≤ r) (hp : ‖p‖ = 1) :
    IsConfiguration (torusFrame (d := 3)) (cubePoint m r p) := by
  refine ⟨⟨contMDiff_const, contMDiff_const⟩, hr, ?_⟩
  simp [cubePoint, hp, frameVolume_torusFrame_eq_haar]

/-- **The vector field at constant data.** -/
theorem blownGradient_cubePoint (m : Fin 3 → ℝ) (r : ℝ) (hp : ‖p‖ = 1) :
    blownGradient isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) (cubePoint m r p) =
      (fun _ k => 2 * (m k ^ 2 - 1), (⟪p, unitI * p * unitI⟫ + ν ⬝ᵥ m + β) * r,
        fun _ => unitI * p * unitI - ⟪p, unitI * p * unitI⟫ • p) := by
  rw [blownGradient_cube (c := cubePoint m r p) contMDiff_const (by simp [cubePoint, hp])]
  refine Prod.ext (formDrift_const m) (Prod.ext ?_ (funext fun y => ?_))
  · show (turnedRate (fun _ => p) + ν ⬝ᵥ (∫ _, m ∂haar 3) + β) * r = _
    rw [turnedRate_const]
    simp
  · show turnedDirac (fun _ => p) y - turnedRate (fun _ => p) • p = _
    rw [turnedRate_const, turnedDirac_const]

/-- **The critical points** are the unit vectors in the eigenspaces over the constant forms with
components one and minus one. -/
theorem isCriticalPoint_cube_iff (h0 : HasRates ν β) {c : BlownUp (FlatTorus 3)} :
    IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) c ↔
      ∃ (m : Fin 3 → ℝ) (s : ℝ) (p : ℍ[ℝ]), (∀ k, m k ^ 2 = 1) ∧ ‖p‖ = 1 ∧
        unitI * p * unitI = s • p ∧ c = cubePoint m 0 p := by
  constructor
  · rintro ⟨⟨⟨ha, hφ⟩, -, h1⟩, h⟩
    dsimp only at ha hφ
    rw [frameVolume_torusFrame_eq_haar] at h1
    rw [blownGradient_cube hφ h1] at h
    obtain ⟨h2, h3⟩ := eq_const_of_formDrift_eq_zero ha (congrArg Prod.fst h)
    obtain ⟨h4, h5⟩ := eq_const_of_turnedDirac hφ (funext fun y =>
      sub_eq_zero.1 (congrFun (congrArg (fun v => v.2.2) h) y))
    have hp : ‖∫ z, c.spinor z ∂haar 3‖ = 1 := by
      rw [h5] at h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa using h1)
    refine ⟨_, _, _, h2, hp, h4, BlownUp.ext h3 ?_ h5⟩
    have h6 : (turnedRate c.spinor + ν ⬝ᵥ (∫ z, c.form z ∂haar 3) + β) * c.radius = 0 :=
      congrArg (fun v => v.2.1) h
    refine (mul_eq_zero.1 h6).resolve_left (h0 _ _ h2 (sq_eq_one_of_unitI ?_ h4))
    exact norm_ne_zero_iff.1 (hp ▸ one_ne_zero)
  · rintro ⟨m, s, p, hm, hp, hs, rfl⟩
    refine ⟨isConfiguration_cubePoint le_rfl hp, ?_⟩
    rw [blownGradient_cubePoint m 0 hp, hs, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    simp only [hm, sub_self, mul_zero, one_pow, mul_one]
    rfl

/-- Parameters for which the rates do not depend on the form. -/
theorem hasRates_half : HasRates 0 (1 / 2) := fun m s _ hs h => by
  rw [zero_dotProduct] at h
  nlinarith

/-- Parameters for which the rate grows along an edge. -/
theorem hasRates_single : HasRates (Pi.single 0 2) 0 := fun m s hm hs h => by
  rw [single_dotProduct] at h
  rw [show s = -(2 * m 0) by linarith] at hs
  linarith [hm 0]

/-- Constant data over the vertices of the cube have critical classes. -/
theorem exists_class (h0 : HasRates ν β) {m : Fin 3 → ℝ} (hm : ∀ k, m k ^ 2 = 1) {s : ℝ} {p : ℍ[ℝ]}
    (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p) :
    ∃ a : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β),
      a.IsRepresentedBy _ _ _ (cubePoint m 0 p) :=
  ⟨Quot.mk _ ⟨_, (isCriticalPoint_cube_iff h0).2 ⟨m, s, p, hm, hp, hs, rfl⟩⟩, _, rfl⟩

end FurtherTheory.TorusCube
