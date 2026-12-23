/-
The quaternion of a turn about a direction followed by the turn back about the first axis.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TwistQuaternion

/-!
# The screw of a direction

For a unit vector `u` and a real number `a` the screw is the product of the quaternions of the
rotations by the angle `2 a` about `u` and about the first coordinate vector. As `a` grows by `π`
it runs through a loop. It changes the phase at the direction `u` by a factor of angle `2 a` and
keeps the phase at the opposite direction.

## Main results

* `FurtherProofs.KuperbergFramed.screw`: the quaternion.
* `FurtherProofs.KuperbergFramed.phase_screw`, `FurtherProofs.KuperbergFramed.phase_screw_neg`:
  its phases.
* `FurtherProofs.KuperbergFramed.screw_negative_iff`: it is real and negative when `u` is the
  first coordinate vector and `a` is an odd multiple of `π / 2`.
* `FurtherProofs.KuperbergFramed.det_fderiv_screw`: the derivative there.
-/

open Set Filter Module Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The product of the rotations about the direction `u` and about the first axis. -/
def screw (a : ℝ) (u : VecThree) : ℍ[ℝ] :=
  ((Real.cos a : ℍ[ℝ]) + imag (Real.sin a • u)) *
    ((Real.cos a : ℍ[ℝ]) + imag (Real.sin a • EuclideanSpace.single 0 1))

/-- The real part of the screw. -/
theorem re_screw (a : ℝ) (u : VecThree) :
    (screw a u).re = Real.cos a ^ 2 - Real.sin a ^ 2 * u 0 := by
  simp [screw]
  ring

/-- The imaginary part of the screw. -/
theorem vec_screw (a : ℝ) (u : VecThree) :
    vec (screw a u) = !₂[Real.cos a * Real.sin a * (1 + u 0),
      Real.cos a * Real.sin a * u 1 + Real.sin a ^ 2 * u 2,
      Real.cos a * Real.sin a * u 2 - Real.sin a ^ 2 * u 1] := by
  ext i
  fin_cases i <;> simp [screw, vec_apply] <;> ring

/-- Screws with smooth angle and direction are smooth. -/
theorem contDiffOn_screw {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a : X → ℝ}
    {u : X → VecThree} {U : Set X} (ha : ContDiffOn ℝ ∞ a U) (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (fun x => screw (a x) (u x)) U :=
  ((contDiff_coe.comp_contDiffOn ha.cos).add (contDiff_imag.comp_contDiffOn (ha.sin.smul hu))).mul
    ((contDiff_coe.comp_contDiffOn ha.cos).add
      (contDiff_imag.comp_contDiffOn (ha.sin.smul contDiffOn_const)))

/-- Screws with continuous angle and direction are continuous. -/
theorem continuous_screw {X : Type*} [TopologicalSpace X] {a : X → ℝ} {u : X → VecThree}
    (ha : Continuous a) (hu : Continuous u) : Continuous fun x => screw (a x) (u x) := by
  have h1 := contDiff_coe.continuous
  have h2 := contDiff_imag.continuous
  have hc := Real.continuous_cos.comp ha
  have hs := Real.continuous_sin.comp ha
  exact ((h1.comp hc).add (h2.comp (hs.smul hu))).mul
    ((h1.comp hc).add (h2.comp (hs.smul continuous_const)))

/-- The screw about a unit vector is a unit. -/
theorem normSq_screw {u : VecThree} (hu : ‖u‖ = 1) (a : ℝ) : Quaternion.normSq (screw a u) = 1 := by
  have h := norm_sq_three u
  rw [hu] at h
  rw [screw, map_mul, Quaternion.normSq_def', Quaternion.normSq_def']
  simp
  linear_combination Real.sin_sq_add_cos_sq a - Real.sin a ^ 2 * h

/-- The screw about the opposite of the first coordinate vector is one. -/
theorem screw_neg_single (a : ℝ) : screw a (-EuclideanSpace.single 0 1) = 1 := by
  ext <;> simp [screw]
  · linear_combination Real.sin_sq_add_cos_sq a
  · ring

/-- At the multiples of `π` the screw is one. -/
theorem screw_of_sin_eq_zero {a : ℝ} (ha : Real.sin a = 0) (u : VecThree) : screw a u = 1 := by
  have h := Real.sin_sq_add_cos_sq a
  rw [ha] at h
  ext <;> simp [screw, ha]
  linear_combination h

/-- **The phase of the screw at its direction.** -/
theorem phase_screw {u : VecThree} (hu : ‖u‖ = 1) (a : ℝ) :
    phase (screw a u) u = (1 + u 0) * Complex.exp (2 * a * Complex.I) := by
  have h := norm_sq_three u
  rw [hu] at h
  apply Complex.ext
  · simp [phase, screw, Complex.exp_re, Real.cos_two_mul]
    linear_combination Real.sin a ^ 2 * h - (1 + u 0) * Real.sin_sq_add_cos_sq a
  · simp [phase, screw, Complex.exp_im, Real.sin_two_mul]
    linear_combination -(Real.cos a * Real.sin a) * h

/-- **The phase of the screw at the opposite direction** does not change. -/
theorem phase_screw_neg {u : VecThree} (hu : ‖u‖ = 1) (a : ℝ) :
    phase (screw a u) (-u) = 1 - u 0 := by
  have h := norm_sq_three u
  rw [hu] at h
  apply Complex.ext
  · simp [phase, screw]
    linear_combination (1 - u 0) * Real.sin_sq_add_cos_sq a - Real.sin a ^ 2 * h
  · simp [phase, screw]
    linear_combination Real.cos a * Real.sin a * h

/-- **The screw is real and negative** when its direction is the first coordinate vector and the
angle is a right one. -/
theorem screw_negative_iff {u : VecThree} (hu : ‖u‖ = 1) (a : ℝ) :
    vec (screw a u) = 0 ∧ (screw a u).re < 0 ↔ Real.cos a = 0 ∧ u = EuclideanSpace.single 0 1 := by
  have h := norm_sq_three u
  have h1 := Real.sin_sq_add_cos_sq a
  rw [hu] at h
  rw [re_screw, vec_screw]
  constructor
  · rintro ⟨hv, hr⟩
    have h2 : Real.cos a * Real.sin a * (1 + u 0) = 0 := congrFun (congrArg WithLp.ofLp hv) 0
    have h3 : Real.cos a * Real.sin a * u 1 + Real.sin a ^ 2 * u 2 = 0 :=
      congrFun (congrArg WithLp.ofLp hv) 1
    have h4 : Real.cos a * Real.sin a * u 2 - Real.sin a ^ 2 * u 1 = 0 :=
      congrFun (congrArg WithLp.ofLp hv) 2
    have hs : Real.sin a ≠ 0 := fun hs => by
      rw [hs] at hr
      nlinarith [sq_nonneg (Real.cos a)]
    have hu0 : 0 < u 0 := by
      by_contra hc
      nlinarith [sq_nonneg (Real.cos a), sq_nonneg (Real.sin a)]
    have hc : Real.cos a = 0 := by
      rcases mul_eq_zero.1 h2 with h5 | h5
      · exact (mul_eq_zero.1 h5).resolve_right hs
      · linarith
    have hs2 : Real.sin a ^ 2 = 1 := by rw [← h1, hc]; ring
    rw [hc, hs2] at h3 h4
    have h5 : u 2 = 0 := by linarith
    have h6 : u 1 = 0 := by linarith
    rw [h5, h6] at h
    refine ⟨hc, ?_⟩
    ext i
    fin_cases i
    · show u 0 = _
      simp
      nlinarith
    · simpa using h6
    · simpa using h5
  · rintro ⟨hc, rfl⟩
    rw [hc] at h1 ⊢
    refine ⟨by ext i; fin_cases i <;> simp, ?_⟩
    simp
    nlinarith

/-- The linear part of the screw near a negative value. -/
def screwSlope : VecThree →L[ℝ] VecThree :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[-2 * v 0, v 2, -v 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp; ring }

/-- Its value. -/
theorem screwSlope_apply (v : VecThree) : screwSlope v = !₂[-2 * v 0, v 2, -v 1] := rfl

/-- Its determinant. -/
theorem det_screwSlope : screwSlope.det = -2 := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, screwSlope_apply]

variable {a : VecThree → ℝ} {u : VecThree → VecThree} {x : VecThree}

/-- The angle of a screw and the last two coordinates of its direction. -/
def screwMap (a : VecThree → ℝ) (u : VecThree → VecThree) (x : VecThree) : VecThree :=
  !₂[a x, u x 1, u x 2]

/-- **The derivative of the screw near a negative value.** -/
theorem det_fderiv_screw (ha : DifferentiableAt ℝ a x) (hu : DifferentiableAt ℝ u x)
    (hc : Real.cos (a x) = 0) (hux : u x = EuclideanSpace.single 0 1) :
    (fderiv ℝ (fun z => vec (screw (a z) (u z))) x).det =
      -2 * (fderiv ℝ (screwMap a u) x).det := by
  have hs : Real.sin (a x) ^ 2 = 1 := by
    rw [← Real.sin_sq_add_cos_sq (a x), hc]
    ring
  have hui : ∀ i, HasFDerivAt (fun z => u z i) ((EuclideanSpace.proj i).comp (fderiv ℝ u x)) x :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu.hasFDerivAt
  have hP : DifferentiableAt ℝ (screwMap a u) x := differentiableAt_euclidean.2 fun i => by
    fin_cases i
    exacts [ha, (hui 1).differentiableAt, (hui 2).differentiableAt]
  have hPi : ∀ i, HasFDerivAt (fun z => screwMap a u z i)
      ((EuclideanSpace.proj i).comp (fderiv ℝ (screwMap a u) x)) x :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hP.hasFDerivAt
  have h0 : fderiv ℝ a x = (EuclideanSpace.proj 0).comp (fderiv ℝ (screwMap a u) x) :=
    (hPi 0).fderiv
  have h1 := (hui 1).unique (hPi 1)
  have h2 := (hui 2).unique (hPi 2)
  have hsin := ha.hasFDerivAt.sin
  have hcos := ha.hasFDerivAt.cos
  have hD : HasFDerivAt (fun z => vec (screw (a z) (u z)))
      (screwSlope.comp (fderiv ℝ (screwMap a u) x)) x := by
    simp only [vec_screw]
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine ((hcos.mul hsin).mul ((hui 0).const_add 1)).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      have h3 := DFunLike.congr_fun h0 v
      simp [hc, hux, screwSlope_apply] at h3 ⊢
      rw [← h3]
      linear_combination 2 * fderiv ℝ a x v * hs
    · refine (((hcos.mul hsin).mul (hui 1)).add ((hsin.pow 2).mul (hui 2))).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      have h3 := DFunLike.congr_fun h2 v
      simp [hc, hux, screwSlope_apply] at h3 ⊢
      rw [hs, one_mul, h3]
    · refine (((hcos.mul hsin).mul (hui 2)).sub ((hsin.pow 2).mul (hui 1))).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      have h3 := DFunLike.congr_fun h1 v
      simp [hc, hux, screwSlope_apply] at h3 ⊢
      rw [hs, one_mul, h3]
  rw [hD.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact congrArg (· * _) det_screwSlope

end FurtherProofs.KuperbergFramed

end
