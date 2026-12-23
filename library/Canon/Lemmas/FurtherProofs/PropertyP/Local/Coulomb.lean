/-
Gauge fixing for connection forms with values in the quaternions on balls of Euclidean four-space.
-/
import Canon.Lemmas.Gauge.QuaternionMatrixInverse
import Canon.Lemmas.Gauge.Uhlenbeck.BallExtension
import Canon.Lemmas.Gauge.Uhlenbeck.Continuity
import Canon.Lemmas.Gauge.Uhlenbeck.Groups
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Forms

/-!
# Coulomb gauge on balls

A one-form on a ball of Euclidean four-space with imaginary values and small curvature is carried
by a function with values in the unit quaternions to a form without divergence, whose first
derivatives are bounded by the curvature.  The constants do not depend on the radius.

## Main results

* `FurtherProofs.PropertyP.Local.exists_coulomb_gauge`
-/

open MeasureTheory Metric Set Matrix Gauge Gauge.Uhlenbeck Quaternion
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace FurtherProofs.PropertyP.Local

/-- The matrix of a quaternion has the norm of the quaternion. -/
theorem norm_toMatrix (q : ℍ[ℝ]) : ‖toMatrix q‖ = ‖q‖ := by
  have h : ‖toMatrix q‖ * ‖toMatrix q‖ = ‖q‖ * ‖q‖ := by
    rw [← CStarRing.norm_star_mul_self, ← toMatrix_star, ← map_mul, Quaternion.star_mul_self,
      ← Quaternion.normSq_eq_norm_mul_self]
    have h1 : toMatrix ((normSq q : ℝ) : ℍ[ℝ]) =
        (normSq q : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact toMatrix.commutes _
    rw [h1, norm_smul, norm_one, mul_one, Real.norm_of_nonneg Quaternion.normSq_nonneg]
  exact (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).1 h

/-- The affine map from coordinates on the unit ball to a ball. -/
def ballMap (c : EuclideanSpace ℝ (Fin 4)) (R : ℝ) (y : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  c + R • WithLp.toLp 2 y

variable {c : EuclideanSpace ℝ (Fin 4)} {R : ℝ}

theorem norm_ballMap_sub (y : Fin 4 → ℝ) : ‖ballMap c R y - c‖ ^ 2 = R ^ 2 * sqSum y := by
  simp [ballMap, norm_smul, mul_pow, EuclideanSpace.norm_sq_eq, sqSum]

theorem ballMap_mem_ball (hR : 0 < R) {y : Fin 4 → ℝ} :
    ballMap c R y ∈ ball c R ↔ sqSum y < 1 := by
  rw [mem_ball_iff_norm, ← sq_lt_sq₀ (norm_nonneg _) hR.le, norm_ballMap_sub]
  constructor <;> intro h
  · nlinarith [sq_nonneg R, sq_pos_of_pos hR]
  · nlinarith [sq_nonneg R, sq_pos_of_pos hR]

theorem ballMap_mem_closedBall (hR : 0 < R) {y : Fin 4 → ℝ} :
    ballMap c R y ∈ closedBall c R ↔ y ∈ unitBall := by
  rw [mem_closedBall_iff_norm, ← sq_le_sq₀ (norm_nonneg _) hR.le, norm_ballMap_sub]
  show _ ↔ sqSum y ≤ 1
  constructor <;> intro h
  · nlinarith [sq_nonneg R, sq_pos_of_pos hR]
  · nlinarith [sq_nonneg R, sq_pos_of_pos hR]

theorem hasFDerivAt_ballMap (c : EuclideanSpace ℝ (Fin 4)) (R : ℝ) (y : Fin 4 → ℝ) :
    HasFDerivAt (ballMap c R)
      (R • ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm : (Fin 4 → ℝ) →L[ℝ] _)) y :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.hasFDerivAt.const_smul R).const_add c

theorem contDiff_ballMap : ContDiff ℝ ∞ (ballMap c R) :=
  contDiff_const.add
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.contDiff.const_smul R)

/-- The partial derivatives in coordinates on the unit ball. -/
theorem pd_comp_ballMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : EuclideanSpace ℝ (Fin 4) → W} {y : Fin 4 → ℝ} (hg : DifferentiableAt ℝ g (ballMap c R y))
    (i : Fin 4) : pd i (fun y => g (ballMap c R y)) y =
      R • fderiv ℝ g (ballMap c R y) (EuclideanSpace.single i 1) := by
  have h : HasFDerivAt (fun y => g (ballMap c R y)) _ y :=
    hg.hasFDerivAt.comp y (hasFDerivAt_ballMap c R y)
  rw [pd, h.fderiv]
  simp

/-- The partial derivatives of the matrices of the components of a form. -/
theorem pd_eq_toMatrix {a : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
    {b : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ} {y : Fin 4 → ℝ} {j : Fin 4}
    (ha : DifferentiableAt ℝ a (ballMap c R y))
    (hb : b =ᶠ[nhds y] fun z => toMatrix (R • a (ballMap c R z) (EuclideanSpace.single j 1)))
    (i : Fin 4) : pd i b y = toMatrix (R ^ 2 •
      fderiv ℝ a (ballMap c R y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  have h1 : HasFDerivAt (fun x => toMatrixCLM (R • a x (EuclideanSpace.single j 1))) _
      (ballMap c R y) := toMatrixCLM.hasFDerivAt.comp _
        ((ha.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).const_smul R)
  rw [pd, hb.fderiv_eq]
  refine (pd_comp_ballMap h1.differentiableAt i).trans ?_
  rw [h1.fderiv, pow_two, mul_smul, map_smul]
  congr 1
  simp
  rfl

/-- The sphere is null. -/
theorem setIntegral_unitBall_eq (f : (Fin 4 → ℝ) → ℝ) :
    ∫ y in unitBall, f y = ∫ y in {y | sqSum y < 1}, f y := by
  have h1 : ∀ y : Fin 4 → ℝ, ‖WithLp.toLp 2 y‖ ^ 2 = sqSum y := fun y => by
    simp [EuclideanSpace.norm_sq_eq, sqSum]
  refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · refine measure_mono_null (fun y hy => ?_) ((PiLp.volume_preserving_toLp
      (Fin 4)).quasiMeasurePreserving.preimage_null
        (Measure.addHaar_sphere_of_ne_zero volume (0 : EuclideanSpace ℝ (Fin 4)) one_ne_zero))
    rw [mem_preimage, mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, h1,
      one_pow]
    exact le_antisymm hy.1 (not_lt.1 hy.2)
  · rw [sdiff_eq_empty.2 (show {y | sqSum y < 1} ⊆ unitBall from
      fun y hy => le_of_lt (show sqSum y < 1 from hy)), measure_empty]

/-- Integrals over a ball in coordinates on the unit ball. -/
theorem setIntegral_comp_ballMap (hR : 0 < R) (g : EuclideanSpace ℝ (Fin 4) → ℝ) :
    ∫ y in {y | sqSum y < 1}, g (ballMap c R y) = (R ^ 4)⁻¹ * ∫ x in ball c R, g x := by
  have h1 : MeasurableSet {y : Fin 4 → ℝ | sqSum y < 1} :=
    measurableSet_lt contDiff_sqSum.continuous.measurable measurable_const
  rw [← integral_indicator h1, ← integral_indicator measurableSet_ball]
  have h2 : ({y : Fin 4 → ℝ | sqSum y < 1}.indicator fun y => g (ballMap c R y)) =
      fun y => (ball c R).indicator g (c + R • WithLp.toLp 2 y) := by
    ext y
    simp only [← ballMap_mem_ball (c := c) hR]
    rfl
  rw [h2, (PiLp.volume_preserving_toLp (Fin 4)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding
      fun z => (ball c R).indicator g (c + R • z),
    Measure.integral_comp_smul volume (fun z => (ball c R).indicator g (c + z)) R,
    integral_add_left_eq_self, finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_nonneg (by positivity)]

/-- **Coulomb gauge on balls.**  A form with small curvature on a ball is carried to a form without
divergence whose first derivatives are bounded by the curvature. -/
theorem exists_coulomb_gauge : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
      (c : EuclideanSpace ℝ (Fin 4)) (R : ℝ), 0 < R → ContDiffOn ℝ ∞ A (closedBall c R) →
      (∀ x ∈ closedBall c R, ∀ v, (A x v).re = 0) →
      ∫ x in ball c R, ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)‖ ^ 2 ≤ ε →
      ∃ u : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ], ContDiff ℝ ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
        (∀ x ∈ ball c R, ∑ i, fderiv ℝ (gaugeForm u A) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) = 0) ∧
        ∫ x in ball c R, ((R ^ 2)⁻¹ * ∑ i, ‖gaugeForm u A x (EuclideanSpace.single i 1)‖ ^ 2 +
            ∑ i, ∑ j, ‖fderiv ℝ (gaugeForm u A) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)‖ ^ 2) ≤
          C * ∫ x in ball c R, ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)‖ ^ 2 := by
  obtain ⟨η, C, hη, hC, h⟩ := hasCoulombGauge (gaugeGroup_specialUnitaryGroup (Fin 2))
  refine ⟨η / 2, C, by positivity, hC, fun A c R hR hA hre hsmall => ?_⟩
  set 𝔤 := Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ))
  have hf : ∀ i, ContDiffOn ℝ ∞
      (fun y => toMatrixCLM (R • A (ballMap c R y) (EuclideanSpace.single i 1))) unitBall :=
    fun i => toMatrixCLM.contDiff.comp_contDiffOn (((hA.comp contDiff_ballMap.contDiffOn
      fun y hy => (ballMap_mem_closedBall hR).2 hy).clm_apply contDiffOn_const).const_smul R)
  have hf𝔤 : ∀ i, ∀ y ∈ unitBall,
      toMatrixCLM (R • A (ballMap c R y) (EuclideanSpace.single i 1)) ∈ 𝔤 := fun i y hy =>
    Submodule.subset_span (toMatrix_mem_lieAlgebra (by
      simp [hre _ ((ballMap_mem_closedBall hR).2 hy)]))
  choose B hB hB𝔤 hBeq using fun i => exists_contDiff_eqOn_unitBall_mem (hf i) 𝔤 (hf𝔤 i)
  -- the form in coordinates
  have hA' : ∀ y, sqSum y < 1 → ContDiffAt ℝ ∞ A (ballMap c R y) := fun y hy =>
    hA.contDiffAt (closedBall_mem_nhds_of_mem ((ballMap_mem_ball hR).2 hy))
  have hopen : ∀ y, sqSum y < 1 → ∀ᶠ z in nhds y, sqSum z < 1 := fun y hy =>
    (isOpen_lt contDiff_sqSum.continuous continuous_const).mem_nhds hy
  have hB' : ∀ y, sqSum y < 1 → ∀ i,
      B i y = toMatrix (R • A (ballMap c R y) (EuclideanSpace.single i 1)) := fun y hy i =>
    hBeq i (show sqSum y ≤ 1 from hy.le)
  have hcurv : ∀ y, sqSum y < 1 → ∀ i j, curv B i j y = toMatrix (R ^ 2 •
      formCurvature A (ballMap c R y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    intro y hy i j
    have hd := (hA' y hy).differentiableAt (by simp)
    rw [curv, pd_eq_toMatrix hd ((hopen y hy).mono fun z hz => hB' z hz j),
      pd_eq_toMatrix hd ((hopen y hy).mono fun z hz => hB' z hz i), hB' y hy, hB' y hy,
      ← map_sub, ← map_mul, ← map_mul, ← map_sub, ← map_add, formCurvature, Ring.lie_def]
    congr 1
    simp only [smul_mul_smul_comm, ← smul_sub, ← smul_add, pow_two]
  have hdens : ∫ y in unitBall, density B y = ∫ x in ball c R, ∑ i, ∑ j, ‖formCurvature A x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2 := by
    rw [setIntegral_unitBall_eq, setIntegral_congr_fun
      (measurableSet_lt contDiff_sqSum.continuous.measurable measurable_const)
      (g := fun y => R ^ 4 * ∑ i, ∑ j, ‖formCurvature A (ballMap c R y)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2), integral_const_mul,
      setIntegral_comp_ballMap hR (fun x => ∑ i, ∑ j, ‖formCurvature A x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2), mul_inv_cancel_left₀
        (by positivity)]
    intro y hy
    simp only [density, hcurv y hy, norm_toMatrix, norm_smul, mul_pow, Finset.mul_sum,
      Real.norm_of_nonneg (sq_nonneg R), ← pow_mul]
  obtain ⟨u₀, hu₀, hu₀G, hdiv, hbd⟩ := h B hB hB𝔤 (by rw [hdens]; linarith)
  -- the function on the ball
  set v : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℝ := fun x => WithLp.ofLp (R⁻¹ • (x - c)) with hv
  have hvc : ContDiff ℝ ∞ v := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).contDiff.comp
    ((contDiff_id.sub contDiff_const).const_smul R⁻¹)
  have hvL : ∀ y, v (ballMap c R y) = y := fun y => by
    simp [hv, ballMap, smul_smul, hR.ne']
  have hLv : ∀ x, ballMap c R (v x) = x := fun x => by
    simp [hv, ballMap, smul_smul, hR.ne']
  set u : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ] := fun x => ofMatrixCLM (u₀ (v x)) with hu
  have huc : ContDiff ℝ ∞ u := ofMatrixCLM.contDiff.comp (hu₀.comp hvc)
  have hu1 : ∀ x, ‖u x‖ = 1 := fun x => norm_ofMatrixCLM (hu₀G _)
  have huL : ∀ y, toMatrix (u (ballMap c R y)) = u₀ y := fun y => by
    show toMatrix (ofMatrixCLM (u₀ (v (ballMap c R y)))) = u₀ y
    rw [hvL, toMatrix_ofMatrixCLM (hu₀G _)]
  have hinv : ∀ y, star (u₀ y) = toMatrix (u (ballMap c R y))⁻¹ := fun y => by
    rw [← huL, ← toMatrix_star, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, hu1]
    simp
  have hga : ∀ y, sqSum y < 1 → ∀ i, gaugeAct u₀ B i y =
      toMatrix (R • gaugeForm u A (ballMap c R y) (EuclideanSpace.single i 1)) := fun y hy i => by
    have h1 : HasFDerivAt (fun x => toMatrixCLM (u x)) _ (ballMap c R y) :=
      toMatrixCLM.hasFDerivAt.comp _ (huc.differentiable (by simp) _).hasFDerivAt
    have h2 : pd i u₀ y =
        toMatrix (R • fderiv ℝ u (ballMap c R y) (EuclideanSpace.single i 1)) := by
      have h3 := pd_comp_ballMap h1.differentiableAt i
      rw [h1.fderiv] at h3
      rw [map_smul]
      refine Eq.trans ?_ h3
      congr 1
      exact (funext huL).symm
    rw [gaugeAct, hinv, ← huL y, hB' y hy, h2, gaugeForm_apply, ← map_mul, ← map_mul, ← map_mul,
      ← map_add]
    congr 1
    simp
  have ha : ∀ y, sqSum y < 1 → DifferentiableAt ℝ (gaugeForm u A) (ballMap c R y) := fun y hy =>
    (contDiffAt_gaugeForm (n := ∞) huc.contDiffAt (norm_pos_iff.1 ((hu1 _).symm ▸ one_pos))
      (hA' y hy)).differentiableAt (by simp)
  have hpd : ∀ y, sqSum y < 1 → ∀ i j, pd i (gaugeAct u₀ B j) y = toMatrix (R ^ 2 •
      fderiv ℝ (gaugeForm u A) (ballMap c R y) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) := fun y hy i j =>
    pd_eq_toMatrix (ha y hy) ((hopen y hy).mono fun z hz => hga z hz j) i
  refine ⟨u, huc, hu1, fun x hx => ?_, ?_⟩
  · have hy : sqSum (v x) < 1 := by rwa [← ballMap_mem_ball (c := c) hR, hLv]
    have h1 := hdiv _ hy
    simp only [div, hpd _ hy, ← map_sum, ← Finset.smul_sum, hLv] at h1
    exact (smul_eq_zero.1 ((map_eq_zero_iff _ toMatrix_injective).1 h1)).resolve_left
      (by positivity)
  · rw [hdens] at hbd
    refine le_trans (le_of_eq ?_) hbd
    have h1 := setIntegral_comp_ballMap (c := c) hR fun x =>
      (R ^ 2)⁻¹ * ∑ i, ‖gaugeForm u A x (EuclideanSpace.single i 1)‖ ^ 2 +
        ∑ i, ∑ j, ‖fderiv ℝ (gaugeForm u A) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)‖ ^ 2
    rw [eq_inv_mul_iff_mul_eq₀ (by positivity), ← integral_const_mul] at h1
    rw [← h1]
    refine setIntegral_congr_fun
      (measurableSet_lt contDiff_sqSum.continuous.measurable measurable_const) fun y hy => ?_
    simp only [hga y hy, hpd y hy, norm_toMatrix, norm_smul, mul_pow, ← Finset.mul_sum,
      Real.norm_of_nonneg (sq_nonneg R), Real.norm_of_nonneg hR.le]
    field_simp

end FurtherProofs.PropertyP.Local
