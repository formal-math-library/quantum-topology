/-
Point singularities of anti-self-dual forms with values in the quaternions are removable.
-/
import Canon.Lemmas.Gauge.QuaternionMatrixInverse
import Canon.Lemmas.Gauge.RemovableSingularity.Final
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.CoordinateDuality
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SegmentCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.CoordinateMatrix
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Energy

/-!
# Removable singularities of quaternionic connections

In coordinates of a Riemannian four-manifold let a connection form with values in the imaginary
quaternions be anti-self-dual off the origin, with finite energy.  It becomes smooth at the origin
in a gauge which is smooth off the origin.

## Main result

* `FurtherProofs.PropertyP.exists_gaugeForm_eqOn`
-/

open Set Metric Filter MeasureTheory
open Gauge.CurvatureEstimates Gauge.RadialGauge
open scoped ContDiff Quaternion Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace FurtherProofs.PropertyP

open Local

/-- Removable singularities, in coordinates which are orthonormal at the origin. -/
private theorem exists_gaugeForm_eqOn_of_eq_one {R : ℝ} (hR : 0 < R)
    {C : Space 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hC : ∀ i j, ContDiffOn ℝ ∞ (fun y => C y i j) (ball 0 R))
    (hdet : ∀ y ∈ ball 0 R, (C y).det ≠ 0) (hC0 : C 0 = 1) {A : Space 4 → Space 4 →L[ℝ] ℍ[ℝ]}
    (hA : ContDiffOn ℝ ∞ A (ball 0 R \ {0}))
    (hre : ∀ y v, (A y v).re = 0) {Φ : Space 4 → Fin 4 → Fin 4 → ℍ[ℝ]}
    (hΦ : ∀ y ∈ ball 0 R \ {0}, dualForm (Φ y) = -Φ y ∧ ∀ i j,
      formCurvature A y (basisVec i) (basisVec j) = rotated (C y)ᵀ (Φ y) i j)
    (hint : IntegrableOn (curvatureSq A) (ball 0 R \ {0})) :
    ∃ δ > 0, δ < R ∧ ∃ (u : Space 4 → ℍ[ℝ]) (A' : Space 4 → Space 4 →L[ℝ] ℍ[ℝ]),
      ContDiffOn ℝ ∞ u (ball 0 δ \ {0}) ∧ (∀ y ∈ ball 0 δ \ {0}, ‖u y‖ = 1) ∧
      ContDiffOn ℝ ∞ A' (ball 0 δ) ∧ (∀ y v, (A' y v).re = 0) ∧
      EqOn (gaugeForm u A) A' (ball 0 δ \ {0}) := by
  have ho : IsOpen (ball (0 : Space 4) R \ {0}) := isOpen_ball.sdiff isClosed_singleton
  let κ : ℍ[ℝ] →L[ℝ] Space 3 := su2Coord.comp Quaternion.toMatrixCLM
  have hκ {q : ℍ[ℝ]} (hq : q.re = 0) : su2Matrix (κ q) = Quaternion.toMatrix q :=
    su2Matrix_su2Coord (Quaternion.toMatrix_mem_lieAlgebra hq)
  let a (i : Fin 4) (y : Space 4) : Space 3 := κ (A y (basisVec i))
  have ha (i : Fin 4) : ContDiffOn ℝ ∞ (a i) (ball 0 R \ {0}) :=
    κ.contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)
  have had (i : Fin 4) {y : Space 4} (hy : y ∈ ball (0 : Space 4) R \ {0}) :
      DifferentiableAt ℝ (a i) y :=
    ((ha i).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
  have hmat (i : Fin 4) (y : Space 4) :
      su2Matrix (a i y) = Quaternion.toMatrixCLM (A y (basisVec i)) := hκ (hre y _)
  -- the curvature
  have hcurv {y : Space 4} (hy : y ∈ ball (0 : Space 4) R \ {0}) (i j : Fin 4) :
      curv su2Bracket a i j y = κ (formCurvature A y (basisVec i) (basisVec j)) := by
    have hd : DifferentiableAt ℝ A y :=
      (hA.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
    have h1 (i j : Fin 4) : pd i (fun y => su2Matrix (a j y)) y =
        Quaternion.toMatrix (fderiv ℝ A y (basisVec i) (basisVec j)) := by
      have h2 : HasFDerivAt (fun y => Quaternion.toMatrixCLM (A y (basisVec j))) _ y :=
        Quaternion.toMatrixCLM.hasFDerivAt.comp y
          (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec j) y))
      rw [pd, funext (hmat j), h2.fderiv]
      simp
      rfl
    rw [← su2Coord_su2Matrix (curv su2Bracket a i j y), su2Matrix_curv fun i => had i hy, h1, h1,
      hmat, hmat]
    refine congrArg su2Coord ?_
    show _ = Quaternion.toMatrix _
    rw [formCurvature, Ring.lie_def, map_add, map_sub, map_sub, map_mul, map_mul]
    rfl
  have hcov {y : Space 4} (hy : y ∈ ball (0 : Space 4) R \ {0}) : covNormSq su2Bracket a 0 y ≤
      16 * ‖κ‖ ^ 2 * curvatureSq A y := by
    refine (Finset.sum_le_card_nsmul _ _ (‖κ‖ ^ 2 * curvatureSq A y) fun I _ => ?_).trans_eq ?_
    · rw [covTensor, hcurv hy]
      refine (pow_le_pow_left₀ (norm_nonneg _) (κ.le_opNorm _) 2).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (Finset.single_le_sum (f := fun j => ‖formCurvature A y (basisVec (I 0))
        (basisVec j)‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ (I 1))).trans
          (Finset.single_le_sum (f := fun i => ∑ j, ‖formCurvature A y (basisVec i)
            (basisVec j)‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ (I 0)))
    · simp [mul_assoc]
  have hH (i j : Fin 4) : ContDiffOn ℝ ∞ (fun y => ((C y)ᵀ * C y) i j) (ball 0 R) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun k _ => (hC k i).mul (hC k j)
  have hH0 {y : Space 4} (hy : y ∈ ball 0 R) : ((C y)ᵀ * C y).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (hdet y hy) (hdet y hy)
  have hsymm (y : Space 4) (i j : Fin 4) : ((C y)ᵀ * C y)⁻¹ i j = ((C y)ᵀ * C y)⁻¹ j i := by
    have h3 : (((C y)ᵀ * C y)⁻¹)ᵀ = ((C y)ᵀ * C y)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact congrFun (congrFun h3 j) i
  have hpos {y : Space 4} (hy : y ∈ ball 0 R) {ξ : Fin 4 → ℝ} (hξ : ξ ≠ 0) :
      0 < ∑ i, ∑ l, ((C y)ᵀ * C y)⁻¹ i l * ξ i * ξ l := by
    have h1 : ((C y)ᵀ * C y).PosDef := Matrix.PosDef.conjTranspose_mul_self _
      (Matrix.mulVec_injective_of_isUnit ((C y).isUnit_iff_isUnit_det.2 (hdet y hy).isUnit))
    refine (h1.inv.dotProduct_mulVec_pos hξ).trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hinv {y : Space 4} (hy : y ∈ ball 0 R) (k p : Fin 4) :
      ∑ j, ((C y)ᵀ * C y) k j * ((C y)ᵀ * C y)⁻¹ j p = if k = p then 1 else 0 := by
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (hH0 hy).isUnit, Matrix.one_apply]
  have hasd {y : Space 4} (hy : y ∈ ball (0 : Space 4) R \ {0}) (p q : Fin 4) :
      (C y).det • ∑ r, ∑ s, (((C y)ᵀ * C y)⁻¹ p r * ((C y)ᵀ * C y)⁻¹ q s) •
        curv su2Bracket a r s y = -dualForm (fun i j => curv su2Bracket a i j y) p q := by
    have h1 : dualForm (fun i j => κ (Φ y i j)) = -fun i j => κ (Φ y i j) := by
      funext i j
      have h2 := congrArg κ (congrFun (congrFun (hΦ y hy).1 i) j)
      simpa only [dualForm, map_sum, map_smul, Pi.neg_apply, map_neg] using h2
    have h2 : (fun i j => curv su2Bracket a i j y) = rotated (C y)ᵀ fun i j => κ (Φ y i j) := by
      funext i j
      rw [hcurv hy, (hΦ y hy).2]
      simp only [rotated, map_sum, map_smul]
    have h3 := congrFun (congrFun (det_smul_rotated_eq_neg_dualForm (hdet y hy.1) h1) p) q
    rw [← h2] at h3
    exact h3
  have hint' : IntegrableOn (covNormSq su2Bracket a 0) (ball 0 R \ {0}) := by
    refine (hint.const_mul (16 * ‖κ‖ ^ 2)).mono'
      ((contDiffOn_covNormSq ho ha 0).continuousOn.aestronglyMeasurable ho.measurableSet) ?_
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    rw [Real.norm_of_nonneg (covNormSq_nonneg 0 y)]
    exact hcov hy
  obtain ⟨δ, hδ, hδR, u, a', hu, huU, ha', hua⟩ :=
    Gauge.RemovableSingularity.exists_gauge_extends_of_antiSelfDual (W := ball 0 R) isOpen_ball
      (G := fun i j y => ((C y)ᵀ * C y)⁻¹ i j) (H := fun i j y => ((C y)ᵀ * C y) i j)
      (ρ := fun y => (C y).det) (contDiffOn_matrix_inv_apply hH fun z hz => hH0 hz) hH
      (by
        simp only [Matrix.det_apply']
        exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hC _ _))
      hdet (fun i j y _ => hsymm y i j) (fun y hy ξ => hpos hy) (fun y hy => hinv hy)
      (by simp [hC0, Matrix.one_apply]) (by simp [hC0]) hR subset_rfl ha (fun y hy => hasd hy) hint'
  have hδo : IsOpen (ball (0 : Space 4) δ \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hum {y : Space 4} (hy : y ∈ ball (0 : Space 4) δ \ {0}) :
      Quaternion.toMatrixCLM (Quaternion.ofMatrixCLM (u y)) = u y :=
    Quaternion.toMatrix_ofMatrixCLM (huU y hy)
  refine ⟨δ, hδ, hδR, fun y => Quaternion.ofMatrixCLM (u y), fun y => ∑ e,
    (EuclideanSpace.proj e).smulRight (Quaternion.ofMatrixCLM (su2Matrix (a' e y))),
    Quaternion.ofMatrixCLM.contDiff.comp_contDiffOn hu,
    fun y hy => Quaternion.norm_ofMatrixCLM (huU y hy), ?_, fun y v => ?_, fun y hy => ?_⟩
  · exact ContDiffOn.sum fun e _ => contDiffOn_const.smulRight
      (Quaternion.ofMatrixCLM.contDiff.comp_contDiffOn
        (su2Matrix.toContinuousLinearMap.contDiff.comp_contDiffOn (ha' e)))
  · have h1 (w : Space 3) : (Quaternion.ofMatrixCLM (su2Matrix w)).re = 0 := by
      rw [(Quaternion.ofMatrixCLM_parts _).1, su2Matrix_apply]
      simp [SU2Rep.su2Mat]
    simp [Fin.sum_univ_four, h1]
  · have hyR : y ∈ ball (0 : Space 4) R \ {0} := ⟨ball_subset_ball hδR.le hy.1, hy.2⟩
    have hud : HasFDerivAt u (fderiv ℝ u y) y :=
      ((hu.contDiffAt (hδo.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have h1 : HasFDerivAt (fun y => Quaternion.ofMatrixCLM (u y)) _ y :=
      Quaternion.ofMatrixCLM.hasFDerivAt.comp y hud
    have h2 : Quaternion.toMatrixCLM.comp (Quaternion.ofMatrixCLM.comp (fderiv ℝ u y)) =
        fderiv ℝ u y := (Quaternion.toMatrixCLM.hasFDerivAt.comp y h1).unique
      (hud.congr_of_eventuallyEq (eventually_of_mem (hδo.mem_nhds hy) fun z hz => hum hz))
    have h3 : (Quaternion.ofMatrixCLM (u y))⁻¹ = star (Quaternion.ofMatrixCLM (u y)) := by
      rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self,
        Quaternion.norm_ofMatrixCLM (huU y hy)]
      simp
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext fun e => Quaternion.toMatrix_injective ?_)
    have h4 (w : Space 3) : Quaternion.toMatrix (Quaternion.ofMatrixCLM (su2Matrix w)) =
        su2Matrix w := by
      rw [su2Matrix_apply, ← Quaternion.toMatrix_eq_su2Mat (q := ⟨0, w 0, w 1, w 2⟩) rfl]
      exact congrArg _ (Quaternion.ofMatrixCLM_toMatrix _)
    have h5 : fderiv ℝ u y (basisVec e) =
        Quaternion.toMatrix (Quaternion.ofMatrixCLM (fderiv ℝ u y (basisVec e))) :=
      (DFunLike.congr_fun h2 (basisVec e)).symm
    have h6 : u y = Quaternion.toMatrix (Quaternion.ofMatrixCLM (u y)) := (hum hy).symm
    have h7 : Quaternion.toMatrix (gaugeForm (fun y => Quaternion.ofMatrixCLM (u y)) A y
        (basisVec e)) = su2Matrix (a' e y) := by
      rw [← hua e y hy, transformed, hmat, h5, h6, ← Quaternion.toMatrix_star, ← h3,
        gaugeForm_apply, map_add, map_mul, map_mul, map_mul, h1.fderiv]
      rfl
    simpa using h7.trans (h4 _).symm

/-- **Removable singularities.**  The metric in the coordinates is `Cᵀ * C`, and `Φ` is the
curvature in an orthonormal frame. -/
theorem exists_gaugeForm_eqOn {R : ℝ} (hR : 0 < R) {C : Space 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hC : ∀ i j, ContDiffOn ℝ ∞ (fun y => C y i j) (ball 0 R))
    (hdet : ∀ y ∈ ball 0 R, (C y).det ≠ 0) {A : Space 4 → Space 4 →L[ℝ] ℍ[ℝ]}
    (hA : ContDiffOn ℝ ∞ A (ball 0 R \ {0}))
    (hre : ∀ y v, (A y v).re = 0) {Φ : Space 4 → Fin 4 → Fin 4 → ℍ[ℝ]}
    (hΦ : ∀ y ∈ ball 0 R \ {0}, dualForm (Φ y) = -Φ y ∧ ∀ i j,
      formCurvature A y (basisVec i) (basisVec j) = rotated (C y)ᵀ (Φ y) i j)
    (hint : IntegrableOn (curvatureSq A) (ball 0 R \ {0})) :
    ∃ δ > 0, δ < R ∧ ∃ (u : Space 4 → ℍ[ℝ]) (A' : Space 4 → Space 4 →L[ℝ] ℍ[ℝ]),
      ContDiffOn ℝ ∞ u (ball 0 δ \ {0}) ∧ (∀ y ∈ ball 0 δ \ {0}, ‖u y‖ = 1) ∧
      ContDiffOn ℝ ∞ A' (ball 0 δ) ∧ (∀ y v, (A' y v).re = 0) ∧
      EqOn (gaugeForm u A) A' (ball 0 δ \ {0}) := by
  have h0 := hdet 0 (mem_ball_self hR)
  set D := C 0
  let S : Space 4 ≃L[ℝ] Space 4 := .equivOfInverse (Matrix.toEuclideanCLM (𝕜 := ℝ) D⁻¹)
    (Matrix.toEuclideanCLM (𝕜 := ℝ) D) (fun v => by
      rw [← mul_apply_eq_comp, ← map_mul, Matrix.mul_nonsing_inv _ h0.isUnit, map_one]
      rfl) fun v => by
      rw [← mul_apply_eq_comp, ← map_mul, Matrix.nonsing_inv_mul _ h0.isUnit, map_one]
      rfl
  have hS (j : Fin 4) : S (basisVec j) = ∑ i, D⁻¹ i j • basisVec i := by
    ext k
    show Matrix.toEuclideanCLM (𝕜 := ℝ) D⁻¹ (EuclideanSpace.single j 1) k = _
    simp [Matrix.ofLp_toEuclideanCLM, Finset.sum_apply, Pi.single_apply]
  have hball (E : Space 4 ≃L[ℝ] Space 4) {r : ℝ} (hr : 0 < r) :
      ∃ r' > 0, ∀ y ∈ ball (0 : Space 4) r', E y ∈ ball 0 r := by
    obtain ⟨r', hr', h⟩ := Metric.mem_nhds_iff.1 (E.continuous.continuousAt.preimage_mem_nhds
      (by simpa using ball_mem_nhds (0 : Space 4) hr : ball 0 r ∈ 𝓝 (E 0)))
    exact ⟨r', hr', fun y hy => h hy⟩
  obtain ⟨R₁, hR₁, hSR⟩ := hball S hR
  have hS' : MapsTo S (ball 0 R₁ \ {0}) (ball 0 R \ {0}) := fun y hy =>
    ⟨hSR y hy.1, by simpa using hy.2⟩
  have hb (y : Space 4) (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
      formCurvature A y (∑ k, M k i • basisVec k) (∑ k, M k j • basisVec k) =
        rotated Mᵀ (fun i j => formCurvature A y (basisVec i) (basisVec j)) i j := by
    have h1 (a : Fin 4 → ℝ) (w : Space 4) : formCurvature A y (∑ k, a k • basisVec k) w =
        ∑ k, a k • formCurvature A y (basisVec k) w := by
      simp only [formCurvature, Ring.lie_def, map_sum, map_smul, _root_.sum_apply,
        _root_.smul_apply, Finset.sum_mul, Finset.mul_sum, smul_sub, smul_add,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm]
    have h2 (a : Fin 4 → ℝ) (v : Space 4) : formCurvature A y v (∑ k, a k • basisVec k) =
        ∑ k, a k • formCurvature A y v (basisVec k) := by
      simp only [formCurvature, Ring.lie_def, map_sum, map_smul, _root_.sum_apply,
        _root_.smul_apply, Finset.sum_mul, Finset.mul_sum, smul_sub, smul_add,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm]
    simp only [h1, h2, rotated, Finset.smul_sum, smul_smul, Matrix.transpose_apply]
  have hCS (i j : Fin 4) : ContDiffOn ℝ ∞ (fun y => (C (S y) * D⁻¹) i j) (ball 0 R₁) := by
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun k _ => ((hC i k).comp S.contDiff.contDiffOn hSR).mul contDiffOn_const
  have hcurv {y : Space 4} (hy : y ∈ ball 0 R₁ \ {0}) (i j : Fin 4) :
      formCurvature (fun y => (A (S y)).comp (S : Space 4 →L[ℝ] Space 4)) y (basisVec i)
        (basisVec j) = rotated D⁻¹ᵀ (fun i j => formCurvature A (S y) (basisVec i) (basisVec j)) i
          j := by
    rw [← hb, ← hS, ← hS]
    refine (formCurvature_comp (φ := S) ((hA.contDiffAt ((isOpen_ball.sdiff
      isClosed_singleton).mem_nhds (hS' hy))).differentiableAt (by simp)) S.contDiff.contDiffAt
        (.of_forall fun y => by rw [S.fderiv]) _ _).trans ?_
    rw [S.fderiv]
    rfl
  have hintS : IntegrableOn (fun y => curvatureSq A (S y)) (ball 0 R₁ \ {0}) := by
    have h1 : LinearMap.det (S : Space 4 →ₗ[ℝ] Space 4) ≠ 0 := S.toLinearEquiv.isUnit_det'.ne_zero
    have h2 := (S.toHomeomorph.measurableEmbedding.integrableOn_map_iff (μ := volume)
      (s := ball (0 : Space 4) R \ {0}) (f := curvatureSq A)).1 (by
      have h3 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Space 4)) h1
      have h4 : Measure.map S.toHomeomorph (volume : Measure (Space 4)) = _ := h3
      rw [h4, IntegrableOn, Measure.restrict_smul]
      exact Integrable.smul_measure hint ENNReal.ofReal_ne_top)
    exact h2.mono_set hS'
  have hAS : ContDiffOn ℝ ∞ (fun y => (A (S y)).comp (S : Space 4 →L[ℝ] Space 4))
      (ball 0 R₁ \ {0}) := (hA.comp S.contDiff.contDiffOn hS').clm_comp contDiffOn_const
  have hR₁o : IsOpen (ball (0 : Space 4) R₁ \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hint' : IntegrableOn (curvatureSq fun y => (A (S y)).comp (S : Space 4 →L[ℝ] Space 4))
      (ball 0 R₁ \ {0}) := by
    have h1 (c : Fin 4 × Fin 4 → ℝ) (x : Fin 4 × Fin 4 → ℍ[ℝ]) :
        ‖∑ p, c p • x p‖ ^ 2 ≤ (∑ p, c p ^ 2) * ∑ p, ‖x p‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      simp only [norm_smul]
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
      simp only [Real.norm_eq_abs, sq_abs]
    refine (hintS.const_mul (∑ i, ∑ j, ∑ p : Fin 4 × Fin 4, (D⁻¹ p.1 i * D⁻¹ p.2 j) ^ 2)).mono'
      (ContinuousOn.aestronglyMeasurable (fun y hy => (continuousAt_curvatureSq
        (hAS.contDiffAt (hR₁o.mem_nhds hy))).continuousWithinAt) hR₁o.measurableSet) ?_
    filter_upwards [ae_restrict_mem hR₁o.measurableSet] with y hy
    rw [Real.norm_of_nonneg (curvatureSq_nonneg _ y), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 := h1 (fun p => D⁻¹ p.1 i * D⁻¹ p.2 j)
      fun p => formCurvature A (S y) (basisVec p.1) (basisVec p.2)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun p : Fin 4 × Fin 4 =>
      ‖formCurvature A (S y) (basisVec p.1) (basisVec p.2)‖ ^ 2)] at h2
    exact (congrArg (fun q : ℍ[ℝ] => ‖q‖ ^ 2) (hcurv hy i j)).trans_le h2
  obtain ⟨δ, hδ, hδR, u, A', hu, hu1, hA', hre', huA⟩ := exists_gaugeForm_eqOn_of_eq_one hR₁
    (A := fun y => (A (S y)).comp (S : Space 4 →L[ℝ] Space 4)) (Φ := fun y => Φ (S y))
    hCS (fun y hy => by
      rw [Matrix.det_mul]
      exact mul_ne_zero (hdet _ (hSR y hy)) (Matrix.det_nonsing_inv D ▸ by simpa using h0))
    (by rw [map_zero, Matrix.mul_nonsing_inv _ h0.isUnit])
    hAS (fun y v => hre _ _)
    (fun y hy => ⟨(hΦ _ (hS' hy)).1, fun i j => by
      rw [hcurv hy, funext fun i => funext ((hΦ _ (hS' hy)).2 i), rotated_rotated,
        Matrix.transpose_mul]⟩) hint'
  obtain ⟨δ', hδ', hSδ⟩ := hball S.symm hδ
  have hSδ' : MapsTo S.symm (ball 0 (min δ' (R / 2)) \ {0}) (ball 0 δ \ {0}) := fun y hy =>
    ⟨hSδ y (ball_subset_ball (min_le_left _ _) hy.1), by simpa using hy.2⟩
  refine ⟨min δ' (R / 2), by positivity, (min_le_right _ _).trans_lt (half_lt_self hR),
    fun y => u (S.symm y), fun y => (A' (S.symm y)).comp (S.symm : Space 4 →L[ℝ] Space 4),
    hu.comp S.symm.contDiff.contDiffOn hSδ', fun y hy => hu1 _ (hSδ' hy),
    (hA'.comp S.symm.contDiff.contDiffOn fun y hy => hSδ y (ball_subset_ball (min_le_left _ _) hy)
      ).clm_comp contDiffOn_const, fun y v => hre' _ _, fun y hy => ContinuousLinearMap.ext
        fun v => ?_⟩
  have h1 : HasFDerivAt (fun y => u (S.symm y)) _ y := ((hu.contDiffAt ((isOpen_ball.sdiff
    isClosed_singleton).mem_nhds (hSδ' hy))).differentiableAt (by simp)).hasFDerivAt.comp y
      S.symm.hasFDerivAt
  have h2 := DFunLike.congr_fun (huA (hSδ' hy)) (S.symm v)
  rw [gaugeForm_apply] at h2
  rw [gaugeForm_apply, h1.fderiv]
  simpa using h2

end FurtherProofs.PropertyP

end
