/-
An embedded plane whose closed unit disc is a given chart disc.
-/
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.BasePointTrack
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Marking.Straighten
import Canon.Lemmas.Manifold.ComplexModel

/-!
# A chart disc as the disc of an embedded plane

A closed chart disc inside a larger one is the closed unit disc of an embedded plane, in which
the unit circle runs round the rim counterclockwise, or clockwise, in the chart.

## Main results

* `FloerTheory.AbsoluteGrading.exists_chartDiscPlane`: the plane.
* `FloerTheory.AbsoluteGrading.exists_chartDiscPlane_clockwise`: the plane with the opposite rim.
-/

open Set Function Metric Topology OpenPartialHomeomorph
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The squeeze is radial. -/
theorem squeeze_eq_smul {R : ℝ} (hR : 0 < R) (v : EuclideanSpace ℝ (Fin 2)) :
    squeeze R v = (R / √(1 + ‖v‖ ^ 2)) • Complex.orthonormalBasisOneI.repr.symm v := by
  rw [squeeze, univBall, dif_pos hR]
  simp [univUnitBall, unitBallBall, smul_smul, div_eq_mul_inv,
    -Complex.orthonormalBasisOneI_repr_symm_apply, -Complex.real_smul]

/-- **The plane of a chart disc**: its closed unit disc is the closed chart disc of radius `r`
about `z`, its centre is `z` and its unit circle runs as the rim. -/
theorem exists_chartDiscPlane (z : S) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (htgt : closedBall (chartAt ℂ z z) R ⊆ (chartAt ℂ z).target) :
    ∃ D : EuclideanSpace ℝ (Fin 2) → S, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ D ∧ Injective D ∧
      (∀ v, Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) D v)) ∧ D 0 = z ∧
      (∀ u : Circle, D (Surface.circlePlane u) =
        (chartAt ℂ z).symm (chartAt ℂ z z + r * u)) ∧
      D '' closedBall 0 1 = (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := .of_le (n := ∞) (by simp)
  have hR : 0 < R := hr.trans hrR
  obtain ⟨hinj, hloc, -⟩ := chartBall_spec (x := z) hR fun y hy => htgt (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (mem_ball_zero_iff.1 hy).le)
  -- the stretch that takes the unit circle to the one of radius `r`
  set d := R ^ 2 - r ^ 2 with hd
  have hd0 : 0 < d := by nlinarith
  set a := r / √d with ha
  have ha0 : 0 < a := div_pos hr (Real.sqrt_pos.2 hd0)
  have ha2 : a ^ 2 * d = r ^ 2 := by
    rw [ha, div_pow, Real.sq_sqrt hd0.le, div_mul_cancel₀ _ hd0.ne']
  set L := Complex.orthonormalBasisOneI.repr
  let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 a ha0.ne')
  have hA : ∀ v, A v = a • v := fun v => rfl
  have hnorm : ∀ v, ‖squeeze R (A v)‖ = R * (a * ‖v‖) / √(1 + (a * ‖v‖) ^ 2) := fun v => by
    rw [squeeze_eq_smul hR, norm_smul, LinearIsometryEquiv.norm_map, hA, norm_smul,
      Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg (by positivity)]
    ring
  have hle : ∀ t : ℝ, 0 ≤ t → (R * t / √(1 + t ^ 2) ≤ r ↔ t ≤ a) := fun t ht => by
    rw [div_le_iff₀ (by positivity), ← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
      mul_pow, Real.sq_sqrt (by positivity)]
    constructor
    · intro h
      refine (sq_le_sq₀ ht ha0.le).1 (le_of_mul_le_mul_right ?_ hd0)
      rw [hd] at ha2 ⊢
      nlinarith
    · intro h
      nlinarith [mul_le_mul h h ht ha0.le]
  refine ⟨chartBall z R ∘ A, ?_, hinj.comp A.injective, fun v => ?_, ?_, fun u => ?_, ?_⟩
  · exact hloc.contMDiff.comp A.contDiff.contMDiff
  · rw [mfderiv_comp v ((hloc.mdifferentiable (by simp)) _)
      ((A.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp)) v)]
    refine ((hloc _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp ?_
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    exact A.bijective
  · simp [chartBall, (squeeze_spec hR).1, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)]
  · have h : R / √(1 + a ^ 2) * a = r := by
      have e : 1 + a ^ 2 = R ^ 2 / d := by
        rw [eq_div_iff hd0.ne', add_mul, one_mul, ha2, hd]
        ring
      rw [e, Real.sqrt_div' _ hd0.le, Real.sqrt_sq hR.le, ha]
      field_simp
    rw [comp_apply, chartBall, squeeze_eq_smul hR, hA, norm_smul, Surface.norm_circlePlane,
      mul_one, Real.norm_of_nonneg ha0.le, map_smul,
      FiniteTypeFoundations.MoritaCore.circlePlane_eq_repr, LinearIsometryEquiv.symm_apply_apply,
      smul_smul, h, Complex.real_smul]
  · ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hnorm, hle _ (by positivity)]
      exact mul_le_of_le_one_right ha0.le (mem_closedBall_zero_iff.1 hv)
    · rintro ⟨y, hy, rfl⟩
      rw [mem_closedBall, dist_eq_norm] at hy
      obtain ⟨v, hv⟩ : ∃ v, squeeze R (A v) = y - chartAt ℂ z z :=
        ⟨A.symm (unsqueeze R (y - chartAt ℂ z z)), by
          rw [A.apply_symm_apply]
          exact (squeeze_spec hR).2.2.2.2.2.2 _ (mem_ball_zero_iff.2 (hy.trans_lt hrR))⟩
      refine ⟨v, mem_closedBall_zero_iff.2 ?_, ?_⟩
      · rw [← hv, hnorm, hle _ (by positivity)] at hy
        nlinarith
      · simp [chartBall, hv]

/-- **The plane of a chart disc with a clockwise rim**. -/
theorem exists_chartDiscPlane_clockwise (z : S) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (htgt : closedBall (chartAt ℂ z z) R ⊆ (chartAt ℂ z).target) :
    ∃ D : EuclideanSpace ℝ (Fin 2) → S, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ D ∧ Injective D ∧
      (∀ v, Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) D v)) ∧ D 0 = z ∧
      (∀ u : Circle, D (Surface.circlePlane u) =
        (chartAt ℂ z).symm (chartAt ℂ z z + r * (u⁻¹ : Circle))) ∧
      D '' closedBall 0 1 = (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨D, hD, hinj, hbij, h0, hrim, himg⟩ := exists_chartDiscPlane z hr hrR htgt
  set L := Complex.orthonormalBasisOneI.repr
  let M : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (L.symm.trans Complex.conjLIE).trans L
  refine ⟨D ∘ M, hD.comp M.toContinuousLinearEquiv.contDiff.contMDiff, hinj.comp M.injective,
    fun v => ?_, by simpa using h0, fun u => ?_, ?_⟩
  · rw [show D ∘ ⇑M = D ∘ ⇑M.toContinuousLinearEquiv from rfl,
      mfderiv_comp v ((hD.mdifferentiable (by simp)) _)
      ((M.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp)) v)]
    refine (hbij _).comp ?_
    rw [mfderiv_eq_fderiv]
    show Bijective (fderiv ℝ M.toContinuousLinearEquiv v)
    rw [ContinuousLinearEquiv.fderiv]
    exact M.toContinuousLinearEquiv.bijective
  · rw [← hrim, comp_apply]
    refine congrArg D ?_
    rw [FiniteTypeFoundations.MoritaCore.circlePlane_eq_repr,
      FiniteTypeFoundations.MoritaCore.circlePlane_eq_repr, Circle.coe_inv_eq_conj]
    simp [M, L]
  · rw [image_comp, LinearIsometryEquiv.image_closedBall, map_zero, himg]

end FloerTheory.AbsoluteGrading
