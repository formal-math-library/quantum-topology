/-
Coordinates about the unit sphere of four-space.
-/
import Canon.Lemmas.Lasagna.GlTwo.Framing.Homotopy
import Canon.Lemmas.Lasagna.GlTwo.Framing.Invariance
import Canon.Lemmas.Lasagna.GlTwo.Framing.LiftedCones

/-!
# Coordinates about the sphere

The logarithm of the distance from the origin and the direction, seen from a pole, are positive
coordinates of four-space off a ray.  In them the unit sphere less the pole is the slice of height
zero.  These are the coordinates of the collars at the spheres of a lasagna diagram, turned over
where the collar points into the ball.

## Main definitions

* `Lasagna.GlTwo.polarMap`: the coordinates.
* `Lasagna.GlTwo.flipHeight`: the height times a factor.

## Main results

* `Lasagna.GlTwo.injective_polarMap`, `Lasagna.GlTwo.det_fderiv_polarMap_pos`: positive
  coordinates.
* `Lasagna.GlTwo.curvesLinking_eq_linkingIntegral`: linking numbers of curves seen from a pole.
-/

open scoped Manifold ContDiff
open Metric Set Function Filter Knot Topology

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The unit 3-sphere, as a set of four-space. -/
private abbrev Sph : Type := sphere (0 : R4) 1

/-- The coordinates: the first is the logarithm of the distance from the origin, the others give
the direction as seen from the turned pole of `c`. -/
def polarMap (c : Space3) (z : R4) : R4 :=
  poleTurn c (Real.exp (z 0) • (stereoInv (spatial z) : R4))

theorem norm_polarMap (c : Space3) (z : R4) : ‖polarMap c z‖ = Real.exp (z 0) := by
  rw [polarMap, LinearIsometryEquiv.norm_map, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le]

theorem contDiff_polarMap (c : Space3) : ContDiff ℝ ∞ (polarMap c) :=
  (poleTurn c).toContinuousLinearEquiv.contDiff.comp
    ((Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).smul
      (contDiff_coe_stereoInv.comp spatial.contDiff))

/-- A left inverse of the coordinates. -/
def polarInv (c : Space3) (y : R4) : R4 :=
  point4 (Real.log ‖y‖) (stereoProj (‖y‖⁻¹ • (poleTurn c).symm y))

theorem polarInv_polarMap (c : Space3) (z : R4) : polarInv c (polarMap c z) = z := by
  rw [polarInv, norm_polarMap, Real.log_exp, polarMap, LinearIsometryEquiv.symm_apply_apply,
    inv_smul_smul₀ (Real.exp_pos _).ne', stereoProj_stereoInv, point4_spatial]

theorem injective_polarMap (c : Space3) : Injective (polarMap c) :=
  LeftInverse.injective (polarInv_polarMap c)

theorem det_fderiv_polarMap_ne_zero (c : Space3) (z : R4) :
    LinearMap.det (fderiv ℝ (polarMap c) z).toLinearMap ≠ 0 := by
  intro h0
  have hy : polarMap c z ≠ 0 := fun h => by
    have := norm_polarMap c z
    rw [h, norm_zero] at this
    exact (Real.exp_pos _).ne this
  have hdir : ‖polarMap c z‖⁻¹ • (poleTurn c).symm (polarMap c z) =
      (stereoInv (spatial z) : R4) := by
    rw [norm_polarMap, polarMap, LinearIsometryEquiv.symm_apply_apply,
      inv_smul_smul₀ (Real.exp_pos _).ne']
  have hinv : DifferentiableAt ℝ (polarInv c) (polarMap c z) := by
    have h1 : DifferentiableAt ℝ (fun y : R4 => Real.log ‖y‖) (polarMap c z) :=
      (differentiableAt_id.norm ℝ hy).log (norm_ne_zero_iff.2 hy)
    have h2 : DifferentiableAt ℝ (fun y : R4 => stereoProj (‖y‖⁻¹ • (poleTurn c).symm y))
        (polarMap c z) :=
      DifferentiableAt.comp (g := stereoProj) (polarMap c z)
        (differentiableAt_stereoProj (by rw [hdir]; exact stereoInv_apply_three_ne_one _))
        (((differentiableAt_id.norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul
          (poleTurn c).symm.toContinuousLinearEquiv.differentiableAt)
    exact DifferentiableAt.comp (g := fun q : ℝ × Space3 => point4 q.1 q.2) (polarMap c z)
      ((contDiff_point4 (n := 1)).differentiable one_ne_zero _) (h1.prodMk h2)
  have hd := (contDiff_polarMap c).differentiable (by simp) z
  have hchain : (fderiv ℝ (polarInv c) (polarMap c z)).comp (fderiv ℝ (polarMap c) z) =
      ContinuousLinearMap.id ℝ R4 := by
    rw [← fderiv_comp z hinv hd,
      show polarInv c ∘ polarMap c = id from funext (polarInv_polarMap c), fderiv_id]
  have h := congrArg (fun L : R4 →L[ℝ] R4 => LinearMap.det L.toLinearMap) hchain
  rw [show ((fderiv ℝ (polarInv c) (polarMap c z)).comp (fderiv ℝ (polarMap c) z)).toLinearMap =
      (fderiv ℝ (polarInv c) (polarMap c z)).toLinearMap ∘ₗ (fderiv ℝ (polarMap c) z).toLinearMap
      from rfl, LinearMap.det_comp, h0, mul_zero] at h
  exact zero_ne_one (h.trans LinearMap.det_id)

/-- At the origin the turn drops out. -/
theorem det_fderiv_polarMap_zero : 0 < LinearMap.det (fderiv ℝ (polarMap 0) 0).toLinearMap := by
  have hs : HasFDerivAt (fun z : R4 => Real.exp (z 0)) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))
      (0 : R4) := by
    simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt (x := (0 : R4))).exp
  have hc : ∀ i, HasFDerivAt (fun z : R4 => z i) (EuclideanSpace.proj (𝕜 := ℝ) i) (0 : R4) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  -- the coordinates of the map
  let M : Matrix (Fin 4) (Fin 4) ℝ := !![0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2; -1, 0, 0, 0]
  have hn : HasFDerivAt (fun z : R4 => ‖spatial z‖ ^ 2) (0 : R4 →L[ℝ] ℝ) 0 := by
    have e : (fun z : R4 => ‖spatial z‖ ^ 2) = fun z => z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 :=
        funext fun z => by
      rw [norm_sq_eq_sum_three]
      simp [spatial]
    rw [e]
    exact ((((hc 1).pow 2).fun_add ((hc 2).pow 2)).fun_add ((hc 3).pow 2)).congr_fderiv (by simp)
  have hd : HasFDerivAt (polarMap 0) (matrixMap M) 0 := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    have hq : HasFDerivAt (fun z : R4 => Real.exp (z 0) * (‖spatial z‖ ^ 2 + 1)⁻¹)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) 0 := by
      refine (hs.fun_mul ((hasDerivAt_inv ?_).comp_hasFDerivAt (0 : R4)
        (hn.add_const 1))).congr_fderiv ?_
      · positivity
      · simp [spatial, norm_sq_eq_sum_three]
    have hv : ∀ z : R4, polarMap 0 z =
        (Real.exp (z 0) * (‖spatial z‖ ^ 2 + 1)⁻¹) •
          !₂[2 * z 1, 2 * z 2, 2 * z 3, ‖spatial z‖ ^ 2 - 1] := fun z => by
      simp [polarMap, poleTurn_zero, stereoInv_coe, stereoVec, spatial, smul_smul]
    intro i
    rw [hasFDerivWithinAt_univ]
    simp only [hv]
    fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul, Fin.isValue]
    · exact (hq.fun_mul ((hc 1).const_mul 2)).congr_fderiv (by
        ext v; simp [spatial, norm_sq_eq_sum_three, matrixMap, M, Matrix.vecHead, Matrix.vecTail])
    · exact (hq.fun_mul ((hc 2).const_mul 2)).congr_fderiv (by
        ext v; simp [spatial, norm_sq_eq_sum_three, matrixMap, M, Matrix.vecHead, Matrix.vecTail])
    · exact (hq.fun_mul ((hc 3).const_mul 2)).congr_fderiv (by
        ext v; simp [spatial, norm_sq_eq_sum_three, matrixMap, M, Matrix.vecHead, Matrix.vecTail])
    · exact (hq.fun_mul (hn.sub_const 1)).congr_fderiv (by
        ext v; simp [spatial, norm_sq_eq_sum_three, matrixMap, M, Matrix.vecHead, Matrix.vecTail])
  rw [hd.fderiv]
  simp [matrixMap, M, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- **The coordinates keep the orientation.** -/
theorem det_fderiv_polarMap_pos (c : Space3) (z : R4) :
    0 < LinearMap.det (fderiv ℝ (polarMap c) z).toLinearMap := by
  have hcont : Continuous fun q : Space3 × R4 =>
      LinearMap.det (fderiv ℝ (polarMap q.1) q.2).toLinearMap := by
    refine ContinuousLinearMap.continuous_det.comp ?_
    have h : ContDiff ℝ ∞ fun q : Space3 × R4 => polarMap q.1 q.2 :=
      contDiff_poleTurn.comp (contDiff_fst.prodMk
        (((Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).smul
          (contDiff_coe_stereoInv.comp spatial.contDiff)).comp contDiff_snd))
    exact ((ContDiff.fderiv (f := fun (q : Space3 × R4) x => polarMap q.1 x)
      (h.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
      (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuous)
  by_contra hle
  obtain ⟨q, -, hq⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ (c, z))
    (mem_univ ((0 : Space3), (0 : R4))) hcont.continuousOn continuousOn_const (not_lt.1 hle)
    det_fderiv_polarMap_zero.le
  exact det_fderiv_polarMap_ne_zero q.1 q.2 hq

variable {a b : ℝ → Sph} {c : Space3}

/-- The points of the sphere are at height zero. -/
theorem polarMap_point4_zero (c x : Space3) :
    polarMap c (point4 0 x) = (Manifold.sphereEquiv (poleTurn c) (stereoInv x) : R4) := by
  simp [polarMap, spatial_point4, point4_zero]

theorem polarMap_seenCurve {s : ℝ} (h : a s ≠ turnedPole c) :
    polarMap c (point4 0 (seenCurve c a s)) = (a s : R4) := by
  rw [polarMap_point4_zero, turn_stereoInv_seenCurve h]

/-- A path in the slice of height zero. -/
theorem hasDerivAt_point4_zero {g : ℝ → Space3} {v : Space3} {t : ℝ} (h : HasDerivAt g v t) :
    HasDerivAt (fun e => point4 0 (g e)) (point4 0 v) t := by
  let S₀ : Space3 →L[ℝ] R4 := LinearMap.toContinuousLinearMap
    { toFun := point4 0
      map_add' := fun z w => by ext i; fin_cases i <;> simp [point4]
      map_smul' := fun r z => by ext i; fin_cases i <;> simp [point4] }
  exact S₀.hasFDerivAt.comp_hasDerivAt t h

/-- The height multiplied by `σ`. -/
def flipHeight (σ : ℝ) : R4 →L[ℝ] R4 := matrixMap (Matrix.diagonal ![σ, 1, 1, 1])

theorem flipHeight_point4 (σ h : ℝ) (x : Space3) :
    flipHeight σ (point4 h x) = point4 (σ * h) x := by
  ext i
  fin_cases i <;> simp [flipHeight, matrixMap, Matrix.mulVec_diagonal, point4]

theorem det_flipHeight (σ : ℝ) : LinearMap.det (flipHeight σ).toLinearMap = σ := by
  simp [flipHeight, matrixMap, Matrix.det_diagonal, Fin.prod_univ_four]

/-- The linking number is the linking integral over `4π`. -/
theorem curvesLinking_eq_linkingIntegral (ha : IsSphereLoop a) (hb : IsSphereLoop b)
    (hne : ∀ s t, a s ≠ b t) (hc : IsFreePole c a b) :
    (curvesLinking a b : ℝ) =
      linkingIntegral (seenCurve c a) (seenCurve c b) / (4 * Real.pi) := by
  obtain ⟨k, hk⟩ := exists_int_linkingIntegral
    ((contDiff_seenCurve ha fun s => (hc s).1).of_le ENat.LEInfty.out)
    ((contDiff_seenCurve hb fun s => (hc s).2).of_le ENat.LEInfty.out)
    (periodic_seenCurve ha) (periodic_seenCurve hb) (seenCurve_ne hc hne)
  rw [curvesLinking_eq ha hb hne hc, curveLinkingNumber, hk,
    mul_div_cancel_left₀ _ (by positivity : (4 * Real.pi : ℝ) ≠ 0), round_intCast]

/-- A ball of radius above `1` in an open set about the closed unit ball. -/
theorem exists_ball_subset {U : Set R4} (hU : IsOpen U) (h : closedBall (0 : R4) 1 ⊆ U) :
    ∃ R > 1, ball (0 : R4) R ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := (isCompact_closedBall (0 : R4) 1).exists_thickening_subset_open hU h
  exact ⟨1 + ε, by linarith, by rwa [thickening_closedBall hε zero_le_one, add_comm] at hsub⟩

end Lasagna.GlTwo

end
