/-
The plane with a handle in the coordinates (along, across, time).
-/
import Canon.Lemmas.FoamCategories.Kirby.HandledUnknot

/-!
# The model of a handle on a strand

In the hyperplane `x₂ = 0` of space-time, with `x₀` along a straight strand, `x₁` across it and
the time, the plane `x₁ = 0` with a handle is a regular level surface, oriented by (along, upward)
away from the handle.  Its part in the unit ball is the standard handle.

## Main results

* `FoamCat.KirbyColour.HandleModel.exists_model_chart`: its positive parametrizations.
* `FoamCat.KirbyColour.HandleModel.carrier_iff_plane`: away from the handle it is the plane.
* `FoamCat.KirbyColour.HandleModel.wedge_coframe_plane_pos`: there it is oriented like the strand.
* `FoamCat.KirbyColour.HandleModel.standardHandle_eq`: the standard handle.
-/

open scoped Manifold ContDiff Topology
open Filter Set Metric Knot FoamCat.FlatSpotTorus FoamCat.KirbyColour.HandledUnknot

noncomputable section

namespace FoamCat.KirbyColour.HandleModel

/-- Space times time. -/
private abbrev E31 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- Exchange of the last two coordinates. -/
def swapTime : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

theorem swapTime_apply (Q : ℝ × ℝ × ℝ) : swapTime Q = (Q.1, Q.2.2, Q.2.1) := rfl

theorem distSq_swapTime (Q : ℝ × ℝ × ℝ) : distSq (swapTime Q) = distSq Q := by
  simp only [swapTime_apply, distSq]
  ring

/-- The equation of the plane with a handle: minus that of `HandledUnknot.planeHandle`, the time
being its second coordinate. -/
def modelFun (Q : ℝ × ℝ × ℝ) : ℝ := -planeHandle (swapTime Q)

theorem contDiff_modelFun : ContDiff ℝ ∞ modelFun :=
  (contDiff_planeHandle.comp swapTime.contDiff).neg

theorem hasFDerivAt_modelFun (Q : ℝ × ℝ × ℝ) :
    HasFDerivAt modelFun (-((fderiv ℝ planeHandle (swapTime Q)).comp swapTime)) Q :=
  ((contDiff_planeHandle.differentiable (by simp) _).hasFDerivAt.comp Q swapTime.hasFDerivAt).neg

/-- The model surface is regular. -/
theorem fderiv_modelFun_ne_zero {Q : ℝ × ℝ × ℝ} (hQ : modelFun Q = 0) :
    fderiv ℝ modelFun Q ≠ 0 := fun h => by
  rw [(hasFDerivAt_modelFun Q).fderiv, neg_eq_zero] at h
  refine fderiv_planeHandle_ne_zero (neg_eq_zero.1 hQ) (ContinuousLinearMap.ext fun v => ?_)
  simpa [swapTime_apply] using DFunLike.congr_fun h (v.1, v.2.2, v.2.1)

/-- Every point of the model lies in a positive parametrization. -/
theorem exists_model_chart {z : E31} (hz : z ∈ PlaneLevel.carrier modelFun) :
    ∃ V χ, IsPositiveChart (PlaneLevel.carrier modelFun) (PlaneLevel.coframe modelFun) V χ ∧
      z ∈ χ '' V :=
  PlaneLevel.exists_chart contDiff_modelFun hz (fderiv_modelFun_ne_zero hz.2)

/-- The positive factor of the height beyond the handle. -/
def planeFactor (Q : ℝ × ℝ × ℝ) : ℝ := (2 + Q.2.1 / (10 * distSq Q)) / (10 * distSq Q)

theorem modelFun_far {Q : ℝ × ℝ × ℝ} (h : 6 / 25 ≤ distSq Q) :
    modelFun Q = -(Q.2.1 * planeFactor Q) ∧ 0 < planeFactor Q := by
  refine ⟨?_, ?_⟩
  · rw [modelFun, planeHandle_eq (by rw [distSq_swapTime]; linarith),
      torusFun_invert_far (by rw [distSq_swapTime]; exact h), distSq_swapTime, planeFactor,
      swapTime_apply]
  · refine div_pos ?_ (by linarith)
    have hb : Q.2.1 ^ 2 ≤ distSq Q := by
      unfold distSq
      nlinarith [sq_nonneg Q.1, sq_nonneg Q.2.2]
    have : -1 ≤ Q.2.1 / (10 * distSq Q) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (Q.2.1 + 1 / 2)]
    linarith

/-- The square of the distance to the handle. -/
def modelRadiusSq (z : E31) : ℝ := distSq (z.1 0, z.1 1, z.2)

/-- Beyond the handle the model is the plane over the strand. -/
theorem carrier_iff_plane {z : E31} (h : 6 / 25 ≤ modelRadiusSq z) :
    z ∈ PlaneLevel.carrier modelFun ↔ z.1 1 = 0 ∧ z.1 2 = 0 := by
  obtain ⟨e, hpos⟩ := modelFun_far h
  show (_ ∧ _) ↔ _
  rw [e, neg_eq_zero, mul_eq_zero, or_iff_left hpos.ne']
  exact and_comm

/-- Beyond the handle the model is oriented by (along, upward). -/
theorem wedge_coframe_plane_pos {z : E31} (h : 6 / 25 < modelRadiusSq z)
    (h1 : z.1 1 = 0) (h2 : z.1 2 = 0) :
    0 < wedge (PlaneLevel.coframe modelFun z) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ), (0 : ℝ))
      ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) := by
  set Q := saddlePlaneCoord z with hQ
  have hQ1 : Q.2.1 = 0 := h1
  obtain ⟨-, hpos⟩ := modelFun_far (Q := Q) h.le
  have hN : 10 * distSq Q ≠ 0 := by
    have : (6 / 25 : ℝ) < distSq Q := h
    linarith
  have hH : DifferentiableAt ℝ planeFactor Q := by
    have hN' : DifferentiableAt ℝ (fun P => 10 * distSq P) Q :=
      (contDiff_distSq.differentiable (by simp) Q).const_mul 10
    unfold planeFactor
    simp only [div_eq_mul_inv]
    exact ((differentiableAt_const (2 : ℝ)).fun_add
      (differentiableAt_snd.fst.fun_mul (hN'.fun_inv hN))).fun_mul (hN'.fun_inv hN)
  have hev : modelFun =ᶠ[𝓝 Q] fun P => -(P.2.1 * planeFactor P) := by
    filter_upwards [continuousAt_const.eventually_lt contDiff_distSq.continuous.continuousAt
      (show (6 / 25 : ℝ) < distSq Q from h)] with P hP
    exact (modelFun_far hP.le).1
  have hd := ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := Q)).mul
      hH.hasFDerivAt).neg.congr_of_eventuallyEq hev
  have hg : PlaneLevel.grad modelFun Q = (0, -planeFactor Q, 0) := by
    simp [PlaneLevel.grad, hd.fderiv, hQ1]
  have key := PlaneLevel.wedge_coframe_pos (F := modelFun) (Q := Q) (u := (1, 0, 0))
    (v := (0, 0, 1)) (inv_pos.2 hpos) (by rw [hg]; simp [hpos.ne'])
    (by rw [hg]; simp) (by rw [hg]; simp [hpos.ne']) (by rw [hg]; simp)
  rw [saddlePlaneIncl_saddlePlaneCoord h2] at key
  convert key using 2 <;> refine Prod.ext ?_ (by simp) <;> ext i <;> fin_cases i <;> simp

/-- The plane with a handle in the ball is the standard handle. -/
theorem standardHandle_eq : standardHandle =
    {p : E31 | ‖p.1‖ ≤ 1 ∧ p.2 = 0 ∧ planeHandle (p.1 0, p.1 1, p.1 2) = 0} := by
  rw [← range_toHandle]
  ext p
  constructor
  · rintro ⟨y, rfl⟩
    have hd := spot_dist_pos y
    have hN : distSq (uninvert y.1.1) =
        1 / (100 * distSq (y.1.1.1 - 2, y.1.1.2.1, y.1.1.2.2 - 1)) :=
      distSq_uninvert _
    refine ⟨?_, rfl, ?_⟩
    · rw [← sq_le_one_iff₀ (norm_nonneg _)]
      show ‖TangleB.toSpace (uninvert y.1.1)‖ ^ 2 ≤ 1
      rw [norm_toSpace_sq, hN, div_le_one (by linarith)]
      linarith
    · have hi : invert (uninvert y.1.1) = y.1.1 := invert_uninvert (by linarith)
      have h0 : torusFun (invert (uninvert y.1.1)) = 0 := hi.symm ▸ y.1.2
      have e : ((toHandle y).1 0, (toHandle y).1 1, (toHandle y).1 2) = uninvert y.1.1 := by
        simp [toHandle, TangleB.toSpace]
      rw [e]
      rcases lt_or_ge (distSq (uninvert y.1.1)) (1 / 5000) with hs | hs
      · have hpos : 0 < distSq (uninvert y.1.1) := by rw [hN]; positivity
        exact absurd h0 (torusFun_invert_pos hpos.ne' (by linarith)).ne'
      · rw [planeHandle_eq hs, h0]
  · rintro ⟨hn, ht, hq⟩
    set q : ℝ × ℝ × ℝ := (p.1 0, p.1 1, p.1 2)
    have hlow : 1 / 2500 ≤ distSq q := not_lt.1 fun hs => (planeHandle_pos hs).ne' hq
    rw [planeHandle_eq (by linarith)] at hq
    have hN : distSq q ≤ 1 := by
      rw [← norm_sq_eq_distSq]
      exact (sq_le_one_iff₀ (norm_nonneg _)).2 hn
    have hp : (⟨invert q, hq⟩ : torus) ∈ punctured := by
      show (1 : ℝ) / 100 ≤ _
      rw [spot_dist_invert, div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    refine ⟨⟨⟨invert q, hq⟩, hp⟩, Prod.ext ?_ ht.symm⟩
    show TangleB.toSpace (uninvert (invert q)) = p.1
    rw [uninvert_invert (by linarith)]
    ext i
    fin_cases i <;> simp [q, TangleB.toSpace]

end FoamCat.KirbyColour.HandleModel

end
