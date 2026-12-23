/-
The smoothings of a link diagram and the saddles between them over moving curves in the plane.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.PlaneCurve
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.PlaneFunctions

/-!
# The smoothings of a diagram over moving curves in the plane

The smoothings of a link diagram and the saddles between them lie over moving curves in the plane,
at a height that does not move.  Away from the crossings the curves are the diagram, the zero set of
a function with the signs of a checkerboard colouring.  Near a crossing a multiple of a fixed
function is added to this function, and the factor moves with the time of the crossing.

## Main definitions and results

* `FurtherProofs.SingularCube.planeCurve`: the moving curves.
* `FurtherProofs.SingularCube.IsPlaneBase.mem_edgeSurface_iff`: the surfaces between the
  smoothings lie over them.
* `FurtherProofs.SingularCube.sideField`: a field in space to which the velocity of the curves is
  nowhere opposite.
* `FurtherProofs.SingularCube.IsColouredSystem.exists_isPlaneModel`: the model.
-/

open Set Filter Topology Metric Diagram
open scoped ContDiff Manifold
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

/-! ### The part that moves -/

/-- The part of the equation in a chart that changes with the time. -/
def chartBend (e : ℝ) (p : ℝ × ℝ) : ℝ := e * bend (2 - 3 * (p.1 ^ 2 + p.2 ^ 2))

/-- It is smooth. -/
theorem contDiff_chartBend (e : ℝ) : ContDiff ℝ ∞ (chartBend e) :=
  contDiff_const.mul (contDiff_bend.comp (by fun_prop))

/-- It is zero away from the crossing. -/
theorem tsupport_chartBend_subset (e : ℝ) :
    tsupport (chartBend e) ⊆ {p | 3 * (p.1 ^ 2 + p.2 ^ 2) ≤ 7 / 4} := by
  refine closure_minimal (fun p hp => ?_) (isClosed_le (by fun_prop) continuous_const)
  by_contra h
  have h1 : 7 / 4 < 3 * (p.1 ^ 2 + p.2 ^ 2) := not_le.1 h
  exact hp (by rw [chartBend, bend_of_le (by linarith), mul_zero])

/-- The middle of a chart. -/
theorem mem_ball_of_le {p : ℝ × ℝ} (hp : 3 * (p.1 ^ 2 + p.2 ^ 2) ≤ 7 / 4) :
    p ∈ ball (0 : ℝ × ℝ) 2 := by
  refine mem_ball_zero_iff.2 (max_lt ?_ ?_) <;> rw [Real.norm_eq_abs, abs_lt] <;>
    constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- The part that changes with the time has compact support. -/
theorem hasCompactSupport_chartBend (e : ℝ) : HasCompactSupport (chartBend e) :=
  (isCompact_closedBall (0 : ℝ × ℝ) 2).of_isClosed_subset (isClosed_tsupport _) fun _ hp =>
    ball_subset_closedBall (mem_ball_of_le (tsupport_chartBend_subset e hp))

/-- The part of the equation on the plane that changes with the time of a crossing. -/
def planeBend (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  Function.extend (planeChart φ) (chartBend e) 0

variable {n : ℕ} {ι : Type*} {D : PlaneDiagram n}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {c : EuclideanSpace ℝ (Fin 2) → Bool}
  {φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {σ : ι → ℝ}
  {U H : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- The moving curves in the plane. -/
def planeCurve [Fintype ι] (φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : ι → ℝ) (U H : EuclideanSpace ℝ (Fin 2) → ℝ) : PlaneCurve ι where
  equation τ x := U x + ∑ i, saddleTime (τ i) * planeBend (φ i) (σ i) x
  rate τ x := ∑ i, deriv saddleTime (τ i) * planeBend (φ i) (σ i) x
  height := H

namespace IsCrossingChart

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : IsCrossingChart K φ)
  (e : ℝ)
include hφ

/-- The part that changes with the time is smooth. -/
theorem contDiff_planeBend : ContDiff ℝ ∞ (planeBend φ e) :=
  Manifold.contDiff_extend_zero hφ.isLocalDiffeomorph_planeChart hφ.injective_planeChart
    (contDiff_chartBend e) (hasCompactSupport_chartBend e)

/-- It is zero away from the crossing. -/
theorem exists_of_mem_tsupport {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ tsupport (planeBend φ e)) :
    ∃ p : ℝ × ℝ, 3 * (p.1 ^ 2 + p.2 ^ 2) ≤ 7 / 4 ∧ planeChart φ p = x := by
  obtain ⟨p, hp, rfl⟩ := Manifold.tsupport_extend_zero_subset hφ.contDiff_planeChart.continuous
    hφ.injective_planeChart (hasCompactSupport_chartBend e) hx
  exact ⟨p, tsupport_chartBend_subset e hp, rfl⟩

end IsCrossingChart

namespace IsChartSystem

variable (hφ : IsChartSystem K φ)
include hφ

/-- In a chart only its own time counts. -/
theorem sum_planeBend [Fintype ι] (f : ι → ℝ) (i : ι) (p : ℝ × ℝ) :
    ∑ j, f j * planeBend (φ j) (σ j) (planeChart (φ i) p) = f i * chartBend (σ i) p := by
  rw [Finset.sum_eq_single i, planeBend, (hφ.isCrossingChart i).injective_planeChart.extend_apply]
  · intro j _ hj
    rw [planeBend, Function.extend_apply']
    · exact mul_zero _
    · rintro ⟨q, hq⟩
      exact hj (hφ.eq_of_planeChart_eq hq).1
  · exact fun h => absurd (Finset.mem_univ i) h

end IsChartSystem

variable [Fintype ι]

/-- Away from the crossings the equation is the given function. -/
theorem planeCurve_eventuallyEq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i, x ∉ tsupport (planeBend (φ i) (σ i))) (τ : ι → ℝ) :
    (planeCurve φ σ U H).equation τ =ᶠ[𝓝 x] U := by
  filter_upwards [eventually_all.2 fun i => notMem_tsupport_iff_eventuallyEq.1 (hx i)] with y hy
  refine (congrArg (U y + ·) (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero _)
  rw [hy i]
  exact mul_zero _

namespace IsPlaneBase

variable (h : IsColouredSystem D K c φ σ) (hU : IsPlaneBase D K c φ σ U H)
include h hU

/-- The equation in a chart. -/
theorem equation_planeChart (τ : ι → ℝ) (i : ι) {p : ℝ × ℝ} (hp : p ∈ closedBall (0 : ℝ × ℝ) 2) :
    (planeCurve φ σ U H).equation τ (planeChart (φ i) p) =
      σ i * chartLevel (saddleTime (τ i)) p := by
  refine (congrArg₂ (· + ·) (hU.level_planeChart i p hp)
    (h.isChartSystem.sum_planeBend (fun j => saddleTime (τ j)) i p)).trans ?_
  rw [chartLevel, chartLevel, chartBend]
  ring

/-- **The curves in a chart** are those of the saddle. -/
theorem iff_turnEquation (τ : ι → ℝ) (i : ι) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : (q 1, q 2) ∈ closedBall (0 : ℝ × ℝ) 2) :
    (planeCurve φ σ U H).equation τ (vertProj (φ i q)) = 0 ∧ φ i q 2 = H (vertProj (φ i q)) ↔
      turnEquation 1 (τ i, q) = 0 := by
  have hi := h.isChartSystem.isCrossingChart i
  have hσ : σ i ≠ 0 := fun h0 => by simpa [h0] using h.sq_eq_one i
  rw [hi.vertProj_apply, hU.equation_planeChart h τ i hq, hU.height_planeChart i _ hq,
    turnEquation_one_eq_zero_iff, mul_eq_zero, or_iff_right hσ, and_comm]
  refine and_congr_left fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h2 : q = !₂[chartHeight (q 1, q 2), q 1, q 2] := hi.injective
      (eq_of_vertProj_eq_of_apply_two_eq ((hi.vertProj_apply q).trans
        (hi.vertProj_apply !₂[chartHeight (q 1, q 2), q 1, q 2]).symm) h1)
    exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h2
  · have h2 : q = !₂[chartHeight (q 1, q 2), q 1, q 2] := by
      rw [← h1]
      ext k
      fin_cases k <;> rfl
    exact congrArg (fun x => φ i x 2) h2

omit [Fintype ι] h hU in
/-- The sign of the colour is zero on the diagram only. -/
theorem colourSign_eq_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : colourSign D c x = 0) :
    ∃ j s, D j s = x := by
  by_contra! hn
  rw [colourSign_of_forall_ne hn] at hx
  split_ifs at hx <;> norm_num at hx

omit [Fintype ι] h in
/-- The function is zero on the diagram only. -/
theorem level_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) : U x = 0 ↔ ∃ j s, D j s = x := by
  obtain ⟨a, ha, hx⟩ := hU.exists_colourSign x
  rw [hx, mul_eq_zero, or_iff_right ha.ne']
  refine ⟨colourSign_eq_zero, ?_⟩
  rintro ⟨j, s, rfl⟩
  exact colourSign_apply j s

/-- **The surfaces between the smoothings** lie over the moving curves. -/
theorem mem_edgeSurface_iff {v u : ι → ZMod 3} (hvu : ∀ i, v i = 0 ∧ u i = 0 ∨ v i = 1 ∧ u i ≠ 2)
    (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : (p, t) ∈ edgeSurface K φ v u ↔
      (planeCurve φ σ U H).equation (edgeTime v u t) (vertProj p) = 0 ∧ p 2 = H (vertProj p) := by
  by_cases hp : vertProj p ∈ ⋃ i, planeChart (φ i) '' closedBall (0 : ℝ × ℝ) 2
  · obtain ⟨i, x, hx, hpx⟩ := mem_iUnion.1 hp
    obtain ⟨r, rfl⟩ := (h.isChartSystem.isCrossingChart i).exists_eq_apply hpx.symm
    rw [hU.iff_turnEquation h _ i (by simpa using hx), h.isChartSystem.mem_edgeSurface_iff]
    rcases hvu i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [edgeTime, if_pos (h1.trans h2.symm), if_pos (h1.trans h2.symm), h1,
        if_neg (by decide), turnEquation_of_ge 1 (by norm_num), sub_self]
    · rw [edgeTime, h1, if_pos rfl]
  · have hp1 : ∀ i, p ∉ φ i '' closedBall 0 1 := by
      rintro i ⟨q, hq, rfl⟩
      refine hp (mem_iUnion.2 ⟨i, (q 1, q 2), ?_,
        ((h.isChartSystem.isCrossingChart i).vertProj_apply q).symm⟩)
      have h2 := fun k => (PiLp.norm_apply_le q k).trans (mem_closedBall_zero_iff.1 hq)
      exact mem_closedBall_zero_iff.2 ((max_le (h2 1) (h2 2)).trans one_le_two)
    have hs : ∀ i, vertProj p ∉ tsupport (planeBend (φ i) (σ i)) := fun i hi => by
      obtain ⟨x, hx, hpx⟩ := (h.isChartSystem.isCrossingChart i).exists_of_mem_tsupport _ hi
      exact hp (mem_iUnion.2 ⟨i, x, ball_subset_closedBall (mem_ball_of_le hx), hpx⟩)
    rw [h.isChartSystem.mem_edgeSurface_iff_of_notMem fun i _ hi =>
        hp1 i (image_mono ball_subset_closedBall hi),
      mem_smoothing_iff_of_notMem _ fun hi => (mem_iUnion.1 hi).elim hp1,
      (planeCurve_eventuallyEq hs _).self_of_nhds, hU.level_eq_zero_iff]
    constructor
    · intro hK
      obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hK
      rw [← h.isProjectionOf.1] at hp ⊢
      exact ⟨⟨j, s, rfl⟩, (hU.height_apply j s hp).symm⟩
    · rintro ⟨⟨j, s, hs⟩, h2⟩
      rw [← hs] at hp h2
      rw [hU.height_apply j s hp] at h2
      rw [eq_of_vertProj_eq_of_apply_two_eq (hs.symm.trans (h.isProjectionOf.1 j s)) h2]
      exact mem_iUnion.2 ⟨j, mem_range_self s⟩

/-- **Where the curves move they lie in the balls.** -/
theorem exists_mem_ball (τ : ι → ℝ) (i : ι) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : vertProj p ∈ tsupport (planeBend (φ i) (σ i)))
    (h0 : (planeCurve φ σ U H).equation τ (vertProj p) = 0) (h2 : p 2 = H (vertProj p)) :
    ∃ q ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, turnEquation 1 (τ i, q) = 0 ∧ φ i q = p := by
  have hi := h.isChartSystem.isCrossingChart i
  obtain ⟨x, hx, hpx⟩ := hi.exists_of_mem_tsupport _ hp
  obtain ⟨r, rfl⟩ := hi.exists_eq_apply hpx.symm
  have hq := (hU.iff_turnEquation h τ i (q := !₂[r, x.1, x.2])
    (ball_subset_closedBall (mem_ball_of_le hx))).1 ⟨h0, h2⟩
  refine ⟨_, mem_ball_zero_iff.2 ?_, hq, rfl⟩
  have h1 : r = chartHeight x := ((turnEquation_one_eq_zero_iff _ _).1 hq).1
  rw [← abs_norm, ← sq_lt_one_iff_abs_lt_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h3 := chartHeight_sq_le x
  rw [← h1] at h3
  simp only [Real.norm_eq_abs, sq_abs]
  show r ^ 2 + x.1 ^ 2 + x.2 ^ 2 < 1
  linarith

/-- The equation is smooth. -/
theorem contDiff_equation : ContDiff ℝ ∞ (Function.uncurry (planeCurve φ σ U H).equation) :=
  (hU.contDiff_level.comp contDiff_snd).add (ContDiff.sum fun i _ => (contDiff_saddleTime.comp
    ((contDiff_apply ℝ ℝ i).comp contDiff_fst)).mul
      (((h.isChartSystem.isCrossingChart i).contDiff_planeBend (σ i)).comp contDiff_snd))

/-- The equation is differentiable at every time. -/
theorem differentiable_equation (τ : ι → ℝ) :
    Differentiable ℝ ((planeCurve φ σ U H).equation τ) :=
  ((hU.contDiff_equation h).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

/-- The differential of the equation in a chart. -/
theorem fderiv_equation (τ : ι → ℝ) (i : ι) {p : ℝ × ℝ} (hp : p ∈ ball (0 : ℝ × ℝ) 2)
    {A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hA : HasFDerivAt (planeChart (φ i)) A p)
    (b : ℝ × ℝ) : fderiv ℝ ((planeCurve φ σ U H).equation τ) (planeChart (φ i) p) (A b) =
      σ i * fderiv ℝ (chartLevel (saddleTime (τ i))) p b := by
  have h1 := ((hU.differentiable_equation h τ _).hasFDerivAt.comp p hA).congr_of_eventuallyEq
    (f₁ := fun p => σ i * chartLevel (saddleTime (τ i)) p) (by
      filter_upwards [isOpen_ball.mem_nhds hp] with q hq
      exact (hU.equation_planeChart h τ i (ball_subset_closedBall hq)).symm)
  exact DFunLike.congr_fun (h1.unique
    (((contDiff_chartLevel _).differentiable (by simp) p).hasFDerivAt.const_mul (σ i))) b

end IsPlaneBase

/-! ### The field on the side -/

/-- A smooth function that is one on the unit ball and zero off the ball of radius two. -/
def sideBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The turn of the field on the side in a chart with the sign `e`. -/
def sideTurn (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (e : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ((1 - e) / 2) • ((sideBump q * (1 - sideBump q)) • fderiv ℝ φ q (EuclideanSpace.single 1 1) -
    (2 * sideBump q) • EuclideanSpace.single 2 1)

/-- A field in space that is upwards except in the balls at the crossings with negative sign: there
it is downwards. -/
def sideField (φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (σ : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 2 1 + ∑ i, Function.extend (φ i) (sideTurn (φ i) (σ i)) 0 p

/-- Far away in a chart the field does not turn. -/
theorem sideTurn_of_le {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (e : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : 2 ≤ ‖q‖) : sideTurn φ e q = 0 := by
  have h0 : sideBump q = 0 := sideBump.zero_of_le_dist (by rwa [dist_zero_right])
  simp [sideTurn, h0]

/-- The turn has compact support. -/
theorem hasCompactSupport_sideTurn (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (e : ℝ) : HasCompactSupport (sideTurn φ e) :=
  HasCompactSupport.intro (isCompact_closedBall 0 2) fun _ hq =>
    sideTurn_of_le e (not_le.1 fun h => hq (mem_closedBall_zero_iff.2 h)).le

/-- The turn is smooth. -/
theorem contDiff_sideTurn {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ContDiff ℝ ∞ φ) (e : ℝ) : ContDiff ℝ ∞ (sideTurn φ e) := by
  have h1 := (contDiff_infty_iff_fderiv.1 hφ).2
  have h2 := sideBump.contDiff (n := ⊤)
  unfold sideTurn
  fun_prop

namespace IsChartSystem

variable (hφ : IsChartSystem K φ)
include hφ

/-- The field on the side is smooth. -/
theorem contDiff_sideField : ContDiff ℝ ∞ (sideField φ σ) :=
  contDiff_const.add (ContDiff.sum fun i _ => Manifold.contDiff_extend_zero
    (Skein.isLocalDiffeomorph_of_preserves (hφ.isCrossingChart i).isOrientedBall.1
      (hφ.isCrossingChart i).isOrientedBall.2.1) (hφ.isCrossingChart i).injective
        (contDiff_sideTurn (contMDiff_iff_contDiff.1 (hφ.isCrossingChart i).isOrientedBall.1) _)
          (hasCompactSupport_sideTurn _ _))

/-- The field on the side in a chart. -/
theorem sideField_apply (i : ι) (q : EuclideanSpace ℝ (Fin 3)) :
    sideField φ σ (φ i q) = EuclideanSpace.single 2 1 + sideTurn (φ i) (σ i) q := by
  rw [sideField, Finset.sum_eq_single i, (hφ.isCrossingChart i).injective.extend_apply]
  · intro j _ hj
    rw [Function.extend_apply']
    · rfl
    · rintro ⟨p, hp⟩
      exact hj (hφ.eq_of_apply_eq hp).1
  · exact fun h => absurd (Finset.mem_univ i) h

omit hφ in
/-- Outside the middle parts of the charts the field is upwards. -/
theorem sideField_of_notMem {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ∀ i, p ∉ φ i '' ball 0 2) (hinj : ∀ i, Function.Injective (φ i)) :
    sideField φ σ p = EuclideanSpace.single 2 1 := by
  rw [sideField, Finset.sum_eq_zero, add_zero]
  intro i _
  by_cases h : ∃ q, φ i q = p
  · obtain ⟨q, rfl⟩ := h
    rw [(hinj i).extend_apply, sideTurn_of_le _ (not_lt.1 fun h => hp i
      (mem_image_of_mem _ (mem_ball_zero_iff.2 h)))]
  · exact Function.extend_apply' _ _ _ h

/-- The horizontal part of the field in a chart. -/
theorem vertProj_sideField (i : ι) (q : EuclideanSpace ℝ (Fin 3)) :
    vertProj (sideField φ σ (φ i q)) = ((1 - σ i) / 2 * (sideBump q * (1 - sideBump q))) •
      vertProj (fderiv ℝ (φ i) q (EuclideanSpace.single 1 1)) := by
  have h0 : vertProjL (EuclideanSpace.single 2 1) = 0 := by
    ext k
    fin_cases k <;> simp [vertProjL_apply, vertProj]
  rw [hφ.sideField_apply, sideTurn, ← vertProjL_apply, map_add, map_smul, map_sub, map_smul,
    map_smul, h0, smul_zero, sub_zero, zero_add, smul_smul, vertProjL_apply]

/-- In the balls the field is vertical. -/
theorem sideField_of_norm_le (i : ι) {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ 1) :
    sideField φ σ (φ i q) = σ i • EuclideanSpace.single 2 1 := by
  have h1 : sideBump q = 1 := sideBump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hq)
  rw [hφ.sideField_apply, sideTurn, h1]
  module

end IsChartSystem

/-! ### The velocity -/

/-- The horizontal part of the velocity is the gradient of the equation after a turn to the
right. -/
theorem planeDet_velocity {κ : Type*} (C : PlaneCurve κ) (τ : κ → ℝ)
    (x w : EuclideanSpace ℝ (Fin 2)) :
    planeDet (vertProj (C.velocity τ x)) w = fderiv ℝ (C.equation τ) x w := by
  have hw : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  rw [hw, map_add, map_smul, map_smul, ← hw]
  simp [planeDet, vertProj, PlaneCurve.velocity]
  ring

namespace IsPlaneBase

variable (h : IsColouredSystem D K c φ σ) (hU : IsPlaneBase D K c φ σ U H)
include h hU

/-- **The curves are regular** except at the saddle points. -/
theorem exists_apply_zero_eq (τ : ι → ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (h0 : (planeCurve φ σ U H).equation τ (vertProj p) = 0) (h2 : p 2 = H (vertProj p))
    (hd : fderiv ℝ ((planeCurve φ σ U H).equation τ) (vertProj p) = 0) :
    ∃ i, φ i 0 = p ∧ τ i = 1 / 2 := by
  by_cases hS : ∃ i, vertProj p ∈ tsupport (planeBend (φ i) (σ i))
  · obtain ⟨i, hi⟩ := hS
    obtain ⟨q, hq, hq0, rfl⟩ := hU.exists_mem_ball h τ i hi h0 h2
    have hc := h.isChartSystem.isCrossingChart i
    have hσ : σ i ≠ 0 := fun h0 => by simpa [h0] using h.sq_eq_one i
    obtain ⟨h3, h4⟩ := (turnEquation_one_eq_zero_iff _ _).1 hq0
    obtain ⟨A, hA, -⟩ := hc.exists_hasStrictFDerivAt_planeChart (q 1, q 2)
    have hqb : (q 1, q 2) ∈ ball (0 : ℝ × ℝ) 2 := by
      have h5 := fun k => (PiLp.norm_apply_le q k).trans_lt (mem_ball_zero_iff.1 hq)
      exact mem_ball_zero_iff.2 ((max_lt (h5 1) (h5 2)).trans one_lt_two)
    have hlev : ∀ b, fderiv ℝ (chartLevel (saddleTime (τ i))) (q 1, q 2) b = 0 := fun b => by
      have h5 := hU.fderiv_equation h τ i hqb hA.hasFDerivAt b
      rw [← hc.vertProj_apply, hd] at h5
      exact (mul_eq_zero.1 h5.symm).resolve_left hσ
    have hq1 : (q 1, q 2) = ((0, 0) : ℝ × ℝ) := by
      by_contra hne
      have h5 := chartHeight_det_pos hne h4
      rw [hlev, hlev, mul_zero, mul_zero, sub_zero] at h5
      exact lt_irrefl _ h5
    rw [hq1] at h3 h4
    refine ⟨i, congrArg (φ i) ?_, saddleTime_eq_zero ?_⟩
    · rw [Prod.mk_inj] at hq1
      ext k
      fin_cases k
      · exact (h3.trans (by simp [chartHeight])).symm
      · exact hq1.1.symm
      · exact hq1.2.symm
    · rw [chartLevel, bend_of_ge (by norm_num)] at h4
      norm_num at h4
      exact h4
  · push Not at hS
    have he := planeCurve_eventuallyEq (U := U) (H := H) hS τ
    rw [he.self_of_nhds, hU.level_eq_zero_iff] at h0
    obtain ⟨j, s, hs⟩ := h0
    rw [he.fderiv_eq, ← hs] at hd
    refine absurd hd (hU.fderiv_ne_zero j s fun i hi => hS i (subset_tsupport _ ?_))
    have hc := h.isChartSystem.isCrossingChart i
    have hσ : σ i ≠ 0 := fun h0 => by simpa [h0] using h.sq_eq_one i
    rw [← hs, ← hi, Function.mem_support, planeBend, hc.injective_planeChart.extend_apply,
      chartBend, bend_of_ge (by norm_num)]
    simpa using hσ

/-- The velocity is nowhere opposite to the field on the side. -/
theorem velocity_ne (τ : ι → ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (h0 : (planeCurve φ σ U H).equation τ (vertProj p) = 0) (h2 : p 2 = H (vertProj p)) {r : ℝ}
    (hr : 0 ≤ r) : (planeCurve φ σ U H).velocity τ (vertProj p) ≠ -(r • sideField φ σ p) := by
  intro he
  have hφ := h.isChartSystem
  have hσ : ∀ i, σ i ≠ 0 := fun i h0 => by simpa [h0] using h.sq_eq_one i
  by_cases hd : fderiv ℝ ((planeCurve φ σ U H).equation τ) (vertProj p) = 0
  · obtain ⟨i, rfl, hτ⟩ := hU.exists_apply_zero_eq h τ h0 h2 hd
    rw [hφ.sideField_of_norm_le i (by simp)] at he
    have h3 : (planeCurve φ σ U H).rate τ (vertProj (φ i 0)) = -(r * σ i) := by
      simpa [PlaneCurve.velocity] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) he
    change ∑ j, deriv saddleTime (τ j) * planeBend (φ j) (σ j) (vertProj (φ i 0)) = _ at h3
    rw [(hφ.isCrossingChart i).vertProj_apply, hφ.sum_planeBend (fun j => deriv saddleTime (τ j)),
      hτ, hasDerivAt_saddleTime_half.deriv, chartBend, bend_of_ge (by norm_num)] at h3
    have h4 : (4 + r) * σ i = 0 := by
      norm_num at h3
      linarith
    exact mul_ne_zero (by linarith) (hσ i) h4
  · have hX : vertProj ((planeCurve φ σ U H).velocity τ (vertProj p)) =
        -(r • vertProj (sideField φ σ p)) := by
      rw [he, ← vertProjL_apply, map_neg, map_smul, vertProjL_apply]
    have hne : vertProj (sideField φ σ p) ≠ 0 := fun h3 => hd <| by
      ext w
      rw [← planeDet_velocity, hX, h3]
      simp [planeDet]
    have hvert : ∀ a : ℝ, vertProj (a • EuclideanSpace.single 2 1) = 0 := fun a => by
      ext k
      fin_cases k <;> simp [vertProj]
    by_cases hp : ∀ i, p ∉ φ i '' ball 0 2
    · refine hne ?_
      rw [IsChartSystem.sideField_of_notMem hp fun i => (hφ.isCrossingChart i).injective]
      simpa using hvert 1
    push Not at hp
    obtain ⟨i, q, hq, rfl⟩ := hp
    have hc := hφ.isCrossingChart i
    have hq1 : 1 ≤ ‖q‖ := by
      by_contra h3
      rw [hφ.sideField_of_norm_le i (not_le.1 h3).le] at hne
      exact hne (hvert _)
    have hqb : (q 1, q 2) ∈ ball (0 : ℝ × ℝ) 2 := by
      have h5 := fun k => (PiLp.norm_apply_le q k).trans_lt (mem_ball_zero_iff.1 hq)
      exact mem_ball_zero_iff.2 (max_lt (h5 1) (h5 2))
    have hray := (turnEquation_eq_zero_iff_of_one_le 1 (τ i) hq1).1
      ((hU.iff_turnEquation h τ i (ball_subset_closedBall hqb)).1 ⟨h0, h2⟩)
    obtain ⟨A, hA, hAv, -⟩ := hc.exists_hasStrictFDerivAt_planeChart (q 1, q 2)
    have hm := hφ.vertProj_sideField (σ := σ) i q
    rw [hAv q (EuclideanSpace.single 1 1) rfl] at hm
    simp only [PiLp.single_apply] at hm
    norm_num at hm
    have hdA : fderiv ℝ ((planeCurve φ σ U H).equation τ) (vertProj (φ i q)) (A (1, 0)) = 0 := by
      have h3 := planeDet_velocity (planeCurve φ σ U H) τ (vertProj (φ i q))
        (vertProj ((planeCurve φ σ U H).velocity τ (vertProj (φ i q))))
      rw [hX, hm, smul_smul, map_neg, map_smul] at h3
      have h4 : ∀ v : EuclideanSpace ℝ (Fin 2), planeDet v v = 0 := fun v => by
        simp [planeDet]
        ring
      rw [h4] at h3
      refine (mul_eq_zero.1 (neg_eq_zero.1 h3.symm)).resolve_left fun h5 => hd ?_
      ext w
      rw [← planeDet_velocity, hX, hm, smul_smul, h5]
      simp [planeDet]
    rw [hc.vertProj_apply] at hdA
    have h3 := (mul_eq_zero.1 ((hU.fderiv_equation h τ i hqb hA.hasFDerivAt (1, 0)).symm.trans
      hdA)).resolve_left (hσ i)
    have h4 : 1 ≤ ‖q‖ ^ 2 := one_le_pow₀ hq1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h4
    simp only [Real.norm_eq_abs, sq_abs, hray.1, hray.2.1] at h4
    rw [fderiv_chartLevel_of_lt _ (by simp only [hray.1, hray.2.1]; linarith)] at h3
    have h5 := hray.1
    rw [show q 1 = 0 by linarith] at h5
    linarith

/-- In a chart the directed smoothing has the larger values of the equation on its left. -/
private theorem apply_leftTurn_pos {v : ι → ZMod 3} {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} {k : Fin m} {s : ℝ}
    (hon : ∀ u, (planeCurve φ σ U H).equation (edgeTime v v 0) (vertProj (L k u)) = 0 ∧
      L k u 2 = H (vertProj (L k u)))
    (hw : vertProj (deriv (L k) s) ≠ 0)
    (hlw : fderiv ℝ ((planeCurve φ σ U H).equation (edgeTime v v 0)) (vertProj (L k s))
      (vertProj (deriv (L k) s)) = 0) {i : ι} (hs : L k s ∈ φ i '' closedBall 0 1)
    (hd : 0 < σ i * deriv (chartCurve (φ i) (L k)) s 0) :
    0 < fderiv ℝ ((planeCurve φ σ U H).equation (edgeTime v v 0)) (vertProj (L k s))
      (leftTurn (vertProj (deriv (L k) s))) := by
  have hi := h.isChartSystem.isCrossingChart i
  have hr : L k s ∈ range (φ i) := image_subset_range _ _ hs
  set q := chartCurve (φ i) (L k) with hq
  have hqs : φ i (q s) = L k s := IsCrossingChart.apply_chartCurve hr
  have hq1 : ‖q s‖ ≤ 1 := by
    obtain ⟨x, hx, hxs⟩ := hs
    rw [hi.injective (hqs.trans hxs.symm)]
    exact mem_closedBall_zero_iff.1 hx
  have hqd := ((hi.contDiffAt_chartCurve (L.contDiff k) hr).differentiableAt (by simp)).hasDerivAt
  rw [← hq] at hqd
  set w := deriv q s with hwdef
  have hqk : ∀ k, HasDerivAt (fun u => q u k) (w k) s := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s hqd
  have hqp := (hqk 1).prodMk (hqk 2)
  have hqb : (q s 1, q s 2) ∈ ball (0 : ℝ × ℝ) 2 := by
    have h5 := fun k => (PiLp.norm_apply_le (q s) k).trans hq1
    exact mem_ball_zero_iff.2 ((max_le (h5 1) (h5 2)).trans_lt one_lt_two)
  -- in the chart the curve lies on the saddle
  have hturn : ∀ᶠ u in 𝓝 s, turnEquation 1 (edgeTime v v 0 i, q u) = 0 := by
    filter_upwards [hqp.continuousAt.eventually (isOpen_ball.mem_nhds hqb),
      hi.eventually_mem_range (L.contDiff k) hr] with u hu hur
    refine (hU.iff_turnEquation h _ i (ball_subset_closedBall hu)).1 ?_
    rw [IsCrossingChart.apply_chartCurve hur]
    exact hon u
  have hw0 : w 0 = fderiv ℝ chartHeight (q s 1, q s 2) (w 1, w 2) :=
    (hqk 0).unique (((contDiff_chartHeight.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      hqp).congr_of_eventuallyEq (hturn.mono fun u hu =>
        ((turnEquation_one_eq_zero_iff _ _).1 hu).1))
  have hlev := ((turnEquation_one_eq_zero_iff _ _).1 hturn.self_of_nhds).2
  obtain ⟨A, hA, hAv, κ, hκ, hdet⟩ := hi.exists_hasStrictFDerivAt_planeChart (q s 1, q s 2)
  have hAw : vertProj (deriv (L k) s) = A (w 1, w 2) := by
    rw [← hAv (q s) w rfl, hi.fderiv_deriv_chartCurve (L.contDiff k) hr]
  have hA' : ∀ b, fderiv ℝ ((planeCurve φ σ U H).equation (edgeTime v v 0)) (vertProj (L k s))
      (A b) = σ i * fderiv ℝ (chartLevel (saddleTime (edgeTime v v 0 i))) (q s 1, q s 2) b :=
    fun b => by
      rw [← hqs, hi.vertProj_apply]
      exact hU.fderiv_equation h _ i hqb hA.hasFDerivAt b
  have hp0 : (q s 1, q s 2) ≠ (0 : ℝ × ℝ) := fun h0 => by
    rw [h0, chartLevel, bend_of_ge (by norm_num)] at hlev
    have h1 : saddleTime (edgeTime v v 0 i) = 0 := by
      norm_num at hlev
      exact hlev
    have h2 := saddleTime_eq_zero h1
    rw [edgeTime, if_pos rfl] at h2
    split_ifs at h2 <;> norm_num at h2
  have hD := chartHeight_det_pos hp0 hlev
  set b := A.symm (leftTurn (vertProj (deriv (L k) s))) with hb
  have hAb : A b = leftTurn (vertProj (deriv (L k) s)) := A.apply_symm_apply _
  have hpos := planeDet_leftTurn hw
  rw [← hAb, hAw, hdet] at hpos
  rw [← hAb, hA']
  rw [hAw, hA'] at hlw
  set F := fderiv ℝ chartHeight (q s 1, q s 2)
  set G := fderiv ℝ (chartLevel (saddleTime (edgeTime v v 0 i))) (q s 1, q s 2)
  have hlin : ∀ (l : ℝ × ℝ →L[ℝ] ℝ) (x : ℝ × ℝ), l x = x.1 * l (1, 0) + x.2 * l (0, 1) :=
    fun l x => by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      simp
  have hσ2 := h.sq_eq_one i
  rw [hlin G] at hlw ⊢
  rw [hlin F] at hw0
  rw [hw0] at hd
  have hlw' : w 1 * G (1, 0) + w 2 * G (0, 1) = 0 :=
    (mul_eq_zero.1 hlw).resolve_left fun h0 => by simp [h0] at hσ2
  have h1 := mul_pos hD ((pos_iff_pos_of_mul_pos hpos).1 hκ)
  refine (pos_iff_pos_of_mul_pos (h1.trans_eq ?_)).1 hd
  dsimp only at hlw' ⊢
  linear_combination -(F (1, 0) * b.1 + F (0, 1) * b.2) * hlw' - (w 1 * F (1, 0) + w 2 * F (0, 1)) *
    (b.1 * G (1, 0) + b.2 * G (0, 1)) * hσ2

/-- **The directed smoothings run along the velocity.** -/
theorem exists_smul_velocity {v : ι → ZMod 3} (hv : ∀ i, v i ≠ 2) {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : L.carrier = smoothing K φ v) {k : Fin m} {s : ℝ} (hd : IsDirectedAt c φ σ (L k) 1 s) :
    ∃ a > (0 : ℝ), vertProj (deriv (L k) s) =
      a • vertProj ((planeCurve φ σ U H).velocity (edgeTime v v 0) (vertProj (L k s))) := by
  have hvv : ∀ i, v i = 0 ∧ v i = 0 ∨ v i = 1 ∧ v i ≠ 2 := fun i =>
    (eq_zero_or_eq_one (hv i)).imp (fun h0 => ⟨h0, h0⟩) fun h0 => ⟨h0, hv i⟩
  have hon : ∀ u, (planeCurve φ σ U H).equation (edgeTime v v 0) (vertProj (L k u)) = 0 ∧
      L k u 2 = H (vertProj (L k u)) := fun u => by
    rw [← hU.mem_edgeSurface_iff h hvv,
      h.isChartSystem.mem_edgeSurface_of_le _ _ (by norm_num), ← hL]
    exact mem_iUnion.2 ⟨k, mem_range_self u⟩
  have hLd := ((L.contDiff k).differentiable (by simp) s).hasDerivAt
  have hγ : HasDerivAt (fun u => vertProj (L k u)) (vertProj (deriv (L k) s)) s :=
    vertProjL.hasFDerivAt.comp_hasDerivAt s hLd
  have hl := (hU.differentiable_equation h (edgeTime v v 0) (vertProj (L k s))).hasFDerivAt
  set l := fderiv ℝ ((planeCurve φ σ U H).equation (edgeTime v v 0)) (vertProj (L k s)) with hldef
  set w := vertProj (deriv (L k) s) with hwdef
  have hlw : l w = 0 := (hl.comp_hasDerivAt s hγ).unique
    ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun u => (hon u).1))
  have hw : w ≠ 0 := fun h0 => L.deriv_ne_zero k s <| by
    refine eq_of_vertProj_eq_of_apply_two_eq (h0.trans ?_) ?_
    · exact vertProjL.map_zero.symm
    · have h2 : HasDerivAt (fun u => L k u 2) (deriv (L k) s 2) s :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hLd
      have h3 := ((hU.contDiff_height.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        hγ).congr_of_eventuallyEq (.of_forall fun u => (hon u).2)
      rw [h2.unique h3, h0, map_zero]
      rfl
  have hl0 : l ≠ 0 := fun h0 => by
    obtain ⟨i, -, hi⟩ := hU.exists_apply_zero_eq h _ (hon s).1 (hon s).2 h0
    rw [edgeTime, if_pos rfl] at hi
    split_ifs at hi <;> norm_num at hi
  have hpos : 0 < l (leftTurn w) := by
    by_cases hs : L k s ∈ ⋃ i, φ i '' closedBall 0 1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hs
      refine hU.apply_leftTurn_pos h hon hw hlw hi ?_
      simpa using hd.2 i (image_subset_range _ _ hi)
    · have h1 := hd.1 hs
      rw [one_smul] at h1
      refine h1.apply_leftTurn_pos hl (hon s).1 ?_ hl0 hlw
      have hx : ∀ i, vertProj (L k s) ∉ tsupport (planeBend (φ i) (σ i)) := fun i hi => by
        obtain ⟨q, hq, -, hqs⟩ := hU.exists_mem_ball h _ i hi (hon s).1 (hon s).2
        exact hs (mem_iUnion.2 ⟨i, q, ball_subset_closedBall hq, hqs⟩)
      filter_upwards [planeCurve_eventuallyEq hx (edgeTime v v 0)] with y hy hcy
      obtain ⟨a, ha, hya⟩ := hU.exists_colourSign y
      rw [hy, hya]
      exact mul_nonneg ha.le (colourSign_nonneg hcy)
  refine ⟨planeDet w (leftTurn w) / l (leftTurn w), div_pos (planeDet_leftTurn hw) hpos, ?_⟩
  have h1 := planeDet_leftTurn_smul w
    (vertProj ((planeCurve φ σ U H).velocity (edgeTime v v 0) (vertProj (L k s))))
  have h2 : ∀ x y : EuclideanSpace ℝ (Fin 2), planeDet x y = -planeDet y x := fun x y => by
    simp only [planeDet]
    ring
  rw [planeDet_velocity, h2 w (vertProj _), planeDet_velocity, hlw, neg_zero, zero_smul,
    add_zero] at h1
  rw [div_eq_inv_mul, mul_smul, h1, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

end IsPlaneBase

/-! ### The model -/

/-- The time function stands still near the two ends. -/
theorem deriv_saddleTime_eq_zero {t : ℝ} (ht : t ≤ 1 / 8 ∨ 7 / 8 ≤ t) : deriv saddleTime t = 0 := by
  have hd := (contDiff_saddleTime.differentiable (by simp) t).hasDerivAt
  rcases ht with ht | ht
  · exact (uniqueDiffWithinAt_Iic t).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const t _ (-1)).congr (fun s hs => saddleTime_of_le (le_trans hs ht))
        (saddleTime_of_le ht))
  · exact (uniqueDiffWithinAt_Ici t).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const t _ 1).congr (fun s hs => saddleTime_of_ge (ht.trans hs))
        (saddleTime_of_ge ht))

/-- Only the times between the two ends count. -/
theorem saddleTime_clamp (t : ℝ) : saddleTime (max (1 / 8) (min (7 / 8) t)) = saddleTime t ∧
    deriv saddleTime (max (1 / 8) (min (7 / 8) t)) = deriv saddleTime t := by
  rcases le_total t (1 / 8) with h0 | h0
  · rw [max_eq_left ((min_le_right _ _).trans h0), saddleTime_of_le le_rfl, saddleTime_of_le h0,
      deriv_saddleTime_eq_zero (Or.inl le_rfl), deriv_saddleTime_eq_zero (Or.inl h0)]
    exact ⟨rfl, rfl⟩
  rcases le_total (7 / 8) t with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by norm_num), saddleTime_of_ge le_rfl, saddleTime_of_ge h1,
      deriv_saddleTime_eq_zero (Or.inr le_rfl), deriv_saddleTime_eq_zero (Or.inr h1)]
    exact ⟨rfl, rfl⟩
  · rw [min_eq_right h1, max_eq_right h0]
    exact ⟨rfl, rfl⟩

/-- The field on the side is nowhere zero. -/
theorem IsColouredSystem.sideField_ne_zero (h : IsColouredSystem D K c φ σ)
    (p : EuclideanSpace ℝ (Fin 3)) : sideField φ σ p ≠ 0 := by
  have hφ := h.isChartSystem
  by_cases hp : ∀ i, p ∉ φ i '' ball 0 2
  · rw [IsChartSystem.sideField_of_notMem hp fun i => (hφ.isCrossingChart i).injective]
    simp
  push Not at hp
  obtain ⟨i, q, -, rfl⟩ := hp
  intro h0
  obtain ⟨A, -, hAv, -⟩ := (hφ.isCrossingChart i).exists_hasStrictFDerivAt_planeChart (q 1, q 2)
  have hm := hφ.vertProj_sideField (σ := σ) i q
  have hA0 : vertProj (fderiv ℝ (φ i) q (EuclideanSpace.single 1 1)) ≠ 0 := by
    rw [hAv q _ rfl, Ne, map_eq_zero_iff _ A.injective]
    simp
  rw [h0, ← vertProjL_apply, map_zero, eq_comm, smul_eq_zero, or_iff_left hA0] at hm
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) ((hφ.sideField_apply i q).symm.trans
    h0)
  rw [sideTurn, smul_sub, smul_smul, hm, zero_smul, zero_sub, smul_smul] at h2
  have h3 : 1 - (1 - σ i) * sideBump q = 0 := by
    refine Eq.trans ?_ h2
    simp
    ring
  have h4 : 1 - sideBump q = 0 := by linear_combination 2 * hm + (1 - sideBump q) * h3
  have h5 : σ i = 0 := by linear_combination h3 - (1 - σ i) * h4
  simpa [h5] using h.sq_eq_one i

/-- **The smoothings and the saddles of a diagram lie over moving curves in the plane.** -/
theorem IsColouredSystem.exists_isPlaneModel (h : IsColouredSystem D K c φ σ) :
    ∃ C side S, IsPlaneModel K c φ σ C side S := by
  obtain ⟨U, H, hU⟩ := h.exists_isPlaneBase
  have hφ := h.isChartSystem
  refine ⟨planeCurve φ σ U H, sideField φ σ, fun i => tsupport (planeBend (φ i) (σ i)), ?_⟩
  refine
    { contDiff_equation := hU.contDiff_equation h
      contDiff_rate := ContDiff.sum fun i _ => ((contDiff_infty_iff_deriv.1
        contDiff_saddleTime).2.comp ((contDiff_apply ℝ ℝ i).comp contDiff_fst)).mul
          (((hφ.isCrossingChart i).contDiff_planeBend (σ i)).comp contDiff_snd)
      contDiff_height := hU.contDiff_height
      contDiff_side := hφ.contDiff_sideField
      exists_far := ?_
      clamp := fun τ => ⟨funext fun x => ?_, funext fun x => ?_⟩
      hasDerivAt := fun v u t x => ?_
      congr := fun τ τ' x hx => ⟨?_, Finset.sum_congr rfl fun i _ => ?_⟩
      isClosed := fun i => isClosed_tsupport _
      mem_ball := fun i τ p hp h0 h2 => ?_
      side_ne_zero := h.sideField_ne_zero
      velocity_ne := fun τ p h0 h2 r hr => hU.velocity_ne h τ h0 h2 hr
      mem_iff := fun v u hvu p t => hU.mem_edgeSurface_iff h hvu p t
      directed := fun v hv m L hL k s hd => hU.exists_smul_velocity h hv hL hd }
  · obtain ⟨R, e, he, hR⟩ := hU.exists_far
    obtain ⟨R₁, -, -, hR₁⟩ := h.exists_norm_lt
    obtain ⟨R₂, hR₂⟩ := (isCompact_iUnion fun i => (isCompact_closedBall
      (0 : EuclideanSpace ℝ (Fin 3)) 2).image
        (hφ.isCrossingChart i).isOrientedBall.1.continuous).isBounded.subset_ball 0
    refine ⟨max R (max R₁ R₂), e, he, fun x hx =>
      ⟨fun τ => ?_, (hR x ((le_max_left _ _).trans hx)).2⟩, fun p hp => ?_⟩
    · have h1 : ∀ i, x ∉ tsupport (planeBend (φ i) (σ i)) := fun i hi => by
        obtain ⟨q, hq, rfl⟩ := (hφ.isCrossingChart i).exists_of_mem_tsupport _ hi
        exact (hR₁ i q (ball_subset_closedBall (mem_ball_of_le hq))).not_ge
          (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
      rw [(planeCurve_eventuallyEq h1 τ).self_of_nhds]
      exact (hR x ((le_max_left _ _).trans hx)).1
    · refine IsChartSystem.sideField_of_notMem (fun i hi => ?_) fun i =>
        (hφ.isCrossingChart i).injective
      have hp' := hR₂ (mem_iUnion.2 ⟨i, image_mono ball_subset_closedBall hi⟩)
      exact (mem_ball_zero_iff.1 hp').not_ge
        (((le_max_right _ _).trans (le_max_right _ _)).trans hp)
  · exact congrArg (U x + ·) (Finset.sum_congr rfl fun i _ => by rw [(saddleTime_clamp (τ i)).1])
  · exact Finset.sum_congr rfl fun i _ => by rw [(saddleTime_clamp (τ i)).2]
  · refine (HasDerivAt.fun_sum fun i _ => ?_).const_add (U x)
    refine HasDerivAt.mul_const ?_ _
    by_cases hi : v i = u i
    · simp only [edgeTime, if_pos hi]
      rw [deriv_saddleTime_eq_zero (by split_ifs <;> norm_num)]
      exact hasDerivAt_const _ _
    · simp only [edgeTime, if_neg hi]
      exact (contDiff_saddleTime.differentiable (by simp) t).hasDerivAt
  · have h1 : ∀ i, ∀ᶠ y in 𝓝 x, saddleTime (τ i) * planeBend (φ i) (σ i) y =
        saddleTime (τ' i) * planeBend (φ i) (σ i) y := fun i => by
      by_cases hi : x ∈ tsupport (planeBend (φ i) (σ i))
      · exact .of_forall fun y => by rw [hx i hi]
      · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hi] with y hy
        rw [hy, Pi.zero_apply, mul_zero, mul_zero]
    filter_upwards [eventually_all.2 h1] with y hy
    exact congrArg (U y + ·) (Finset.sum_congr rfl fun i _ => hy i)
  · by_cases hi : x ∈ tsupport (planeBend (φ i) (σ i))
    · rw [hx i hi]
    · rw [image_eq_zero_of_notMem_tsupport hi, mul_zero, mul_zero]
  · obtain ⟨q, hq, -, hqp⟩ := hU.exists_mem_ball h τ i hp h0 h2
    exact ⟨q, hq, hqp⟩

end FurtherProofs.SingularCube
