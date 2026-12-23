/-
The value of a Chern cocycle on the closed core of a handle, modulo two.
-/
import Canon.Lemmas.Knot.MilnorSublink
import Canon.Lemmas.Lasagna.TwoHandle.ChartExists
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.BallPair
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Parity.AlignedDiscs
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Parity.HandleFrame

/-!
# Space about a component of a framed link

Let a chart `F` of the 3-sphere on `ℝ³` carry a framed closed curve `k` of `ℝ³` to a component of a
framed link.  The differential of `k` on the core is a loop of positive frames of `ℝ³`.  On the
closed core of the handle a Chern cocycle of the 2-handlebody has an even value exactly when this
loop is not null-homotopic.

## Main definitions

* `FurtherNotions.QuadraticCorrection.SpaceChart T j`: the chart and the framed curve.
* `FurtherNotions.QuadraticCorrection.SpaceChart.frames C w`: the frames along a parallel.

## Main results

* `FurtherNotions.QuadraticCorrection.SpaceChart.exists_capValue_eq`: the parity.
-/

open Set Metric Module Function AlgebraicTopology FloerAnalysis FloerAnalysis.LoopSurgery Gauge
  Manifold3.KKT FloerTheory.NegativeDefinite FurtherNotions.SpinSurface
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev V₃ : Type := ℝ × ℂ

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m}

/-- A chart of the 3-sphere on `ℝ³` and a framed closed curve of `ℝ³` that it carries to a component
of a framed link. -/
structure SpaceChart (T : Knot.Tube L) (j : Fin m) where
  /-- The chart of the sphere. -/
  chart : E3 → sphere (0 : E4) 1
  /-- The framed curve. -/
  curve : V₃ → E3
  contMDiff_chart : ContMDiff (𝓡 3) (𝓡 3) ∞ chart
  preserves_chart :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) chart
  contDiff_curve : ContDiff ℝ ∞ curve
  curve_add_two_pi : ∀ t w, curve (t + 2 * π, w) = curve (t, w)
  chart_curve : ∀ t w, ‖w‖ < 1 → chart (curve (t, w)) = T j (t, w)
  det_pos : ∀ p, 0 < ((tubeCoord : E3 →L[ℝ] V₃).comp (fderiv ℝ curve p)).det

namespace SpaceChart

variable {T : Knot.Tube L} {j : Fin m} (C : SpaceChart T j)

/-- The differential of the framed curve. -/
def frame (p : V₃) : posEndo :=
  ⟨(tubeCoord : E3 →L[ℝ] V₃).comp (fderiv ℝ C.curve p), C.det_pos p⟩

/-- Its values. -/
theorem frame_apply (p v : V₃) :
    (C.frame p : V₃ →L[ℝ] V₃) v = tubeCoord (fderiv ℝ C.curve p v) := rfl

/-- It is continuous. -/
theorem continuous_frame : Continuous C.frame :=
  (continuous_const.clm_comp (C.contDiff_curve.continuous_fderiv (by simp))).subtype_mk _

/-- It is periodic. -/
theorem frame_add_two_pi (t : ℝ) (w : ℂ) : C.frame (t + 2 * π, w) = C.frame (t, w) := by
  refine Subtype.ext (congrArg (fun f => (tubeCoord : E3 →L[ℝ] V₃).comp f) ?_)
  have h : C.curve = fun p => C.curve (p + (2 * π, 0)) := funext fun p =>
    ((congrArg C.curve (Prod.ext rfl (add_zero p.2) : p + (2 * π, 0) = (p.1 + 2 * π, p.2))).trans
      (C.curve_add_two_pi p.1 p.2)).symm
  conv_rhs => rw [h]
  rw [fderiv_comp_add_right]
  simp

/-- The frames along a parallel. -/
def frames (w : ℂ) : C(Circle, posEndo) :=
  Knot.circleCurve (fun t => C.frame (t, w)) (C.continuous_frame.comp (by fun_prop)) fun t =>
    C.frame_add_two_pi t w

/-- The frames along two parallels are homotopic. -/
theorem homotopic_frames (w w' : ℂ) : (C.frames w).Homotopic (C.frames w') :=
  Knot.circleCurve_homotopic (fun p => C.frame (p.1, w + p.2 * (w' - w)))
    (C.continuous_frame.comp (by fun_prop)) (fun t s => C.frame_add_two_pi t _) (fun t => by simp)
    fun t => by simp

end SpaceChart

/-- A flat disc of a handle chart and a sphere of the ball off finitely many points. -/
theorem exists_generic {T : Knot.Tube L} {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {oW : Manifold.Orientation (𝓡∂ 4) W} {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : E4 → W}
    {η : Fin m → ℂ × ℂ → W} (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (H : Lasagna.HandleChart oW b η T) (j : Fin m) {P : Set W} (hP : P.Finite) :
    ∃ (ρ : ℝ) (w : ℂ), 1 < ρ ∧ ρ < 2 ∧ ‖w‖ < 1 ∧ (∀ z : ℂ, ‖z‖ < 2 → H j (z, w) ∉ P) ∧
      ∀ x : sphere (0 : E4) 1, b ((2 - ρ) • (x : E4)) ∉ P := by
  have h := isHandleMaps hW
  have h1 : {q ∈ Lasagna.handleDomain | H j q ∈ P}.Finite :=
    .of_injOn (fun q hq => hq.2) (fun q hq q' hq' e => (H.injective' j j q hq.1 q' hq'.1 e).2) hP
  have h2 : {x ∈ closedBall (0 : E4) 1 | b x ∈ P}.Finite :=
    .of_injOn (fun q hq => hq.2) (fun q hq q' hq' e => h.injOn_ball hq.1 hq'.1 e) hP
  obtain ⟨w, hw, hwP⟩ := ((infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds 0 one_pos)).sdiff
    (h1.image Prod.snd)).nonempty
  obtain ⟨ρ, hρ, hρP⟩ := ((Ioo_infinite one_lt_two).sdiff
    (h2.image fun x => 2 - ‖x‖)).nonempty
  refine ⟨ρ, w, hρ.1, hρ.2, mem_ball_zero_iff.1 hw, fun z hz hzP => hwP
    ⟨(z, w), ⟨⟨mem_ball_zero_iff.2 hz, hw⟩, hzP⟩, rfl⟩, fun x hx => hρP ⟨_, ⟨?_, hx⟩, ?_⟩⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 hρ.2.le)]
    linarith [hρ.1]
  · show 2 - ‖(2 - ρ) • (x : E4)‖ = ρ
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (sub_nonneg.2 hρ.2.le)]
    ring

/-- **The parity of the value on the closed core.** -/
theorem SpaceChart.exists_capValue_eq {T : Knot.Tube L} {j : Fin m} (C : SpaceChart T j) {W : Type}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {oW : Manifold.Orientation (𝓡∂ 4) W} {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : E4 → W}
    {η : Fin m → ℂ × ℂ → W} (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {S : AlmostComplexPair oW}
    {ψ : singularCochain W ℚ 2} {ζ : singularCochain S.Pairs ℚ 1}
    (hψ : singularCoboundary ℚ W ℚ 2 ψ = 0) (h : IsPairPrimitive S ψ ζ) :
    ∃ q : ℤ, capValue φ ψ j = q ∧ (Even q ↔ ¬(C.frames 0).Nullhomotopic) := by
  have hm := isHandleMaps hW
  obtain ⟨H⟩ := hm.nonempty_handleChart
  obtain ⟨ρ, w, h1, h2, hw, hH, hb⟩ := exists_generic hW H j S.punctures.finite_toSet
  have hball : ∀ x : sphere (0 : E4) 1, (2 - ρ) • (x : E4) ∈ ball 0 1 := fun x => by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hρz : ∀ z : closedBall (0 : ℂ) 1, ‖(ρ : ℂ) * (z : ℂ)‖ < 2 := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans h1).le]
    exact (mul_le_of_le_one_right (zero_lt_one.trans h1).le
      (mem_closedBall_zero_iff.1 z.2)).trans_lt h2
  -- the flat disc of the chart
  let D' : C(closedBall (0 : ℂ) 1, W) := ⟨fun z => H j (ρ * (z : ℂ), w),
    continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (g := H j)
      (f := fun z : closedBall (0 : ℂ) 1 => ((ρ : ℂ) * (z : ℂ), w))
      (H.isLocalDiffeomorphAt' j _ ⟨mem_ball_zero_iff.2 (hρz z),
        mem_ball_zero_iff.2 hw⟩).contMDiffAt.continuousAt (by fun_prop)⟩
  obtain ⟨A', hA', hA'v⟩ := exists_chartReading hW H C.contMDiff_chart C.preserves_chart
    (C.contDiff_curve.differentiable (by simp)) C.chart_curve h1 h2 hw (C.det_pos _) (D := D')
    fun _ => rfl
  -- the disc of the ball
  obtain ⟨c, hcr⟩ : ∃ c : C(closedBall (0 : ℂ) 1, E3), ∀ θ : ℝ,
      c (discRim (Circle.exp θ)) = C.curve (θ, w) := by
    obtain ⟨c, hc, -⟩ := exists_coneFamily (Y := Unit) ((Knot.circleCurve (fun t => C.curve (t, w))
      (C.contDiff_curve.continuous.comp (by fun_prop)) fun t => C.curve_add_two_pi t w).comp
        ⟨Prod.snd, continuous_snd⟩)
    exact ⟨c.comp ⟨fun z => ((), z), by fun_prop⟩, fun θ => (hc () _).trans
      (Knot.apply_arg_exp_eq (c := fun t => C.curve (t, w)) (fun t => C.curve_add_two_pi t w) θ)⟩
  have hcc : Continuous fun z : closedBall (0 : ℂ) 1 => (2 - ρ) • (C.chart (c z) : E4) :=
    (continuous_subtype_val.comp
      (C.contMDiff_chart.continuous.comp c.continuous)).const_smul (2 - ρ)
  let E : C(closedBall (0 : ℂ) 1, closedBall (0 : E4) 1) :=
    ⟨fun z => ⟨_, ball_subset_closedBall (hball (C.chart (c z)))⟩, hcc.subtype_mk _⟩
  let D : C(closedBall (0 : ℂ) 1, W) := ⟨fun z => b ((2 - ρ) • (C.chart (c z) : E4)),
    hm.continuousOn_ball.comp_continuous hcc fun z => ball_subset_closedBall (hball _)⟩
  have hDE : (ballMap φ).comp E = D := ContinuousMap.ext fun z => (hW.1 (E z)).symm
  have hA : IsTubeReading oW D fun z => ballFrame T b C.chart (2 - ρ, c z) :=
    (isTubeReading_ballFrame hW C.contMDiff_chart C.preserves_chart).comp
      (g := fun z : closedBall (0 : ℂ) 1 => ⟨(2 - ρ, c z), ball_subset_smoothBall T (hball _)⟩)
      (Continuous.subtype_mk (continuous_const.prodMk c.continuous) _)
  have hT : ∀ θ : ℝ, T j (Complex.arg (Circle.exp θ), w) = C.chart (C.curve (θ, w)) := fun θ =>
    (T.apply_arg_exp j θ w).trans (C.chart_curve θ w hw).symm
  have hE : ∀ z : Circle, (E (discRim z) : E4) = (2 - ρ) • (T j (Complex.arg z, w) : E4) := by
    intro z
    rw [← Circle.exp_arg z, hT, ← hcr]
    rfl
  -- the comparison of the frames
  let u : C(Circle, Circle) := ⟨fun z => z ^ (-1 : ℤ), continuous_zpow _⟩
  have hrim : ∀ z, D' (discRim z) = D (discRim z) := fun z => by
    have h3 : ‖(ρ : ℂ) * (z : ℂ)‖ = ρ := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (zero_lt_one.trans h1).le]
    refine (H.eq_radial' j (ρ * (z : ℂ)) w (h3.symm ▸ h1.le) (h3.symm ▸ h2) hw).trans ?_
    rw [h3, Complex.arg_real_mul _ (zero_lt_one.trans h1), ← hE]
    rfl
  have hg : ∀ z v, (A' (discRim z) v : E4) = ballFrame T b C.chart (2 - ρ, c (discRim z))
      (tubeCoord.symm (((C.frames w * turnMap u) z : V₃ →L[ℝ] V₃) (tubeCoord v.1)), v.2) := by
    intro z v
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
    have h3 : C.frames w (Circle.exp θ) = C.frame (θ, w) :=
      Knot.apply_arg_exp_eq (c := fun t => C.frame (t, w)) (fun t => C.frame_add_two_pi t w) θ
    have h4 : u (Circle.exp θ) = Circle.exp (-θ) := (zpow_neg_one _).trans (Circle.exp_neg θ).symm
    have h5 : ((C.frames w * turnMap u) (Circle.exp θ) : V₃ →L[ℝ] V₃) (tubeCoord v.1) =
        tubeCoord (fderiv ℝ C.curve (θ, w) (axisTurn (Circle.exp (-θ)) (tubeCoord v.1))) := by
      rw [← h4, ← frame_apply, ← h3]
      rfl
    rw [h5, hcr, ContinuousLinearEquiv.symm_apply_apply]
    exact hA'v θ v
  obtain ⟨q, hq, hqe⟩ := exists_discValue_sub_of_aligned h hA hA' (fun z => hb _)
    (fun z => hH _ (hρz z)) hrim hg
  refine ⟨q, ?_, ?_⟩
  · rw [capValue_eq_of_chart (R := ℚ) hW H hψ j h1.le h2 hw (D := D') (fun _ => rfl) hE, hDE, hq]
  · rw [← hqe, nullhomotopic_mul_turnMap_iff, Circle.degree_zpow,
      nullhomotopic_congr (C.homotopic_frames w 0)]
    simp

end FurtherNotions.QuadraticCorrection

end
