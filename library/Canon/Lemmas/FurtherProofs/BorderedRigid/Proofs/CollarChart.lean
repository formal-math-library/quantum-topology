/-
Charts at the crossings of the collar with the lower circles.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.ChartTransfer
import Canon.Lemmas.FloerTheory.BorderedPairing.NeckJump
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Represents

/-!
# Crossings on the collar

The ray of each end of an arc crosses the collar of a capped diagram once.  An exponential
coordinate at that point is a positive chart with the lower circles and the collar as axes.  Its
first and its last quarter are the sectors of the diagram beside the end, the other two are on the
side of the cap.

## Main results

* `FurtherProofs.BorderedRigid.right_mem_lower_iff_of_third`: the lower circles near the collar.
* `FurtherProofs.BorderedRigid.exists_straightening_collar`: the chart.
* `FurtherProofs.BorderedRigid.exists_collar_chart`: its quarters, with the circles of the cap
  and the β-circles.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerTheory.BorderedPairing FurtherProofs.BorderedNice
open FloerTheory.BorderedUniqueness.Nice (mem_disc_iff)

noncomputable section

namespace FurtherProofs.BorderedRigid

variable {k : ℕ} {Z : PointedMatchedCircle k} (C : AnalyticBorderedDiagram Z.reverse)
  (G : AnalyticBorderedDiagram Z)

/-- **Outside the radius `1/3`** a point of the diagram is on the lower circles exactly when it
is on the α-curves. -/
theorem right_mem_lower_iff_of_third {y : G.Surface}
    (hy : y ∉ G.endChart.symm '' closedBall 0 (1 / 3)) :
    right C G y ∈ circleSet (lowerCircle C G) ↔ y ∈ G.alphaSet := by
  by_cases hb : y ∈ G.endChart.symm '' ball 0 (1 / 2)
  swap
  · exact right_mem_lower_iff C G hb
  obtain ⟨w, hw, rfl⟩ := hb
  rw [mem_ball_zero_iff] at hw
  have hlo : 1 / 3 < ‖w‖ := not_le.1 fun h => hy ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩
  set r : ℝ := 1 / (16 * ‖w‖) with hr
  have hr1 : r ∈ Ioo (1 / 8 : ℝ) (3 / 16) := by
    constructor
    · rw [hr, lt_div_iff₀ (by linarith)]; linarith
    · rw [hr, div_lt_iff₀ (by linarith)]; linarith
  have hinv : 1 / (16 * r) = ‖w‖ := by rw [hr]; field_simp
  set φ := toIocMod Real.two_pi_pos (-(2 * π)) (-w.arg)
  have hφ : φ ∈ Ioc (-(2 * π)) 0 := by
    have := toIocMod_mem_Ioc Real.two_pi_pos (-(2 * π)) (-w.arg)
    rwa [neg_add_cancel] at this
  have hexp : Complex.exp (((-φ - 2 * π : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((w.arg : ℂ) * Complex.I) := by
    refine Complex.exp_eq_exp_iff_exists_int.2
      ⟨toIocDiv Real.two_pi_pos (-(2 * π)) (-w.arg) - 1, ?_⟩
    rw [show φ = -w.arg - toIocDiv Real.two_pi_pos (-(2 * π)) (-w.arg) • (2 * π) from
      (self_sub_toIocDiv_zsmul Real.two_pi_pos _ _).symm, zsmul_eq_mul]
    push_cast
    ring
  have hneck : neckAt C G r φ = right C G (G.endChart.symm w) := by
    rw [neckAt_eq_right_polar C G ⟨by linarith [hr1.1], by linarith [hr1.2]⟩, hinv, chartPolar,
      hexp, Complex.norm_mul_exp_arg_mul_I]
  constructor
  · intro h
    by_contra hna
    rw [← hneck] at h
    refine neckAt_notMem_lower C G ⟨hr1.1, by linarith [hr1.2]⟩ hφ (fun q hq => hna ?_) h
    have hqr : ((-φ - 2 * π : ℝ)) = G.angle q.rev := by
      rw [hq, neckAngle, bend_of_le hr1.2.le]
      ring
    rw [hqr] at hexp
    refine .inr (mem_iUnion.2 ⟨Z.matching q.rev, ?_⟩)
    have hm := (rayPoint_spec G q.rev (r := ‖w‖) ⟨by linarith, by linarith⟩).2.2.2
    rwa [rayPoint, hexp, Complex.norm_mul_exp_arg_mul_I] at hm
  · intro ha
    have hws : G.endChart.symm w ∈ G.endChart.source :=
      G.endChart.map_target (mem_endChart_target G (by linarith))
    obtain ⟨q, hq⟩ : ∃ q, G.endChart.symm w = rayPoint G q ‖w‖ := by
      rcases ha with (ha | ha) | ha
      · rw [mem_singleton_iff, ← G.endChart.left_inv G.endChart_spec.1, G.endChart_spec.2.1] at ha
        rw [G.endChart.symm.injOn (mem_endChart_target G (by linarith))
          (mem_endChart_target G (by norm_num)) ha, norm_zero] at hlo
        norm_num at hlo
      · obtain ⟨i, s, hs⟩ := mem_iUnion.1 ha
        exact absurd (hs ▸ hws) (alpha_notMem G i s)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 ha
        obtain h0 | ⟨q, -, hq⟩ := (G.arc_rays i w (mem_ball_zero_iff.2 (by linarith))).1 hi
        · rw [h0, norm_zero] at hlo
          norm_num at hlo
        · exact ⟨q, by rw [rayPoint, ← hq]⟩
    have hp := neckPoint_eq_right C G q.rev (r := r) ⟨by linarith [hr1.1], hr1.2.le⟩
    rw [Fin.rev_rev, hinv, ← hq] at hp
    exact hp ▸ FloerTheory.BorderedPairing.neckPoint_mem_lower C G q.rev
      ⟨hr1.1.le, by linarith [hr1.2]⟩

variable {G} in
/-- Angles just above and just below that of an end are in the two sectors beside it. -/
theorem exists_angle_gap (q : Fin (4 * k)) : ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
    InSector G.angle q.castSucc (G.angle q + t) ∧ InSector G.angle q.succ (G.angle q - t) := by
  obtain ⟨hanti, hmem⟩ := G.angle_spec
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), (G.angle q + t ∈ Ioo (-(2 * π)) 0 ∧
      G.angle q - t ∈ Ioo (-(2 * π)) 0) ∧ ∀ q', (q' < q → G.angle q + t < G.angle q') ∧
        (q < q' → G.angle q' < G.angle q - t) := by
    have hadd : Tendsto (fun t : ℝ => G.angle q + t) (𝓝 0) (𝓝 (G.angle q)) :=
      (continuous_const.add continuous_id).tendsto' _ _ (add_zero _)
    have hsub : Tendsto (fun t : ℝ => G.angle q - t) (𝓝 0) (𝓝 (G.angle q)) :=
      (continuous_const.sub continuous_id).tendsto' _ _ (sub_zero _)
    refine ((hadd.eventually (isOpen_Ioo.mem_nhds (hmem q))).and
      (hsub.eventually (isOpen_Ioo.mem_nhds (hmem q)))).and (eventually_all.2 fun q' => ?_)
    refine (eventually_imp_distrib_left.2 fun hq => ?_).and
      (eventually_imp_distrib_left.2 fun hq => ?_)
    · exact hadd.eventually (gt_mem_nhds (hanti hq))
    · exact hsub.eventually (lt_mem_nhds (hanti hq))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ, hδ, fun t ht => ?_⟩
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hball (y := t) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2)
  refine ⟨⟨Ioo_subset_Icc_self h₁, fun q' => ⟨fun hq => (h₃ q').1 hq, fun hq => ?_⟩⟩,
    ⟨Ioo_subset_Icc_self h₂, fun q' => ⟨fun hq => ?_, fun hq => (h₃ q').2 ?_⟩⟩⟩
  · rcases (show q ≤ q' from hq).eq_or_lt with rfl | hlt
    · linarith [ht.1]
    · linarith [(h₃ q').2 hlt, ht.1]
  · rcases (show q' ≤ q from Nat.lt_succ_iff.1 hq).eq_or_lt with rfl | hlt
    · linarith [ht.1]
    · linarith [(h₃ q').1 hlt, ht.1]
  · exact Nat.lt_of_succ_le hq

/-- The exponential coordinate at the point of argument `θ` on the circle of radius `1/2`. -/
def rimPoint (θ : ℝ) (w : ℂ) : G.Surface :=
  G.endChart.symm (Complex.exp w * (Complex.exp ((θ : ℂ) * Complex.I) / 2))

/-- Its radius and argument. -/
theorem rimPoint_eq (θ : ℝ) (w : ℂ) :
    rimPoint G θ w = G.endChart.symm (((Real.exp w.re / 2 : ℝ) : ℂ) *
      Complex.exp (((θ + w.im : ℝ) : ℂ) * Complex.I)) := by
  have h : Complex.exp w = (Real.exp w.re : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  rw [rimPoint, h]
  congr 1
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- A point of the coordinate in the chart, and its radius. -/
theorem norm_rimPoint (θ : ℝ) {w : ℂ} (hw : Real.exp w.re / 2 < 1) :
    rimPoint G θ w ∈ G.endChart.source ∧ ‖G.endChart (rimPoint G θ w)‖ = Real.exp w.re / 2 := by
  have hn : ‖((Real.exp w.re / 2 : ℝ) : ℂ) * Complex.exp (((θ + w.im : ℝ) : ℂ) * Complex.I)‖ =
      Real.exp w.re / 2 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have ht := mem_endChart_target G (hn.trans_lt hw)
  rw [rimPoint_eq, G.endChart.right_inv ht, hn]
  exact ⟨G.endChart.map_target ht, rfl⟩

/-- The identity of the unit disc straightens the axes. -/
theorem isStraightening_ofSet :
    IsStraightening 1 (0 : ℂ) (OpenPartialHomeomorph.ofSet (ball (0 : ℂ) 1) isOpen_ball) where
  target_eq := rfl
  mem_source := mem_ball_self one_pos
  map_self := rfl
  source_subset := subset_univ _
  contDiffOn := contDiffOn_id
  contDiffOn_symm := contDiffOn_id
  det_pos w _ := by
    show 0 < (fderiv ℝ id w).det
    simp [ContinuousLinearMap.det]

/-- The exponential coordinate as a chart into the capped surface. -/
theorem exists_rim (θ : ℝ) : ∃ e : OpenPartialHomeomorph ℂ (GluedSurface C G),
    (∀ w, e w = right C G (rimPoint G θ w)) ∧ (0 : ℂ) ∈ e.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target := by
  set a : ℂ := Complex.exp ((θ : ℂ) * Complex.I) / 2 with hadef
  have ha : a ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) two_ne_zero
  have hna : ‖a‖ = 1 / 2 := by
    rw [hadef, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat]
  set g : OpenPartialHomeomorph ℂ ℂ :=
    Complex.expOpenPartialHomeomorph.trans (Homeomorph.mulRight₀ a ha).toOpenPartialHomeomorph
  have hg : DifferentiableOn ℂ g g.source := fun w _ =>
    (Complex.differentiable_exp.mul_const a w).differentiableWithinAt
  have hg' : DifferentiableOn ℂ g.symm g.target := fun w hw => by
    have hw' : w * a⁻¹ ∈ Complex.slitPlane := hw.2
    exact ((differentiableAt_id.mul_const a⁻¹).clog hw').differentiableWithinAt
  have hr := isPieceOf_right C G
  have hg0 : g 0 = a := by
    show Complex.exp 0 * a = a
    rw [Complex.exp_zero, one_mul]
  refine ⟨(g.trans G.endChart.symm).trans (right C G), fun _ => rfl, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp [g, Complex.expOpenPartialHomeomorph, Real.pi_pos]
  · show g 0 ∈ G.endChart.target
    exact hg0 ▸ mem_endChart_target G (by rw [hna]; norm_num)
  · show G.endChart.symm (g 0) ∈ (right C G).source
    have h := hr.mem_source _ (halfCircle_spec G (Circle.exp θ)).2.2
    rwa [halfCircle, Circle.coe_exp, ← hadef, ← hg0] at h
  · refine hr.holomorphic.comp (G.endChart_spec.2.2.2.2.comp (hg.mdifferentiableOn.mono ?_) ?_) ?_
    · exact fun w hw => hw.1.1
    · exact fun w hw => hw.1.2
    · exact fun w hw => hw.2
  · refine hg'.mdifferentiableOn.comp (G.endChart_spec.2.2.2.1.comp
      (hr.holomorphic_symm.mono ?_) ?_) ?_
    · exact fun w hw => hw.1
    · exact fun w hw => hw.2.1
    · exact fun w hw => hw.2.2

/-- **The chart at the crossing of a ray with the collar.**  The lower circles and a set that is the
collar near the crossing are the axes, and each quarter has points of the exponential coordinate
from that quarter, as close to the crossing as one likes. -/
theorem exists_straightening_collar (q : Fin (4 * k)) {U : Set (GluedSurface C G)}
    (hU : ∀ᶠ z in 𝓝 (collar C G (Circle.exp (G.angle q))), z ∈ U ↔ z ∈ range (collar C G))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ : OpenPartialHomeomorph (GluedSurface C G) ℂ,
      IsStraightening 1 (collar C G (Circle.exp (G.angle q))) Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ circleSet (lowerCircle C G) ↔ (Ψ z).im = 0) ∧
        (z ∈ U ↔ (Ψ z).re = 0)) ∧
      ∀ j, ∃ w ∈ sector j, ‖w‖ < ε ∧
        right C G (rimPoint G (G.angle q) w) ∈ cornerSet (CornerChart.onUniv Ψ) j := by
  obtain ⟨e, he, h0, hd, hd'⟩ := exists_rim C G (G.angle q)
  have he0 : e 0 = collar C G (Circle.exp (G.angle q)) := by
    rw [he, rimPoint, Complex.exp_zero, one_mul, collar, halfCircle, Circle.coe_exp]
  obtain ⟨δ, hδ, hgap⟩ := exists_angle_gap (G := G) q
  have hnear : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ e.source ∧ |w.im| < δ ∧
      Real.exp w.re / 2 ∈ Ioo (1 / 3 : ℝ) 1 ∧ (e w ∈ U ↔ e w ∈ range (collar C G)) ∧ ‖w‖ < ε := by
    have him : Tendsto (fun w : ℂ => |w.im|) (𝓝 0) (𝓝 0) :=
      (continuous_abs.comp Complex.continuous_im).tendsto' _ _ (by simp)
    have hre : Tendsto (fun w : ℂ => Real.exp w.re / 2) (𝓝 0) (𝓝 (1 / 2)) :=
      ((Real.continuous_exp.comp Complex.continuous_re).div_const 2).tendsto' _ _ (by simp)
    have hec : Tendsto e (𝓝 0) (𝓝 (collar C G (Circle.exp (G.angle q)))) :=
      he0 ▸ e.continuousAt h0
    filter_upwards [e.open_source.mem_nhds h0, him.eventually (gt_mem_nhds hδ),
      hre.eventually (isOpen_Ioo.mem_nhds (show (1 / 2 : ℝ) ∈ Ioo (1 / 3 : ℝ) 1 by norm_num)),
      hec.eventually hU, ball_mem_nhds (0 : ℂ) hε] with w h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, mem_ball_zero_iff.1 h₅⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  have hrim := fun w hw => norm_rimPoint G (G.angle q) (hball w hw).2.2.1.2
  have hL : ∀ w ∈ ball (0 : ℂ) η, (e w ∈ circleSet (lowerCircle C G) ↔ w ∈ {w : ℂ | w.im = 0}) := by
    intro w hw
    obtain ⟨-, him, hre, -⟩ := hball w hw
    have hr : Real.exp w.re / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, hre.2⟩
    have hoff : ∀ {j θ}, InSector G.angle j θ → G.endChart.symm (((Real.exp w.re / 2 : ℝ) : ℂ) *
        Complex.exp ((θ : ℂ) * Complex.I)) ∉ G.alphaSet := fun hθ h =>
      (apply_inSector G (n := fun _ => 0) (fun _ _ _ _ => rfl) hr hθ).1 (.inl h)
    rw [he, right_mem_lower_iff_of_third, rimPoint_eq, mem_ofPred_eq]
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases lt_trichotomy w.im 0 with hlt | h0 | hlt
        · refine absurd h (hoff (j := q.succ) ?_)
          have := (hgap (-w.im) ⟨neg_pos.2 hlt, abs_of_neg hlt ▸ him⟩).2
          rwa [sub_neg_eq_add] at this
        · exact h0
        · exact absurd h (hoff (hgap w.im ⟨hlt, abs_of_pos hlt ▸ him⟩).1)
      · rw [h, add_zero]
        exact .inr (mem_iUnion.2 ⟨_, (rayPoint_spec G q hr).2.2.2⟩)
    · rw [mem_disc_iff G (hrim w hw).1 (by norm_num), (hrim w hw).2, not_le]
      exact hre.1
  have hB : ∀ w ∈ ball (0 : ℂ) η, (e w ∈ U ↔ w ∈ {w : ℂ | w.re = 0}) := by
    intro w hw
    obtain ⟨-, -, hre, hiff, -⟩ := hball w hw
    rw [hiff, he, mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu⟩
      have h := congrArg (‖G.endChart ·‖) ((right C G).injOn (mem_piece' C G
        (halfCircle_spec G u).2.2) ?_ hu)
      · simp only [(halfCircle_spec G u).2.1, norm_half, (hrim w hw).2] at h
        exact (Real.exp_eq_one_iff _).1 (by linarith)
      · rw [right_source, mem_compl_iff, mem_disc_iff G (hrim w hw).1 (by norm_num), (hrim w hw).2,
          not_le]
        linarith [hre.1]
    · intro h
      refine ⟨Circle.exp (G.angle q + w.im), ?_⟩
      rw [collar, halfCircle, rimPoint_eq, h, Real.exp_zero, Circle.coe_exp]
      congr 2
      push_cast
      ring
  obtain ⟨Ψ, hΨ, hax, hq⟩ := exists_straightening_image e hd hd' isOpen_ball
    (fun w hw => (hball w hw).1) hL hB (mem_ball_self hη) isStraightening_ofSet
    (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩)
  refine ⟨Ψ, he0 ▸ hΨ, hax, fun j => ?_⟩
  obtain ⟨_, ⟨⟨w, hw, rfl⟩, hwO⟩, hmem⟩ := hq j
  exact ⟨w, hw, (hball w hwO).2.2.2.2, he w ▸ hmem⟩

variable {C G} {γ : Fin C.genus → Circle → GluedSurface C G}

/-- Near the collar the circles of the cap and a closed set on the side of the diagram are the
collar. -/
theorem eventually_mem_upper_iff (hγ : IsCapSystem C G γ) {B : Set (GluedSurface C G)}
    (hB : IsClosed B) (hBo : B ⊆ outer C G) (u : Circle) :
    ∀ᶠ z in 𝓝 (collar C G u), z ∈ (⋃ l, range (γ l)) ∪ B ↔ z ∈ range (collar C G) := by
  obtain ⟨l₀, hl₀, hl⟩ := hγ.exists_collar
  have h : ∀ᶠ z in 𝓝 (collar C G u), ∀ l, l ≠ l₀ → z ∉ range (γ l) := by
    refine eventually_all.2 fun l => eventually_imp_distrib_left.2 fun hne => ?_
    refine (isCompact_range (hγ.isSmoothEmbedding l).isEmbedding.continuous).isClosed.isOpen_compl
      |>.mem_nhds ?_
    rintro ⟨t, ht⟩
    exact hl l hne t (ht ▸ .inr (mem_range_self u))
  filter_upwards [h, hB.isOpen_compl.mem_nhds fun hu => collar_notMem_outer C G u (hBo hu)]
    with z hz hzB
  refine ⟨?_, fun hz' => .inl (hγ.range_collar_subset hz')⟩
  rintro (hz' | hz')
  · obtain ⟨l, hlz⟩ := mem_iUnion.1 hz'
    by_cases hne : l = l₀
    · rwa [hne, hl₀] at hlz
    · exact absurd hlz (hz l hne)
  · exact absurd hz' hzB

/-- **The quarters at a crossing of the collar**, with the circles of the cap and a closed set on
the side of the diagram: the sectors beside the end, close to the puncture, and two quarters on the
side of the cap. -/
theorem exists_collar_chart_of_isClosed {ρ : ℝ} (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1)
    (hγ : IsCapSystem C G γ) {B : Set (GluedSurface C G)} (hB : IsClosed B) (hBo : B ⊆ outer C G)
    (q : Fin (4 * k)) {η : ℝ} (hη : 0 < η) : ∃ Ψ : OpenPartialHomeomorph (GluedSurface C G) ℂ,
      IsStraightening 1 (collar C G (Circle.exp (G.angle q))) Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ circleSet (lowerCircle C G) ↔ (Ψ z).im = 0) ∧
        (z ∈ (⋃ l, range (γ l)) ∪ B ↔ (Ψ z).re = 0)) ∧
      (∃ t ∈ Ioo (0 : ℝ) η, ∃ θ : ℝ, InSector G.angle q.castSucc θ ∧
        sideMap C G hρ (G.endChart.symm ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∈
          cornerSet (CornerChart.onUniv Ψ) 0) ∧
      (∃ y ∉ outer C G, y ∈ cornerSet (CornerChart.onUniv Ψ) 1) ∧
      (∃ y ∉ outer C G, y ∈ cornerSet (CornerChart.onUniv Ψ) 2) ∧
      ∃ t ∈ Ioo (0 : ℝ) η, ∃ θ : ℝ, InSector G.angle q.succ θ ∧
        sideMap C G hρ (G.endChart.symm ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∈
          cornerSet (CornerChart.onUniv Ψ) 3 := by
  obtain ⟨δ, hδ, hgap⟩ := exists_angle_gap (G := G) q
  have hre : Tendsto (fun w : ℂ => Real.exp w.re / 2) (𝓝 0) (𝓝 (1 / 2)) :=
    ((Real.continuous_exp.comp Complex.continuous_re).div_const 2).tendsto' _ _ (by simp)
  have hρ' : 0 < ρ - 1 / 2 := by linarith [hρ.1]
  have hr : 0 < ρ / (ρ - 1 / 2) := div_pos (by linarith) hρ'
  set r := min ρ (1 / 2 + η / (ρ / (ρ - 1 / 2)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hre.eventually (isOpen_Ioo.mem_nhds (show (1 / 2 : ℝ) ∈ Ioo (1 / 3) r from
      ⟨by norm_num, lt_min hρ.1 (lt_add_of_pos_right _ (div_pos hη hr))⟩)))
  obtain ⟨Ψ, hΨ, hax, hq⟩ := exists_straightening_collar C G q
    (eventually_mem_upper_iff hγ hB hBo _) (lt_min hε hδ)
  have hsmall : ∀ {w : ℂ}, ‖w‖ < min ε δ →
      Real.exp w.re / 2 ∈ Ioo (1 / 3) r ∧ |w.im| < δ := fun {w} hw =>
    ⟨hball w (mem_ball_zero_iff.2 (hw.trans_le (min_le_left _ _))),
      (Complex.abs_im_le_norm w).trans_lt (hw.trans_le (min_le_right _ _))⟩
  -- a point of the diagram beyond the collar comes from a point of the same argument
  have hout : ∀ {w : ℂ}, 0 < w.re → ‖w‖ < min ε δ → ∃ t ∈ Ioo (0 : ℝ) η,
      sideMap C G hρ (G.endChart.symm ((t : ℂ) *
        Complex.exp (((G.angle q + w.im : ℝ) : ℂ) * Complex.I))) =
          right C G (rimPoint G (G.angle q) w) := fun {w} hw hn => by
    have h1 : 1 < Real.exp w.re := Real.one_lt_exp_iff.2 hw
    obtain ⟨hwρ, hwη⟩ := lt_min_iff.1 (hsmall hn).1.2
    have h0 : 0 < (Real.exp w.re / 2 - 1 / 2) * (ρ / (ρ - 1 / 2)) := mul_pos (by linarith) hr
    have hlt : (Real.exp w.re / 2 - 1 / 2) * (ρ / (ρ - 1 / 2)) ≤ ρ := by
      rw [← mul_div_assoc, div_le_iff₀ hρ', mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine ⟨_, ⟨h0, (lt_div_iff₀ hr).1 (by linarith)⟩, ?_⟩
    rw [sideMap_polar C G hρ ⟨h0, hlt⟩ (Complex.norm_exp_ofReal_mul_I _), rimPoint_eq, mul_assoc,
      div_mul_div_cancel₀ hρ'.ne', div_self (by linarith), mul_one, add_sub_cancel]
  have hin : ∀ {w : ℂ}, w.re < 0 → ‖w‖ < min ε δ →
      right C G (rimPoint G (G.angle q) w) ∉ outer C G := fun {w} hw hn ho => by
    obtain ⟨hs, hnorm⟩ := norm_rimPoint G (G.angle q) ((hsmall hn).1.2.trans_le
      ((min_le_left _ _).trans hρ.2.le))
    refine (right_mem_outer_iff C G ?_).1 ho ((mem_disc_iff G hs (by norm_num)).2 ?_)
    · rw [right_source, mem_compl_iff, mem_disc_iff G hs (by norm_num), hnorm, not_le]
      linarith [(hsmall hn).1.1]
    · linarith [Real.exp_lt_one_iff.2 hw]
  refine ⟨Ψ, hΨ, hax, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, hw, hwε, hmem⟩ := hq 0
    obtain ⟨-, hre, him⟩ := (mem_sector_zero_iff w).1 hw
    obtain ⟨t, ht, he⟩ := hout hre hwε
    exact ⟨t, ht, _, (hgap _ ⟨him, abs_of_pos him ▸ (hsmall hwε).2⟩).1, he ▸ hmem⟩
  · obtain ⟨w, hw, hwε, hmem⟩ := hq 1
    exact ⟨_, hin ((mem_sector_one_iff w).1 hw).2.1 hwε, hmem⟩
  · obtain ⟨w, hw, hwε, hmem⟩ := hq 2
    exact ⟨_, hin ((mem_sector_two_iff w).1 hw).2.1 hwε, hmem⟩
  · obtain ⟨w, hw, hwε, hmem⟩ := hq 3
    obtain ⟨-, hre, him⟩ := (mem_sector_three_iff w).1 hw
    obtain ⟨t, ht, he⟩ := hout hre hwε
    have h := (hgap _ ⟨neg_pos.2 him, abs_of_neg him ▸ (hsmall hwε).2⟩).2
    rw [sub_neg_eq_add] at h
    exact ⟨t, ht, _, h, he ▸ hmem⟩

/-- **The quarters at a crossing of the collar**, with the circles of the cap and the β-circles. -/
theorem exists_collar_chart {γ : Fin C.genus → Circle → Capped C G} {ρ : ℝ}
    (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) (hγ : IsCapSystem C G γ) (q : Fin (4 * k)) :
    ∃ Ψ : OpenPartialHomeomorph (Capped C G) ℂ,
      IsStraightening 1 (collar C G (Circle.exp (G.angle q))) Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ circleSet (lowerCircle C G) ↔ (Ψ z).im = 0) ∧
        (z ∈ (⋃ l, range (γ l)) ∪ ⋃ j, range (betaFamily C G j) ↔ (Ψ z).re = 0)) ∧
      (∃ t ∈ Ioo (0 : ℝ) 1, ∃ θ : ℝ, InSector G.angle q.castSucc θ ∧
        sideMap C G hρ (G.endChart.symm ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∈
          cornerSet (CornerChart.onUniv Ψ) 0) ∧
      (∃ y ∉ outer C G, y ∈ cornerSet (CornerChart.onUniv Ψ) 1) ∧
      (∃ y ∉ outer C G, y ∈ cornerSet (CornerChart.onUniv Ψ) 2) ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, ∃ θ : ℝ, InSector G.angle q.succ θ ∧
        sideMap C G hρ (G.endChart.symm ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∈
          cornerSet (CornerChart.onUniv Ψ) 3 :=
  exists_collar_chart_of_isClosed hρ hγ (isClosed_iUnion_of_finite fun j =>
    (isCompact_range ((isFreeSystem_betaFamily hγ).isSmoothEmbedding j).isEmbedding.continuous
      ).isClosed) (iUnion_subset fun j => range_subset_iff.2
        ((isFreeSystem_betaFamily hγ).mem_outer j)) q one_pos

end FurtherProofs.BorderedRigid
