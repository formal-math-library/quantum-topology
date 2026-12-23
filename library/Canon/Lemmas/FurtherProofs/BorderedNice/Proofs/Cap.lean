/-
Bordered diagrams capped by a diagram of the reversed circle.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Connectivity
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.RadialShift

/-!
# Capping a bordered diagram

A bordered diagram is glued to a diagram of the reversed pointed matched circle, the cap.  A circle
in the neck, the collar, cuts the closed surface into the outside of the closed disc of radius
`1/2` at the puncture of the diagram and the side of the cap.  The collar crosses the lower
circles transversely, and off them the side of the diagram is connected.

## Main definitions

* `FurtherProofs.BorderedNice.collar`, `FurtherProofs.BorderedNice.outer`: the circle in the
  neck and the side of the diagram.

## Main results

* `FurtherProofs.BorderedNice.crosses_collar`: the collar crosses the lower circles.
* `FurtherProofs.BorderedNice.isPreconnected_outer_diff`: off them the side of the diagram is
  connected.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate Complex
open Set Filter Metric HeegaardFloer Manifold3 BoundaryCoordinates BorderedFloer
open BorderedFloer.Gluing FloerTheory.BorderedUniqueness.Nice

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace FurtherProofs.BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} (C : AnalyticBorderedDiagram Z.reverse)
  (H : AnalyticBorderedDiagram Z)

/-- The circle of radius `1/2` at the puncture. -/
def halfCircle (u : Circle) : H.Surface :=
  H.endChart.symm ((u : ℂ) / 2)

/-- That circle in the capped surface. -/
def collar (u : Circle) : GluedSurface C H :=
  right C H (halfCircle H u)

/-- The side of the diagram in the capped surface. -/
def outer : Set (GluedSurface C H) :=
  right C H '' (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ

/-- The side of the cap. -/
def capSide : Set (GluedSurface C H) :=
  (outer C H ∪ range (collar C H))ᶜ

/-- The norm of half a point of the circle. -/
theorem norm_half (u : Circle) : ‖(u : ℂ) / 2‖ = 1 / 2 := by
  rw [norm_div, Circle.norm_coe, Complex.norm_ofNat]

/-- The circle of radius `1/2` is in the chart, outside the open disc of that radius. -/
theorem halfCircle_spec (u : Circle) : halfCircle H u ∈ H.endChart.source ∧
    H.endChart (halfCircle H u) = (u : ℂ) / 2 ∧
      halfCircle H u ∉ H.endChart.symm '' ball 0 (1 / 2) := by
  have ht := mem_endChart_target H (z := (u : ℂ) / 2) (by rw [norm_half]; norm_num)
  refine ⟨H.endChart.map_target ht, H.endChart.right_inv ht, ?_⟩
  rintro ⟨w, hw, he⟩
  rw [mem_ball_zero_iff] at hw
  rw [H.endChart.symm.injOn (mem_endChart_target H (hw.trans (by norm_num))) ht he,
    norm_half] at hw
  exact lt_irrefl _ hw

/-- The points outside the closed disc are in the second piece. -/
theorem outside_subset_source :
    (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ ⊆ (right C H).source := fun _ hy =>
  mem_piece' C H fun h => hy (image_mono ball_subset_closedBall h)

/-- The side of the diagram is open. -/
theorem isOpen_outer : IsOpen (outer C H) :=
  (right C H).isOpen_image_of_subset_source (isClosed_disc H (by norm_num)).isOpen_compl
    (outside_subset_source C H)

/-- A point of the second piece is on the side of the diagram exactly when it is outside the
closed disc. -/
theorem right_mem_outer_iff {y : H.Surface} (hy : y ∈ (right C H).source) :
    right C H y ∈ outer C H ↔ y ∈ (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ :=
  ⟨fun ⟨_, hx, he⟩ => (right C H).injOn (outside_subset_source C H hx) hy he ▸ hx,
    fun h => ⟨y, h, rfl⟩⟩

/-- The collar is off the side of the diagram. -/
theorem collar_notMem_outer (u : Circle) : collar C H u ∉ outer C H := fun h =>
  (right_mem_outer_iff C H (mem_piece' C H (halfCircle_spec H u).2.2)).1 h
    ⟨_, mem_closedBall_zero_iff.2 (norm_half u).le, rfl⟩

/-- A point of the second diagram outside the open disc is on its side or on the collar. -/
theorem right_mem_outer_or_collar {y : H.Surface}
    (hy : y ∉ H.endChart.symm '' ball 0 (1 / 2)) :
    right C H y ∈ outer C H ∪ range (collar C H) := by
  by_cases hd : y ∈ H.endChart.symm '' closedBall 0 (1 / 2)
  · obtain ⟨z, hz, rfl⟩ := hd
    have hn : ‖z‖ = 1 / 2 := le_antisymm (mem_closedBall_zero_iff.1 hz)
      (not_lt.1 fun h => hy ⟨z, mem_ball_zero_iff.2 h, rfl⟩)
    refine .inr ⟨⟨2 * z, by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        norm_mul, Complex.norm_ofNat, hn]
      norm_num⟩, ?_⟩
    simp [collar, halfCircle]
  · exact .inl ⟨y, hd, rfl⟩

/-- A point of the first piece on the far side of the radius `1/8` is on the side of the cap. -/
theorem left_mem_capSide {x : C.Surface} (hx : x ∈ (left C H).source)
    (hz : ∀ z : ℂ, ‖z‖ < 1 → x = C.endChart.symm z → 1 / 8 < ‖z‖) :
    left C H x ∈ capSide C H := by
  have key : ∀ y ∉ H.endChart.symm '' ball 0 (1 / 2), left C H x ≠ right C H y := by
    intro y hy h
    obtain ⟨z, h1, h2, hxz, rfl⟩ :=
      (left_eq_right_iff C H hx (mem_piece' C H hy)).1 h
    have h8 := hz z h2 hxz
    refine hy ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_lt_iff₀ (by linarith)]
    linarith
  rintro (⟨y, hy, he⟩ | ⟨u, he⟩)
  · exact key y (fun h => hy (image_mono ball_subset_closedBall h)) he.symm
  · exact key _ (halfCircle_spec H u).2.2 he.symm

/-- The outside of the disc of the cap is on its side. -/
theorem left_outside_mem_capSide {x : C.Surface}
    (hx : x ∉ C.endChart.symm '' ball 0 (1 / 2)) : left C H x ∈ capSide C H :=
  left_mem_capSide C H (mem_piece C H hx) fun z _ he => by
    have : 1 / 2 ≤ ‖z‖ := not_lt.1 fun h => hx ⟨z, mem_ball_zero_iff.2 h, he.symm⟩
    linarith

/-- The closure of the side of the diagram adds at most the collar. -/
theorem closure_outer_subset : closure (outer C H) ⊆ outer C H ∪ range (collar C H) := by
  have hopen : IsOpen (H.endChart.symm '' ball 0 (1 / 2)) :=
    H.endChart.symm.isOpen_image_of_subset_source isOpen_ball (by
      rw [OpenPartialHomeomorph.symm_source, H.endChart_spec.2.2.1]
      exact ball_subset_ball (by norm_num))
  have hcl : IsClosed (right C H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ) :=
    (hopen.isClosed_compl.isCompact.image_of_continuousOn
      ((right C H).continuousOn.mono fun _ hy => mem_piece' C H hy)).isClosed
  refine (closure_minimal (image_mono ?_) hcl).trans ?_
  · exact compl_subset_compl.2 (image_mono ball_subset_closedBall)
  · rintro _ ⟨y, hy, rfl⟩
    exact right_mem_outer_or_collar C H hy

/-- Off the lower circles the side of the diagram is connected. -/
theorem isPreconnected_outer_diff :
    IsPreconnected (outer C H \ circleSet (lowerCircle C H)) := by
  have hU : IsPreconnected ({H.puncture} ∪ H.alphaSet)ᶜ := by
    rw [union_eq_right.2 (singleton_subset_iff.2 (.inl (.inl rfl)))]
    exact H.connected.1.isPreconnected
  have h : right C H '' ((H.endChart.symm '' closedBall 0 (1 / 2))ᶜ \ H.alphaSet) =
      outer C H \ circleSet (lowerCircle C H) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨y, ⟨hy, hA⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, fun hL => hA ((right_mem_lower_iff C H
        fun h => hy (image_mono ball_subset_closedBall h)).1 hL)⟩
    · rintro _ ⟨⟨y, hy, rfl⟩, hL⟩
      exact ⟨y, ⟨hy, fun hA => hL ((right_mem_lower_iff C H
        fun h => hy (image_mono ball_subset_closedBall h)).2 hA)⟩, rfl⟩
  rw [← h]
  exact (isPreconnected_outer H (alphaSet_radial H) hU).image _
    ((right C H).continuousOn.mono fun _ hy => outside_subset_source C H hy.1)

/-- The velocity of the circle of radius `1/2` in the chart. -/
theorem velocity_half (u : Circle) :
    velocity (fun v : Circle => (v : ℂ) / 2) u = Complex.I * u / 2 := by
  have hd : HasDerivAt (fun θ : ℝ => (u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / 2)
      ((u : ℂ) * (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (1 * Complex.I)) / 2) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp.const_mul _).div_const _
  simp only [velocity, chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq, Circle.coe_mul,
    Circle.coe_exp]
  rw [hd.deriv]
  simp [mul_comm]

/-- The circle of radius `1/2` is smooth, and its velocity does not vanish. -/
theorem halfCircle_regular (u : Circle) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (halfCircle H) u ∧ velocity (halfCircle H) u ≠ 0 ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => halfCircle H (Circle.exp θ) := by
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun v : Circle => (v : ℂ) / 2 :=
    ((contDiff_id.div_const (2 : ℂ)).contMDiff).comp contMDiff_coe_sphere
  have hcc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (halfCircle H) :=
    (contMDiffOn_endChart H).2.comp_contMDiff hc fun v =>
      mem_endChart_target H (by rw [norm_half]; norm_num)
  obtain ⟨a, ha, hm⟩ := exists_mul_velocity_comp H.endChart.symm H.endChart_spec.2.2.2.2
    H.endChart_spec.2.2.2.1 (x := (u : ℂ) / 2)
    (mem_endChart_target H (by rw [norm_half]; norm_num))
  refine ⟨hcc u, ?_, hcc.comp (contMDiff_circleExp.of_le le_top)⟩
  rw [show halfCircle H = H.endChart.symm ∘ fun v : Circle => (v : ℂ) / 2 from rfl,
    hm _ u rfl (hc u), velocity_half]
  exact mul_ne_zero ha (div_ne_zero (mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero u))
    two_ne_zero)

/-- The collar is a smoothly embedded circle. -/
theorem isSmoothEmbedding_collar :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (collar C H) := by
  have hs : ∀ u, halfCircle H u ∈ (right C H).source := fun u =>
    mem_piece' C H (halfCircle_spec H u).2.2
  refine FloerAnalysis.Stab.isSmoothEmbedding_comp_piece (right C H)
    ConformalSewing.contMDiffOn_toRight_symm hs (fun u v h => ?_)
    (halfCircle_regular H 1).2.2 fun u => ?_
  · have := congrArg H.endChart h
    rw [(halfCircle_spec H u).2.1, (halfCircle_spec H v).2.1] at this
    exact Subtype.ext (div_left_inj' two_ne_zero |>.1 this)
  · obtain ⟨a, ha, hm⟩ := exists_mul_velocity_comp (right C H)
      (ConformalSewing.contMDiffOn_toRight_symm.mdifferentiableOn (by simp))
      (ConformalSewing.contMDiffOn_toRight.mdifferentiableOn (by simp)) (hs u)
    rw [hm _ u rfl (halfCircle_regular H u).1]
    exact mul_ne_zero ha (halfCircle_regular H u).2.1

/-- An arc crosses the circle of radius `1/2` at right angles. -/
theorem arc_crosses_halfCircle {i : Fin (2 * k)} {u t : Circle}
    (h : H.arc i u = halfCircle H t) :
    (conj (velocity (H.arc i) u) * velocity (halfCircle H) t).im ≠ 0 := by
  obtain ⟨hsrc, hval, -⟩ := halfCircle_spec H t
  have hu : u ≠ 1 := fun e => by
    rw [e, (H.arc_spec.1 i).2.1] at h
    rw [← h, H.endChart_spec.2.1] at hval
    exact div_ne_zero (Circle.coe_ne_zero t) two_ne_zero hval.symm
  obtain ⟨hsm, hv⟩ := (H.arc_spec.1 i).2.2.1 u hu
  obtain ⟨a, ha, hm⟩ := exists_mul_velocity_comp H.endChart H.endChart_spec.2.2.2.1
    H.endChart_spec.2.2.2.2 hsrc
  have hvc := hm _ u h hsm
  have hvt : velocity (fun v : Circle => (v : ℂ) / 2) t = a * velocity (halfCircle H) t := by
    rw [← hm _ t rfl (halfCircle_regular H t).1]
    exact congrArg (velocity · t) (funext fun v => (halfCircle_spec H v).2.1.symm)
  have hg : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (H.endChart ∘ H.arc i) u :=
    ((contMDiffOn_endChart H).1.contMDiffAt
      (H.endChart.open_source.mem_nhds (h ▸ hsrc))).comp u hsm
  have hd := hasDerivAt_velocity hg
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq, Function.comp_apply,
    hvc] at hd
  -- the coordinate stays on the radius through `t`
  have hline : ∀ᶠ w in 𝓝 u, (conj (t : ℂ) * H.endChart (H.arc i w)).im = 0 := by
    have hother : ∀ᶠ z in 𝓝 ((t : ℂ) / 2), ∀ q : Fin (4 * k),
        Complex.exp ((H.angle q : ℂ) * Complex.I) ≠ t →
          z ≠ (‖z‖ : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) := by
      refine eventually_all.2 fun q => ?_
      by_cases hq : Complex.exp ((H.angle q : ℂ) * Complex.I) = t
      · exact Eventually.of_forall fun _ h' => absurd hq h'
      have hc : Continuous fun z : ℂ => (‖z‖ : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) := by
        fun_prop
      have hne : (t : ℂ) / 2 ≠ (‖(t : ℂ) / 2‖ : ℂ) *
          Complex.exp ((H.angle q : ℂ) * Complex.I) := ?_
      · filter_upwards [(isOpen_ne_fun continuous_id hc).mem_nhds hne] with z hz _ using hz
      rw [norm_half]
      intro he
      exact hq (by linear_combination (2 : ℂ) * (show (t : ℂ) / 2 =
        (1 / 2 : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) by simpa using he).symm)
    have htend : Tendsto (H.endChart ∘ H.arc i) (𝓝 u) (𝓝 ((t : ℂ) / 2)) := by
      simpa [h, hval] using hg.continuousAt.tendsto
    filter_upwards [htend.eventually hother, hsm.continuousAt.eventually
      (H.endChart.open_source.mem_nhds (h ▸ hsrc))] with w hw hws
    have hball : H.endChart (H.arc i w) ∈ ball (0 : ℂ) 1 :=
      H.endChart_spec.2.2.1 ▸ H.endChart.map_source hws
    rcases (H.arc_rays i _ hball).1 (by rw [H.endChart.left_inv hws]; exact mem_range_self w) with
      hz | ⟨q, -, hz⟩
    · rw [hz, mul_zero, Complex.zero_im]
    · by_cases hq : Complex.exp ((H.angle q : ℂ) * Complex.I) = t
      · rw [hz, hq, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe]
        simp
      · exact absurd hz (hw q hq)
  have h0 : (conj (t : ℂ) * (a * velocity (H.arc i) u)).im = 0 := by
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd.const_mul (conj (t : ℂ)))
    have h2 : HasDerivAt (fun θ : ℝ => (conj (t : ℂ) *
        H.endChart (H.arc i (u * Circle.exp θ))).im) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      exact ((continuous_const.mul Circle.exp.continuous).tendsto' 0 u (by simp)).eventually
        hline
    simpa using h1.unique h2
  set v := velocity (H.arc i) u
  intro him
  have key : (conj (a * v) * velocity (fun w : Circle => (w : ℂ) / 2) t).im = 0 := by
    rw [hvt, map_mul, show conj a * conj v * (a * velocity (halfCircle H) t) =
      ((Complex.normSq a : ℝ) : ℂ) * (conj v * velocity (halfCircle H) t) by
        rw [Complex.normSq_eq_conj_mul_self]; ring, Complex.im_ofReal_mul, him, mul_zero]
  rw [velocity_half] at key
  have hc : conj (a * v) * (Complex.I * t / 2) =
      Complex.I / 2 * conj (conj (t : ℂ) * (a * v)) := by
    rw [map_mul (starRingEnd ℂ) (conj (t : ℂ)), Complex.conj_conj]
    ring
  rw [hc] at key
  have hre : (conj (t : ℂ) * (a * v)).re = 0 := by
    simp only [Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im] at key
    linarith
  have hz : conj (t : ℂ) * (a * v) = 0 := Complex.ext hre h0
  exact mul_ne_zero ((map_ne_zero _).2 (Circle.coe_ne_zero t)) (mul_ne_zero ha hv) hz

/-- The collar crosses the lower circles transversely. -/
theorem crosses_collar (i) (s t : Circle) (h : lowerCircle C H i s = collar C H t) :
    (conj (velocity (lowerCircle C H i) s) * velocity (collar C H) t).im ≠ 0 := by
  obtain ⟨hsrc, -, hb⟩ := halfCircle_spec H t
  have hRe := ConformalSewing.contMDiffOn_toRight_symm (c := endCoordinates C) (i := 0)
    (d := endCoordinates H) (j := 0) |>.mdifferentiableOn (by simp)
  have hRe' := ConformalSewing.contMDiffOn_toRight (c := endCoordinates C) (i := 0)
    (d := endCoordinates H) (j := 0) |>.mdifferentiableOn (by simp)
  have hbs := mem_piece' C H hb
  rcases i with (i | i) | i
  · exact absurd (.inr ⟨t, h.symm⟩) (left_outside_mem_capSide C H
      (notMem_disc C (alpha_notMem C i s) (ball_subset_ball (by norm_num))))
  · refine absurd ?_ (alpha_notMem H i s)
    rw [(right C H).injOn (mem_piece' C H
      (notMem_disc H (alpha_notMem H i s) (ball_subset_ball (by norm_num)))) hbs h]
    exact hsrc
  obtain ⟨u, hu⟩ := mem_arc_of_right C H hb
    ((range_gluedArcCircle C H i).subset ⟨s, h⟩)
  have hu1 : u ≠ 1 := fun e => hb (by
    rw [← hu, e, (H.arc_spec.1 i).2.1]; exact puncture_mem H (by norm_num))
  have hemb := (lowerCircle_spec C H).1 (.inr i)
  refine crossing_comp (right C H) hRe hRe' hemb (H.arc_spec.1 i).1
    ((H.arc_spec.1 i).2.2.1 u hu1).1 ((H.arc_spec.1 i).2.2.1 u hu1).2
    (halfCircle_regular H t).1 (hu.symm ▸ hbs) hu (h.trans (congrArg (right C H) hu.symm)) ?_
    (arc_crosses_halfCircle H hu)
  -- near the crossing the lower circle follows the arc, also below the radius `1/2`
  set V : Set H.Surface := H.endChart.source ∩ H.endChart ⁻¹'
    {z : ℂ | 1 / 3 < ‖z‖}
  have hV : IsOpen V := H.endChart.isOpen_inter_preimage
    (isOpen_lt continuous_const continuous_norm)
  have hVs : V ⊆ (right C H).source := fun y hy => by
    rw [right_source, mem_compl_iff, mem_disc_iff H hy.1 (by norm_num), not_le]
    linarith [show 1 / 3 < ‖H.endChart y‖ from hy.2]
  have hmem : halfCircle H t ∈ V := ⟨hsrc, by
    show 1 / 3 < ‖H.endChart (halfCircle H t)‖
    rw [(halfCircle_spec H t).2.1, norm_half]; norm_num⟩
  filter_upwards [(hemb.isEmbedding.continuous.tendsto s).eventually
    (((right C H).isOpen_image_of_subset_source hV hVs).mem_nhds (h ▸ ⟨_, hmem, rfl⟩))]
    with w ⟨y, hy, hyw⟩
  refine ⟨y, ⟨?_, hVs hy⟩, hyw⟩
  have hL : right C H y ∈ gluedArc C H i :=
    (range_gluedArcCircle C H i).subset ⟨w, hyw.symm⟩
  by_cases hyb : y ∈ H.endChart.symm '' ball 0 (1 / 2)
  · -- in the neck the glued arc follows the rays of the diagram
    rcases (mem_gluedArc_iff C H i _).1 hL with
      ⟨x, hx, he⟩ | ⟨y', hy', he⟩ | ⟨q, hq, r, hr, he⟩
    · obtain ⟨z, -, hz1, rfl, rfl⟩ :=
        (left_eq_right_iff C H (mem_piece C H hx.2) (hVs hy)).1 he
      have hz : 1 / 2 ≤ ‖z‖ := not_lt.1 fun h' => hx.2 ⟨z, mem_ball_zero_iff.2 h', rfl⟩
      have hn : ‖1 / (16 * z)‖ = 1 / (16 * ‖z‖) := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
      have hle : 1 / (16 * ‖z‖) ≤ 1 / 8 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h3 : 1 / 3 < ‖H.endChart (H.endChart.symm (1 / (16 * z)))‖ := hy.2
      rw [H.endChart.right_inv (mem_endChart_target H (by rw [hn]; linarith)), hn] at h3
      linarith
    · exact (right C H).injOn (mem_piece' C H hy'.2) (hVs hy) he ▸ hy'.1
    · obtain ⟨hns, hn⟩ := neckPoint_spec C H q (r := r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      set ζ : ℂ := ((1 / (16 * r) : ℝ) : ℂ) *
        Complex.exp (((-neckAngle C H q r : ℝ) : ℂ) * Complex.I) with hζdef
      have hζ : ‖ζ‖ = 1 / (16 * r) := by
        rw [hζdef, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by have := hr.1; positivity)]
      have hlt : 1 / (16 * r) < 1 / 2 := by
        rw [div_lt_iff₀ (by linarith [hr.1])]; linarith [hr.1]
      have hlo : 1 / 8 < 1 / (16 * r) := by
        rw [lt_div_iff₀ (by linarith [hr.1])]; linarith [hr.2]
      have hζs : H.endChart.symm ζ ∈ (right C H).source := by
        rw [right_source, symm_notMem_disc_iff H (mem_ball_zero_iff.2 (by linarith)), hζ]
        linarith
      rw [hn] at he
      have hy' := (right C H).injOn (hVs hy) hζs he.symm
      have h3 : 1 / 3 < ‖H.endChart y‖ := hy.2
      rw [hy', H.endChart.right_inv (mem_endChart_target H (by linarith)), hζ] at h3
      have hr3 : r ≤ 3 / 16 := by
        by_contra hc
        have : 1 / (16 * r) ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [not_le.1 hc])
        linarith
      rw [← hn, neckPoint_eq_right C H q ⟨by linarith [hr.1], hr3⟩] at he
      have hray := rayPoint_spec H q.rev (r := 1 / (16 * r)) ⟨by linarith, by linarith⟩
      have hy'' := (right C H).injOn (hVs hy) (by
        rw [right_source, mem_compl_iff, mem_disc_iff H hray.1 (by norm_num), hray.2.2.1,
          norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith) he.symm
      rw [hy'']
      exact (show Z.matching q.rev = i from hq) ▸ hray.2.2.2
  · exact mem_arc_of_right C H hyb hL

end FurtherProofs.BorderedNice
