/-
Pushing the marked ball at infinity off the Hopf link.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat
import Canon.Lemmas.GaugeAnalysis.WebAtlas.HopfWeb

/-!
# Pushing off the Hopf link at infinity

In the coordinates of the 3-sphere by pairs of complex numbers the Hopf link at infinity is where
one component vanishes, and the arc is where both are positive.  Stretching the component that is
too short pushes the points near the link off it.  The link and the arc are preserved, and so is the
marked ball if only components that are short enough are stretched.

## Main definitions

* `FurtherTheorems.DottedFoams.push`: the deformation.

## Main results

* `FurtherTheorems.DottedFoams.exists_push`: it deforms the marked ball less the link and the arc into
  a compact set off the link.
-/

open scoped Topology
open Set InstantonWeb GaugeAnalysis.EmptyWebFlat

noncomputable section

namespace FurtherTheorems.DottedFoams

/-- The factor by which a component of length `a` is stretched at the time `s`, when the other one
has length `b`. -/
def stretch (ε s a b : ℝ) : ℝ := 1 + s * (max 0 (ε * b - a) / a)

variable {r ε s a b : ℝ}

/-- The length of the stretched component. -/
theorem stretch_mul (ha : 0 < a) : stretch ε s a b * a = a + s * max 0 (ε * b - a) := by
  rw [stretch]
  field_simp

/-- Components are stretched, not shrunk. -/
theorem stretch_pos (hs : 0 ≤ s) (ha : 0 < a) : 0 < stretch ε s a b :=
  add_pos_of_pos_of_nonneg one_pos (by positivity)

/-- A component that is long enough is not stretched. -/
theorem stretch_eq_one (h : ε * b ≤ a) : stretch ε s a b = 1 := by
  rw [stretch, max_eq_left (by linarith), zero_div, mul_zero, add_zero]

/-- The pair with the short component stretched. -/
def pushPair (ε s : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (stretch ε s ‖v.1‖ ‖v.2‖ • v.1, stretch ε s ‖v.2‖ ‖v.1‖ • v.2)

/-- The push of a point of the 3-sphere. -/
def push (r ε s : ℝ) (p : ThreeSphere) : ThreeSphere := rayPoint r (pushPair ε s (linkPair r p))

/-- The points near the link. -/
def nearLink (r ε : ℝ) : Set ThreeSphere :=
  {p | ‖(linkPair r p).1‖ ≤ ε * ‖(linkPair r p).2‖ ∨ ‖(linkPair r p).2‖ ≤ ε * ‖(linkPair r p).1‖}

/-- The coordinates are continuous. -/
theorem continuous_linkPair_coe (r : ℝ) : Continuous fun p : ThreeSphere => linkPair r p :=
  (contDiff_linkPair r).continuous.comp continuous_subtype_val

/-- The link lies in the marked ball. -/
theorem sharpSet_empty_subset (hr : 0 < r) : sharpSet Web.empty r ⊆ markedBall r := by
  rintro _ (⟨x, hx, -⟩ | ⟨y, hy, rfl⟩)
  · exact hx.elim
  · refine mem_image_of_mem _ (mem_ball_zero_iff.2 ?_)
    have := GaugeAnalysis.WebAtlas.norm_le_of_mem_hopfWeb hr hy
    linarith

/-- Off the link both components are non-zero. -/
theorem linkPair_ne (hr : 0 < r) {p : ThreeSphere} (hp : p ∉ sharpSet Web.empty r) :
    (linkPair r p).1 ≠ 0 ∧ (linkPair r p).2 ≠ 0 :=
  not_or.1 fun h => hp ((mem_sharpSet_iff hr p).2 h)

/-- Some neighbourhood of the link lies in the marked ball. -/
theorem exists_nearLink_subset (hr : 0 < r) :
    ∃ ε, 0 < ε ∧ ε < 1 ∧ nearLink r ε ⊆ markedBall r := by
  have hK : IsCompact (markedBall r)ᶜ := (isOpen_markedBall r).isClosed_compl.isCompact
  have hc := continuous_linkPair_coe r
  have hne : ∀ p ∈ (markedBall r)ᶜ, ‖(linkPair r p).1‖ ≠ 0 ∧ ‖(linkPair r p).2‖ ≠ 0 := fun p hp =>
    (linkPair_ne hr fun h => hp (sharpSet_empty_subset hr h)).imp norm_ne_zero_iff.2
      norm_ne_zero_iff.2
  obtain ⟨m, hm, hmp⟩ := hK.exists_forall_le' (f := fun p : ThreeSphere =>
      min (‖(linkPair r p).1‖ / ‖(linkPair r p).2‖) (‖(linkPair r p).2‖ / ‖(linkPair r p).1‖))
    (a := 0) (ContinuousOn.inf
      (hc.fst.norm.continuousOn.div hc.snd.norm.continuousOn fun p hp => (hne p hp).2)
      (hc.snd.norm.continuousOn.div hc.fst.norm.continuousOn fun p hp => (hne p hp).1))
    fun p hp => by
      have h1 := (norm_nonneg _).lt_of_ne' (hne p hp).1
      have h2 := (norm_nonneg _).lt_of_ne' (hne p hp).2
      exact lt_min (div_pos h1 h2) (div_pos h2 h1)
  refine ⟨min m 1 / 2, by positivity, ?_, fun p hp => ?_⟩
  · linarith [min_le_right m 1]
  · by_contra h
    have h1 := (norm_nonneg _).lt_of_ne' (hne p h).1
    have h2 := (norm_nonneg _).lt_of_ne' (hne p h).2
    have hle := le_min_iff.1 (hmp p h)
    rw [le_div_iff₀ h2, le_div_iff₀ h1] at hle
    have hlt : min m 1 / 2 < m := by linarith [min_le_left m 1]
    rcases hp with hp | hp
    · nlinarith [hle.1]
    · nlinarith [hle.2]

/-- The arc in the coordinates. -/
theorem mem_hopfArc_iff_pos (hr : 0 < r) {p : ThreeSphere} (hp : p ∈ markedBall r)
    (hp' : p ∉ sharpSet Web.empty r) : p ∈ hopfArc r ↔
      ((linkPair r p).1.im = 0 ∧ 0 < (linkPair r p).1.re) ∧
        (linkPair r p).2.im = 0 ∧ 0 < (linkPair r p).2.re := by
  obtain ⟨y, -, rfl⟩ := hp
  obtain ⟨c, hc, h1, h2⟩ := im_linkPair_fromInfinity r y
  rw [mem_hopfArc_iff hr hp', h1, h2, neg_eq_zero, mul_eq_zero, mul_eq_zero,
    or_iff_right hc.ne', or_iff_right hc.ne']
  tauto

/-- The coordinates of a pushed point. -/
theorem exists_linkPair_push (hr : 0 < r) (hs : 0 ≤ s) {p : ThreeSphere}
    (hp : p ∉ sharpSet Web.empty r) : ∃ c l m : ℝ, 0 < c ∧ 0 < l ∧ 0 < m ∧
      l * ‖(linkPair r p).1‖ = ‖(linkPair r p).1‖ +
        s * max 0 (ε * ‖(linkPair r p).2‖ - ‖(linkPair r p).1‖) ∧
      m * ‖(linkPair r p).2‖ = ‖(linkPair r p).2‖ +
        s * max 0 (ε * ‖(linkPair r p).1‖ - ‖(linkPair r p).2‖) ∧
      linkPair r (push r ε s p) = c • (l • (linkPair r p).1, m • (linkPair r p).2) := by
  obtain ⟨h1, h2⟩ := linkPair_ne hr hp
  have h1' := norm_pos_iff.2 h1
  have h2' := norm_pos_iff.2 h2
  have h0 : pushPair ε s (linkPair r p) ≠ 0 := fun h =>
    smul_ne_zero (stretch_pos hs h1').ne' h1 (congrArg Prod.fst h)
  exact ⟨_, _, _, rayTime_pos hr h0, stretch_pos hs h1', stretch_pos hs h2', stretch_mul h1',
    stretch_mul h2', linkPair_rayPoint hr h0⟩

/-- The push preserves the marked ball less the link and the arc. -/
theorem push_mem_offArc (hr : 0 < r) (hε1 : ε < 1) (hb : nearLink r ε ⊆ markedBall r) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) {p : ThreeSphere} (hp : p ∈ offArc r) : push r ε s p ∈ offArc r := by
  obtain ⟨hpb, hp⟩ := hp
  rw [mem_union, not_or] at hp
  obtain ⟨h1, h2⟩ := linkPair_ne hr hp.1
  have h1' := norm_pos_iff.2 h1
  have h2' := norm_pos_iff.2 h2
  obtain ⟨c, l, m, hc, hl, hm, el, em, e⟩ := exists_linkPair_push (ε := ε) hr hs hp.1
  have hlink : push r ε s p ∉ sharpSet Web.empty r := by
    rw [mem_sharpSet_iff hr, e]
    simp [hc.ne', hl.ne', hm.ne', h1, h2]
  have hball : push r ε s p ∈ markedBall r := by
    by_cases ha : ε * ‖(linkPair r p).2‖ ≤ ‖(linkPair r p).1‖
    · by_cases hb' : ε * ‖(linkPair r p).1‖ ≤ ‖(linkPair r p).2‖
      · rwa [push, pushPair, stretch_eq_one ha, stretch_eq_one hb', one_smul, one_smul,
          rayPoint_linkPair hr]
      · refine hb (Or.inr ?_)
        rw [max_eq_left (by linarith), mul_zero, add_zero] at el
        rw [max_eq_right (by linarith)] at em
        have hle := mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 (not_le.1 hb').le)
        simp only [e, Prod.smul_mk, norm_smul, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hl.le,
          Real.norm_of_nonneg hm.le, el, em, mul_left_comm ε]
        exact mul_le_mul_of_nonneg_left (by linarith) hc.le
    · refine hb (Or.inl ?_)
      have hb' : ε * ‖(linkPair r p).1‖ ≤ ‖(linkPair r p).2‖ := by nlinarith
      rw [max_eq_left (by linarith), mul_zero, add_zero] at em
      rw [max_eq_right (by linarith)] at el
      have hle := mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 (not_le.1 ha).le)
      simp only [e, Prod.smul_mk, norm_smul, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hl.le,
        Real.norm_of_nonneg hm.le, el, em, mul_left_comm ε]
      exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  refine ⟨hball, not_or.2 ⟨hlink, fun h => hp.2 ?_⟩⟩
  rw [mem_hopfArc_iff_pos hr hball hlink, e] at h
  rw [mem_hopfArc_iff_pos hr hpb hp.1]
  simpa [hc, hl, hm, hc.ne', hl.ne', hm.ne'] using h

/-- At the time one the push is off a neighbourhood of the link. -/
theorem push_one_mem (hr : 0 < r) (hε : 0 < ε) (hε1 : ε < 1) {p : ThreeSphere}
    (hp : p ∉ sharpSet Web.empty r) :
    ε * ‖(linkPair r (push r ε 1 p)).2‖ ≤ ‖(linkPair r (push r ε 1 p)).1‖ ∧
      ε * ‖(linkPair r (push r ε 1 p)).1‖ ≤ ‖(linkPair r (push r ε 1 p)).2‖ := by
  obtain ⟨h1, h2⟩ := linkPair_ne hr hp
  have h1' := norm_pos_iff.2 h1
  have h2' := norm_pos_iff.2 h2
  obtain ⟨c, l, m, hc, hl, hm, el, em, e⟩ := exists_linkPair_push (ε := ε) hr zero_le_one hp
  have key : ∀ a b : ℝ, 0 < a → ε * (b + 1 * max 0 (ε * a - b)) ≤ a + 1 * max 0 (ε * b - a) :=
    fun a b ha => by
      have h3 := le_max_left 0 (ε * b - a)
      have h4 := le_max_right 0 (ε * b - a)
      rcases max_cases 0 (ε * a - b) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · linarith
      · nlinarith [mul_pos hε ha, mul_lt_mul_of_pos_right hε1 (mul_pos hε ha),
          mul_lt_mul_of_pos_right hε1 ha]
  simp only [e, Prod.smul_mk, norm_smul, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hl.le,
    Real.norm_of_nonneg hm.le, el, em, mul_left_comm ε]
  exact ⟨mul_le_mul_of_nonneg_left (key _ _ h1') hc.le,
    mul_le_mul_of_nonneg_left (key _ _ h2') hc.le⟩

/-- The push is continuous off the link. -/
theorem continuousOn_push (hr : 0 < r) (ε : ℝ) :
    ContinuousOn (fun q : ℝ × ThreeSphere => push r ε q.1 q.2)
      (Ici 0 ×ˢ (sharpSet Web.empty r)ᶜ) := by
  set W : Set (ℝ × ThreeSphere) := Ici 0 ×ˢ (sharpSet Web.empty r)ᶜ
  have hv : ∀ q ∈ W, (linkPair r q.2).1 ≠ 0 ∧ (linkPair r q.2).2 ≠ 0 := fun q hq =>
    linkPair_ne hr hq.2
  have c1 : Continuous fun q : ℝ × ThreeSphere => (linkPair r q.2).1 :=
    ((continuous_linkPair_coe r).comp continuous_snd).fst
  have c2 : Continuous fun q : ℝ × ThreeSphere => (linkPair r q.2).2 :=
    ((continuous_linkPair_coe r).comp continuous_snd).snd
  have key : ∀ f g : ℝ × ThreeSphere → ℂ, Continuous f → Continuous g → (∀ q ∈ W, f q ≠ 0) →
      ContinuousOn (fun q => stretch ε q.1 ‖f q‖ ‖g q‖ • f q) W := fun f g hf hg h0 =>
    ContinuousOn.smul (f := fun q : ℝ × ThreeSphere => stretch ε q.1 ‖f q‖ ‖g q‖)
      (continuousOn_const.add (continuous_fst.continuousOn.mul (ContinuousOn.div
        (continuous_const.max ((continuous_const.mul hg.norm).sub hf.norm)).continuousOn
          hf.norm.continuousOn fun q hq => norm_ne_zero_iff.2 (h0 q hq)))) hf.continuousOn
  have hp : ContinuousOn (fun q : ℝ × ThreeSphere => pushPair ε q.1 (linkPair r q.2)) W :=
    (key _ _ c1 c2 fun q hq => (hv q hq).1).prodMk (key _ _ c2 c1 fun q hq => (hv q hq).2)
  have h0 : ∀ q ∈ W, pushPair ε q.1 (linkPair r q.2) ≠ 0 := fun q hq h =>
    smul_ne_zero (stretch_pos hq.1 (norm_pos_iff.2 (hv q hq).1)).ne' (hv q hq).1
      (congrArg Prod.fst h)
  exact Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (((contDiffOn_rayValue hr).continuousOn.comp hp h0).congr fun q hq => coe_rayPoint hr (h0 q hq))

/-- The points of the closed ball off a neighbourhood of the link. -/
def offNearLink (r ε : ℝ) : Set ThreeSphere :=
  fromInfinity '' Metric.closedBall 0 r ∩ {p | ε * ‖(linkPair r p).2‖ ≤ ‖(linkPair r p).1‖ ∧
    ε * ‖(linkPair r p).1‖ ≤ ‖(linkPair r p).2‖}

/-- They form a compact set. -/
theorem isCompact_offNearLink (r ε : ℝ) : IsCompact (offNearLink r ε) :=
  have hc := continuous_linkPair_coe r
  ((isCompact_closedBall _ _).image continuous_fromInfinity).inter_right
    ((isClosed_le (continuous_const.mul hc.snd.norm) hc.fst.norm).inter
      (isClosed_le (continuous_const.mul hc.fst.norm) hc.snd.norm))

/-- They are off the link. -/
theorem disjoint_offNearLink (hr : 0 < r) (hε : 0 < ε) :
    Disjoint (offNearLink r ε) (sharpSet Web.empty r) := by
  refine disjoint_left.2 fun p hp h => linkPair_ne_zero hr p ?_
  obtain ⟨-, h1, h2⟩ := hp
  rcases (mem_sharpSet_iff hr p).1 h with h | h <;> rw [h, norm_zero] at h1 h2
  · exact Prod.ext h (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (linkPair r p).2]))
  · exact Prod.ext (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (linkPair r p).1])) h

/-- **Pushing off the link.**  The marked ball less the link and the arc is deformed into a compact
subset of the closed ball off the link. -/
theorem exists_push (hr : 0 < r) :
    ∃ (F : C(unitInterval × offArc r, offArc r)) (T : Set ThreeSphere), IsCompact T ∧
      T ⊆ fromInfinity '' Metric.closedBall 0 r ∧ Disjoint T (sharpSet Web.empty r) ∧
        (∀ p, F (0, p) = p) ∧ ∀ p, (F (1, p) : ThreeSphere) ∈ T := by
  obtain ⟨ε, hε, hε1, hb⟩ := exists_nearLink_subset hr
  have hoff : ∀ p : offArc r, (p : ThreeSphere) ∉ sharpSet Web.empty r := fun p h =>
    p.2.2 (Or.inl h)
  have hf : Continuous fun q : unitInterval × offArc r => ((q.1 : ℝ), (q.2 : ThreeSphere)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hF := (continuousOn_push hr ε).comp_continuous hf fun q =>
    mk_mem_prod (mem_Ici.2 q.1.2.1) (mem_compl (hoff q.2))
  have hm : ∀ q : unitInterval × offArc r, push r ε q.1 q.2 ∈ offArc r := fun q =>
    push_mem_offArc hr hε1 hb q.1.2.1 q.1.2.2 q.2.2
  have h0 : ∀ p : offArc r, push r ε ((0 : unitInterval) : ℝ) p = p := fun p => by
    rw [Icc.coe_zero, push, pushPair, stretch, stretch, zero_mul, zero_mul, add_zero,
      one_smul, one_smul]
    exact rayPoint_linkPair hr _
  have h1 : ∀ p : offArc r, push r ε ((1 : unitInterval) : ℝ) p ∈ offNearLink r ε := fun p => by
    have h := hm (1, p)
    rw [Icc.coe_one] at h ⊢
    exact ⟨image_mono Metric.ball_subset_closedBall h.1, push_one_mem hr hε hε1 (hoff p)⟩
  exact ⟨⟨fun q => ⟨push r ε q.1 q.2, hm q⟩, hF.subtype_mk hm⟩, offNearLink r ε,
    isCompact_offNearLink r ε, inter_subset_left, disjoint_offNearLink hr hε,
    fun p => Subtype.ext (h0 p), h1⟩

end FurtherTheorems.DottedFoams
