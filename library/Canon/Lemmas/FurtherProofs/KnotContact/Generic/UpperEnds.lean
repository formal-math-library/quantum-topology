/-
The ends of the discs of a cobordism at which the covectors grow.
-/
import Canon.Lemmas.KnotContact.HalfPlane.TwoEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.EndCoordinate
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismGauge
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Confined

/-!
# Upper ends of discs of cobordisms

In a suitable coordinate of the half plane an upper end of a disc, a puncture at which the covectors
grow, is at infinity.  There the disc is injective, and it moves in space along half circles.

## Main definitions

* `KnotContact.Cobordism.Disc.IsUpperEnd`: the upper ends of a disc and their chords.
* `KnotContact.Cobordism.Disc.endCoordinate`: the coordinate in which a puncture is at infinity.

## Main results

* `KnotContact.Cobordism.Disc.exists_limit`: limits of the points of a disc.
* `KnotContact.Cobordism.Disc.IsUpperEnd.exists_other`: repeated values near an upper end are also
  near another one.
* `KnotContact.Cobordism.Disc.IsUpperEnd.exists_forall_notMem`: the disc near an edge over the
  point.
-/

open Set Filter Topology Bornology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

section Coordinate

variable {v : ℂ → Phase} {x : Phase} {T R₀ : ℝ}

/-- **Near a positive end** a curve is injective, and it moves in space along half circles. -/
theorem IsAsymptoticToCylinder.exists_forall_ne (hx : ‖x.2‖ = 1) (hT : 0 < T)
    (hv : ContDiffOn ℝ ∞ v {z | 0 ≤ z.im ∧ R₀ ≤ ‖z‖})
    (h : IsAsymptoticToCylinder v 0 1 (flowCylinder x T)) :
    ∃ R > 0, ∀ z z' : ℂ, 0 ≤ z.im → R ≤ ‖z‖ → 0 ≤ z'.im → R ≤ ‖z'‖ → z ≠ z' →
      v z ≠ v z' ∧ (‖z‖ = ‖z'‖ → (v z).1 ≠ (v z').1) := by
  obtain ⟨b, C, δ, R, hδ, hR⟩ := exists_cylinderCoordinate hx hT hv h
  refine ⟨Real.exp R, Real.exp_pos R, fun z z' hz hzR hz' hzR' hne => ?_⟩
  have h0 {z : ℂ} (hzR : Real.exp R ≤ ‖z‖) : z ≠ 0 ∧ R ≤ (Complex.log z).re := by
    have h1 := (Real.exp_pos R).trans_le hzR
    refine ⟨norm_pos_iff.1 h1, ?_⟩
    rwa [Complex.log_re, Real.le_log_iff_exp_le h1]
  obtain ⟨h1, h2⟩ := h0 hzR
  obtain ⟨h1', h2'⟩ := h0 hzR'
  have h3 := (hR _ (log_mem_endStrip hz) h2).2.2.2.2 _ (log_mem_endStrip hz') h2'
  rw [Complex.exp_log h1, Complex.exp_log h1'] at h3
  have hw : Complex.log z - Complex.log z' ≠ 0 := fun h4 => hne (by
    rw [← Complex.exp_log h1, ← Complex.exp_log h1', sub_eq_zero.1 h4])
  have hw' := norm_pos_iff.2 hw
  refine ⟨fun h4 => ?_, fun h4 h5 => ?_⟩
  · rw [h4, sub_self, zero_sub, norm_neg] at h3
    linarith
  · have h6 : (Complex.log z - Complex.log z').re = 0 := by
      rw [Complex.sub_re, Complex.log_re, Complex.log_re, h4, sub_self]
    have h7 : (cylinderCoordinate x T (v z) - cylinderCoordinate x T (v z')).im = 0 := by
      simp [cylinderCoordinate, h5]
    have h8 := (Complex.abs_im_le_norm _).trans h3
    rw [Complex.sub_im, h7, zero_sub, abs_neg] at h8
    linarith [Complex.abs_im_eq_norm.2 h6]

/-- Towards a positive end the unit covectors tend to points of the chord. -/
theorem IsAsymptoticToCylinder.tendsto_of_arg (hx : ‖x.2‖ = 1) (hT : 0 < T)
    (hv : ContDiffOn ℝ ∞ v {z | 0 ≤ z.im ∧ R₀ ≤ ‖z‖})
    (h : IsAsymptoticToCylinder v 0 1 (flowCylinder x T)) {l : Filter ℂ}
    (hl : Tendsto norm l atTop) (hl0 : ∀ᶠ z in l, 0 ≤ z.im) :
    Tendsto (fun z => ‖(v z).2‖) l atTop ∧ ∀ t, Tendsto Complex.arg l (𝓝 t) →
      Tendsto (fun z => unitCovector (v z)) l (𝓝 (reebFlow (t / Real.pi * T) x)) := by
  obtain ⟨b, C, δ, R, hδ, hR⟩ := exists_cylinderCoordinate hx hT hv h
  have hlog : Tendsto (fun z : ℂ => (Complex.log z).re) l atTop := by
    simp only [Complex.log_re]
    exact Real.tendsto_log_atTop.comp hl
  have hb : Tendsto (fun z : ℂ => C * Real.exp (-δ * (Complex.log z).re)) l (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (hlog.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
  have hR' : ∀ᶠ z in l, z ≠ 0 ∧ Complex.log z ∈ endStrip ∧ R ≤ (Complex.log z).re := by
    filter_upwards [hl0, hl.eventually_gt_atTop 0, hlog.eventually_ge_atTop R] with z h1 h2 h3
      using ⟨norm_pos_iff.1 h2, log_mem_endStrip h1, h3⟩
  refine ⟨?_, fun t ht => ?_⟩
  · have h1 : Tendsto (fun z => (cylinderCoordinate x T (v z) - Complex.log z - b).re) l (𝓝 0) := by
      refine squeeze_zero_norm' (hR'.mono fun z hz => (Complex.abs_re_le_norm _).trans ?_) hb
      simpa [Complex.exp_log hz.1] using (hR _ hz.2.1 hz.2.2).2.1
    have h2 := (h1.add_atTop (tendsto_atTop_add_const_right l b hlog)).const_mul_atTop
      (div_pos hT Real.pi_pos)
    refine tendsto_atTop_mono (fun z => ?_) h2
    have h3 : T / Real.pi * ((cylinderCoordinate x T (v z) - Complex.log z - b).re +
        ((Complex.log z).re + b)) = Real.log ‖(v z).2‖ := by
      have := Real.pi_ne_zero
      simp only [cylinderCoordinate, Complex.sub_re, Complex.re_ofReal_mul, Complex.add_re,
        Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
      field_simp
      ring
    rw [h3]
    exact Real.log_le_self (norm_nonneg _)
  · have h1 : Tendsto (fun z => (v z).1 - (flowCylinder x T (Complex.log z)).1) l (𝓝 0) := by
      refine squeeze_zero_norm' (hR'.mono fun z hz => ?_) hb
      simpa [Complex.exp_log hz.1] using (hR _ hz.2.1 hz.2.2).2.2.1
    have h2 : Tendsto (fun z => ‖(v z).2‖⁻¹ • (v z).2 - x.2) l (𝓝 0) := by
      refine squeeze_zero_norm' (hR'.mono fun z hz => ?_) hb
      simpa [Complex.exp_log hz.1] using (hR _ hz.2.1 hz.2.2).2.2.2.1
    have h3 : Tendsto (fun z => (flowCylinder x T (Complex.log z)).1) l
        (𝓝 (x.1 + (t / Real.pi * T) • x.2)) := by
      simpa only [flowCylinder, Complex.log_im] using
        (((ht.div_const Real.pi).mul_const T).smul_const x.2).const_add x.1
    have h4 := h1.add h3
    have h5 := h2.add_const x.2
    simp only [sub_add_cancel, zero_add] at h4 h5
    exact h4.prodMk_nhds h5

end Coordinate

/-- A finite end is an end at infinity in another coordinate. -/
theorem IsAsymptoticToCylinder.turn {u U : ℂ → Phase} {x : ℝ}
    (h : IsAsymptoticToCylinder u x (-1) U) :
    IsAsymptoticToCylinder (fun z => u (x - z⁻¹)) 0 1 fun w => U (endFlip w) := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, fun n => ?_⟩
  obtain ⟨δ, hδ, M, R, hM⟩ := h n
  refine ⟨δ, hδ, M, R, fun w hw hR => ?_⟩
  have h0 : -1 * (endFlip w).re = 1 * w.re := by simp [endFlip]
  have h1 := hM _ (endFlip_mem hw) (h0 ▸ hR)
  rw [← norm_iteratedFDerivWithin_endFlip _ n hw, h0] at h1
  simpa only [exp_endFlip, ← sub_eq_add_neg, Complex.ofReal_zero, zero_add] using h1

namespace Cobordism.Disc

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (D : C.Disc)

/-- The punctures at which the covectors grow, with their chords. -/
def IsUpperEnd : Option (Fin D.arity) → LinkChord K₁ p₁ → Prop
  | none, c => D.top = c
  | some i, c => D.chord i = .inr c

/-- The coordinate of the half plane in which a puncture is at infinity. -/
def endCoordinate : Option (Fin D.arity) → Equiv.Perm ℂ
  | none => 1
  | some i => (Equiv.subLeft (D.puncture i : ℂ)).trans (Equiv.inv ℂ)

variable {D} {e : Option (Fin D.arity)} {c : LinkChord K₁ p₁}

theorem endCoordinate_some (i : Fin D.arity) (z : ℂ) :
    D.endCoordinate (some i) z = (D.puncture i - z)⁻¹ :=
  rfl

theorem endCoordinate_some_symm (i : Fin D.arity) (z : ℂ) :
    (D.endCoordinate (some i)).symm z = D.puncture i - z⁻¹ := by
  rw [Equiv.symm_apply_eq, endCoordinate_some, sub_sub_cancel, inv_inv]

theorem endCoordinate_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (D.endCoordinate e z).im := by
  rcases e with _ | i
  · exact hz
  · rw [endCoordinate_some, Complex.inv_im]
    exact div_nonneg (by simpa using hz) (Complex.normSq_nonneg _)

theorem endCoordinate_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (D.endCoordinate e z).im := by
  rcases e with _ | i
  · exact hz
  · have h0 : (D.puncture i - z : ℂ) ≠ 0 := fun h => by simpa [hz.ne'] using congrArg Complex.im h
    rw [endCoordinate_some, Complex.inv_im]
    exact div_pos (by simpa using hz) (Complex.normSq_pos.2 h0)

theorem endCoordinate_symm_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ ((D.endCoordinate e).symm z).im := by
  rcases e with _ | i
  · exact hz
  · rw [endCoordinate_some_symm, Complex.sub_im, Complex.inv_im, Complex.ofReal_im, zero_sub,
      neg_div, neg_neg]
    exact div_nonneg hz (Complex.normSq_nonneg _)

theorem endCoordinate_symm_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < ((D.endCoordinate e).symm z).im := by
  rcases e with _ | i
  · exact hz
  · have h0 : z ≠ 0 := fun h => by simp [h] at hz
    rw [endCoordinate_some_symm, Complex.sub_im, Complex.inv_im, Complex.ofReal_im, zero_sub,
      neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.2 h0)

theorem continuousAt_endCoordinate {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt (D.endCoordinate e) z := by
  rcases e with _ | i
  · exact continuousAt_id
  · have h0 : (D.puncture i - z : ℂ) ≠ 0 := fun h => by simpa [hz.ne'] using congrArg Complex.im h
    exact (continuousAt_const.sub continuousAt_id).inv₀ h0

theorem continuousAt_endCoordinate_symm {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (D.endCoordinate e).symm z := by
  rcases e with _ | i
  · exact continuousAt_id
  · rw [funext (endCoordinate_some_symm i)]
    exact continuousAt_const.sub (continuousAt_id.inv₀ hz)

/-- Far out in the coordinate of a puncture there is no other puncture. -/
theorem exists_symm_mem_puncturedHalf (e : Option (Fin D.arity)) : ∃ R > 0, ∀ z : ℂ, 0 ≤ z.im →
    R ≤ ‖z‖ → (D.endCoordinate e).symm z ∈ puncturedHalf D.puncture := by
  refine ⟨1 + ∑ i, ‖D.endCoordinate e (D.puncture i)‖, by positivity, fun z hz hR =>
    ⟨endCoordinate_symm_im_nonneg hz, fun i hi => ?_⟩⟩
  rw [Equiv.symm_apply_eq] at hi
  rw [hi] at hR
  linarith [Finset.single_le_sum (f := fun i => ‖D.endCoordinate e (D.puncture i)‖)
    (fun i _ => norm_nonneg _) (Finset.mem_univ i)]

variable (D) in
/-- The disc near an upper end as a map to the upper data, in the coordinate of the end. -/
def endMap (e : Option (Fin D.arity)) (z : ℂ) : Phase :=
  cotangentLift C.map (D.toFun ((D.endCoordinate e).symm z))

theorem endMap_endCoordinate (z : ℂ) :
    D.endMap e (D.endCoordinate e z) = cotangentLift C.map (D.toFun z) := by
  rw [endMap, Equiv.symm_apply_apply]

theorem IsUpperEnd.isAsymptoticToCylinder (h : D.IsUpperEnd e c) :
    IsAsymptoticToCylinder (D.endMap e) 0 1 (flowCylinder c.start c.length) := by
  have key {x σ : ℝ} (b : Bool) (hσ : σ = 1 ∨ σ = -1)
      (h : IsAsymptoticToCylinder D.toFun x σ (C.upperCylinder c b)) :
      IsAsymptoticToCylinder (fun z => cotangentLift C.map (D.toFun z)) x σ (c.cylinder b) := by
    obtain ⟨R, -, hR⟩ := D.isDisc.exists_contDiffOn_exp x (σ := σ)
      (by rcases hσ with rfl | rfl <;> simp)
    have h1 := IsAsymptoticToCylinder.lift C.map ((c.isCylinderMap b).lift C.map.symm) hσ hR h
    simpa only [Compactness.cotangentLift_apply_symm] using h1
  rcases e with _ | i
  · obtain rfl : D.top = c := h
    exact key false (.inl rfl) D.isDisc.asymptotic_top
  · have h1 := D.isDisc.asymptotic i
    rw [show D.chord i = .inr c from h] at h1
    have h2 := (key true (.inr rfl) h1).turn
    have h3 : (fun w => c.cylinder true (endFlip w)) = flowCylinder c.start c.length := by
      funext w
      simp [LinkChord.cylinder, endFlip]
    rw [h3] at h2
    convert h2 using 2 with z
    rw [endMap, endCoordinate_some_symm]

theorem exists_contDiffOn_endMap (e : Option (Fin D.arity)) :
    ∃ R, ContDiffOn ℝ ∞ (D.endMap e) {z | 0 ≤ z.im ∧ R ≤ ‖z‖} := by
  obtain ⟨R, hR, h⟩ := exists_symm_mem_puncturedHalf (D := D) e
  refine ⟨R, (contDiff_cotangentLift C.map).comp_contDiffOn
    (D.isDisc.contDiffOn.comp (fun z hz => ?_) fun z hz => h z hz.1 hz.2)⟩
  rcases e with _ | i
  · exact contDiffWithinAt_id
  · have h0 : z ≠ 0 := norm_pos_iff.1 (hR.trans_le hz.2)
    refine ContDiffWithinAt.congr (f := fun z : ℂ => (D.puncture i : ℂ) - z⁻¹) ?_
      (fun y _ => endCoordinate_some_symm i y) (endCoordinate_some_symm i z)
    exact contDiffWithinAt_const.sub ((contDiffAt_inv ℝ h0).contDiffWithinAt)

/-- Points of a disc tend to a point of its domain, to a lower end, or to an upper end. -/
theorem exists_limit {l : Ultrafilter ℂ} (hl : ∀ᶠ z in l, z ∈ puncturedHalf D.puncture) :
    (∃ z ∈ puncturedHalf D.puncture, ↑l ≤ 𝓝 z ∧ Tendsto D.toFun l (𝓝 (D.toFun z))) ∨
      (∃ q, Tendsto D.toFun l (𝓝 (q, 0))) ∨
        ∃ e c, D.IsUpperEnd e c ∧ Tendsto (fun z => ‖D.endCoordinate e z‖) l atTop := by
  by_cases hc : (l : Filter ℂ) ≤ cobounded ℂ
  · exact .inr (.inr ⟨none, D.top, rfl, tendsto_norm_cobounded_atTop.mono_left hc⟩)
  obtain ⟨s, hs, hsl⟩ := Filter.not_le.1 hc
  have hsl' : closure sᶜ ∈ l :=
    mem_of_superset (Ultrafilter.compl_mem_iff_notMem.2 hsl) subset_closure
  obtain ⟨z₀, -, hz₀⟩ := (IsBounded.isCompact_closure
    (isBounded_def.2 (by rwa [compl_compl]))).ultrafilter_le_nhds l (le_principal_iff.2 hsl')
  have him : 0 ≤ z₀.im := ge_of_tendsto ((Complex.continuous_im.tendsto z₀).mono_left hz₀)
    (hl.mono fun z hz => hz.1)
  by_cases hz : ∀ i, z₀ ≠ (D.puncture i : ℂ)
  · exact .inl ⟨z₀, ⟨him, hz⟩, hz₀, (D.isDisc.contDiffOn.continuousOn z₀ ⟨him, hz⟩).mono_left
      (le_inf hz₀ (le_principal_iff.2 hl))⟩
  push Not at hz
  obtain ⟨i, rfl⟩ := hz
  have hne : Tendsto (fun z : ℂ => D.puncture i - z) l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hl.mono fun z hz h => hz.2 i (sub_eq_zero.1 h).symm⟩
    have h1 : Tendsto (fun z : ℂ => D.puncture i - z) (𝓝 (D.puncture i : ℂ)) (𝓝 (_ - _)) :=
      (continuous_const.sub continuous_id).tendsto _
    rw [id, sub_self] at h1
    exact h1.mono_left hz₀
  right
  rcases hb : D.chord i with b | c
  · left
    have h1 := D.isDisc.asymptotic i
    rw [hb] at h1
    have hU : ∀ w ∈ endStrip, ‖(b.cylinder false w).1‖ ≤ ‖b.start.1‖ + b.length := by
      refine fun w hw => (norm_add_le _ _).trans (add_le_add_right ?_ _)
      have hp := Real.pi_pos
      rw [norm_smul, b.norm_start, mul_one, Real.norm_eq_abs, cond_false,
        abs_of_nonneg (mul_nonneg (div_nonneg hw.1 hp.le) b.length_pos.le)]
      exact mul_le_of_le_one_left b.length_pos.le ((div_le_one hp).2 hw.2)
    obtain ⟨R, hR⟩ := h1.exists_norm_fst_lt hU (lt_add_one _)
    have hlog : Tendsto (fun z : ℂ => -1 * Real.log ‖z - D.puncture i‖) l atTop := by
      refine (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
        (tendsto_norm_nhdsNE_zero.comp hne))).congr fun z => ?_
      simp [norm_sub_rev]
    obtain ⟨q, -, hq⟩ := (isCompact_closedBall (0 : Space) (‖b.start.1‖ + b.length + 1)
      ).ultrafilter_le_nhds (l.map fun z => (D.toFun z).1) (le_principal_iff.2 (mem_map.2 (by
        filter_upwards [hl, hlog.eventually_ge_atTop R] with z hz h2
        exact mem_closedBall_zero_iff.2 (hR z hz.1 (hz.2 i) h2).le)))
    have hq' : Tendsto (fun z => (D.toFun z).1) l (𝓝 q) := hq
    refine ⟨q, hq'.prodMk_nhds (Metric.tendsto_nhds.2 fun ε hε => ?_)⟩
    obtain ⟨R', hR'⟩ := IsAsymptoticToCylinder.exists_norm_lt h1 hε
    filter_upwards [hl, hlog.eventually_ge_atTop R'] with z hz h2
    have h4 := hR' _ (log_mem_endStrip (z := z - D.puncture i) (by simpa using hz.1))
      (by rwa [Complex.log_re])
    rwa [Complex.exp_log (sub_ne_zero.2 (hz.2 i)), add_sub_cancel, ← dist_zero_right] at h4
  · exact .inr ⟨some i, c, hb,
      tendsto_norm_cobounded_atTop.comp (tendsto_inv₀_nhdsNE_zero.comp hne)⟩

/-- Points of a disc with large values tend to an upper end. -/
theorem exists_isUpperEnd {l : Ultrafilter ℂ} (hl : ∀ᶠ z in l, z ∈ puncturedHalf D.puncture)
    (hu : Tendsto D.toFun l (cobounded Phase)) :
    ∃ e c, D.IsUpperEnd e c ∧ Tendsto (fun z => ‖D.endCoordinate e z‖) l atTop := by
  rcases exists_limit hl with ⟨z, -, -, h⟩ | ⟨q, h⟩ | h
  · exact absurd hu (h.not_tendsto (Metric.disjoint_nhds_cobounded _))
  · exact absurd hu (h.not_tendsto (Metric.disjoint_nhds_cobounded _))
  · exact h

/-- Cotangent lifts are proper. -/
theorem tendsto_cotangentLift_cobounded (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) :
    Tendsto (cotangentLift φ) (cobounded Phase) (cobounded Phase) := by
  rw [Metric.cobounded_eq_cocompact]
  exact (Compactness.liftHomeomorph φ).isClosedEmbedding.tendsto_cocompact

/-- Large values at an upper end. -/
theorem IsUpperEnd.tendsto_cobounded (h : D.IsUpperEnd e c) {l : Filter ℂ}
    (hl : ∀ᶠ z in l, 0 ≤ z.im) (he : Tendsto (fun z => ‖D.endCoordinate e z‖) l atTop) :
    Tendsto D.toFun l (cobounded Phase) := by
  obtain ⟨R, hR⟩ := exists_contDiffOn_endMap (D := D) e
  have h1 : Tendsto (fun z => ‖(D.endMap e (D.endCoordinate e z)).2‖) l atTop :=
    tendsto_map'_iff.1 (h.isAsymptoticToCylinder.tendsto_of_arg c.norm_start c.length_pos hR
      (l := l.map (D.endCoordinate e)) he (hl.mono fun z => endCoordinate_im_nonneg)).1
  have h2 : Tendsto (fun z => cotangentLift C.map (D.toFun z)) l (cobounded Phase) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun z => ?_) h1
    rw [endMap_endCoordinate]
    exact norm_snd_le _
  refine ((tendsto_cotangentLift_cobounded C.map.symm).comp h2).congr fun z => ?_
  exact Compactness.cotangentLift_symm_apply C.map _

/-- **Repeated values near an upper end** are also near another upper end. -/
theorem IsUpperEnd.exists_other (h : D.IsUpperEnd e c) {N : Set ℂ} (hN : ∀ z ∈ N, 0 < z.im ∧
      ∃ z' : ℂ, 0 < z'.im ∧ z' ≠ z ∧ D.toFun z' = D.toFun z) {l : Ultrafilter ℂ} (hl : N ∈ l)
    (he : Tendsto (fun z => ‖D.endCoordinate e z‖) l atTop) :
    ∃ e' c', D.IsUpperEnd e' c' ∧ e' ≠ e ∧ ∃ t ∈ Icc 0 Real.pi, ∃ t' ∈ Icc 0 Real.pi,
      Tendsto (fun z => (D.endCoordinate e z).arg) l (𝓝 t) ∧
        reebFlow (t / Real.pi * c.length) c.start =
          reebFlow (t' / Real.pi * c'.length) c'.start := by
  have hlN : ∀ᶠ z in l, z ∈ N := hl
  have hl0 : ∀ᶠ z : ℂ in l, 0 < z.im := hlN.mono fun z hz => (hN z hz).1
  choose! ρ hρ hρne hρu using fun z (hz : z ∈ N) => (hN z hz).2
  have hu := h.tendsto_cobounded (hl0.mono fun z hz => hz.le) he
  have hu' : Tendsto D.toFun (l.map ρ) (cobounded Phase) :=
    tendsto_map'_iff.2 (hu.congr' (eventually_of_mem hl fun z hz => (hρu z hz).symm))
  obtain ⟨e', c', h', he'⟩ := exists_isUpperEnd (l := l.map ρ)
    (mem_map.2 (mem_of_superset hl fun z hz => ⟨(hρ z hz).le, fun i hi => by
      simpa [hi] using hρ z hz⟩)) hu'
  replace he' : Tendsto (fun z => ‖D.endCoordinate e' (ρ z)‖) l atTop := tendsto_map'_iff.1 he'
  have hl1 : ∀ᶠ z in l, 0 < (ρ z).im := mem_of_superset hl hρ
  obtain ⟨R, hR⟩ := exists_contDiffOn_endMap (D := D) e
  obtain ⟨R', hR'⟩ := exists_contDiffOn_endMap (D := D) e'
  refine ⟨e', c', h', ?_, ?_⟩
  · rintro rfl
    obtain ⟨r, -, hr⟩ := h.isAsymptoticToCylinder.exists_forall_ne c.norm_start c.length_pos hR
    obtain ⟨z, hz, h1, h2⟩ := (hlN.and ((he.eventually_ge_atTop r).and
      (he'.eventually_ge_atTop r))).exists
    refine (hr _ _ (endCoordinate_im_nonneg (hN z hz).1.le) h1
      (endCoordinate_im_nonneg (hρ z hz).le) h2 fun h3 => ?_).1 ?_
    · exact hρne z hz ((D.endCoordinate e').injective h3).symm
    · rw [endMap_endCoordinate, endMap_endCoordinate, hρu z hz]
  · have hlim (f : ℂ → ℂ) (hf : ∀ᶠ z in l, 0 ≤ (f z).im) :
        ∃ t ∈ Icc 0 Real.pi, Tendsto (fun z => (f z).arg) l (𝓝 t) :=
      isCompact_Icc.ultrafilter_le_nhds (l.map fun z => (f z).arg) (le_principal_iff.2
        (mem_map.2 (mem_of_superset hf fun z hz => ⟨Complex.arg_nonneg_iff.2 hz,
          Complex.arg_le_pi _⟩)))
    obtain ⟨t, ht, h1⟩ := hlim (D.endCoordinate e) (hl0.mono fun z hz =>
      endCoordinate_im_nonneg hz.le)
    obtain ⟨t', ht', h1'⟩ := hlim (fun z => D.endCoordinate e' (ρ z)) (hl1.mono fun z hz =>
      endCoordinate_im_nonneg hz.le)
    refine ⟨t, ht, t', ht', h1, ?_⟩
    have h2 := (h.isAsymptoticToCylinder.tendsto_of_arg c.norm_start c.length_pos hR
      (l := l.map (D.endCoordinate e)) he
      (hl0.mono fun z hz => endCoordinate_im_nonneg hz.le)).2 t h1
    have h2' := (h'.isAsymptoticToCylinder.tendsto_of_arg c'.norm_start c'.length_pos hR'
      (l := l.map fun z => D.endCoordinate e' (ρ z)) he'
      (hl1.mono fun z hz => endCoordinate_im_nonneg hz.le)).2 t' h1'
    refine tendsto_nhds_unique (tendsto_map'_iff.1 h2) ((tendsto_map'_iff.1 h2').congr' ?_)
    filter_upwards [hl] with z hz
    simp only [Function.comp_apply, endMap_endCoordinate, hρu z hz]

/-- **Near an end over the point**, thin strips along its edge avoid sets that are the fibre near
the point. -/
theorem IsUpperEnd.exists_forall_notMem (h : D.IsUpperEnd e c) {s : ℝ} (hs : |s| = 1)
    (hc : (reebFlow ((s : ℂ).arg / Real.pi * c.length) c.start).1 = p₁) {Z : Set Phase}
    (hZ : conormalCone K₀ ∪ fibreCone p₀ ⊆ Z) {ε : ℝ} (hε : 0 < ε)
    (hZp : ∀ x ∈ Z, ‖x.1 - p₀‖ < ε → x.1 = p₀) :
    ∃ r > 0, ∃ η > 0, ∀ y : ℂ, 0 < y.im → r ≤ ‖y‖ → |y.arg - (s : ℂ).arg| < η →
      D.toFun ((D.endCoordinate e).symm y) ∉ Z := by
  by_contra! hcon
  choose y hy0 hyr hys hyZ using fun n : ℕ =>
    hcon (n + 1) (by positivity) (1 / (n + 1)) (by positivity)
  obtain ⟨R, hR⟩ := exists_contDiffOn_endMap (D := D) e
  -- both `y n` and the point of the edge on its half circle are sent near the point
  have key {y : ℕ → ℂ} (hy0 : ∀ n, 0 ≤ (y n).im) (hyr : Tendsto (fun n => ‖y n‖) atTop atTop)
      (hys : Tendsto (fun n => (y n).arg) atTop (𝓝 (s : ℂ).arg)) :
      Tendsto (fun n => ‖(D.toFun ((D.endCoordinate e).symm (y n))).1 - p₀‖) atTop (𝓝 0) := by
    have h1 := (h.isAsymptoticToCylinder.tendsto_of_arg c.norm_start c.length_pos hR
      (l := Filter.map y atTop) hyr (eventually_map.2 (.of_forall hy0))).2 _ hys
    have h2 := (continuous_fst.tendsto _).comp (tendsto_map'_iff.1 h1)
    rw [hc] at h2
    have h3 := (C.map.symm.continuous.tendsto _).comp h2
    rw [show C.map.symm p₁ = p₀ from
      (congrArg C.map.symm C.map_point).symm.trans (C.map.symm_apply_apply p₀)] at h3
    refine tendsto_iff_norm_sub_tendsto_zero.1 (h3.congr fun n => ?_)
    exact C.map.symm_apply_apply _
  have hyr' : Tendsto (fun n => ‖y n‖) atTop atTop :=
    tendsto_atTop_mono hyr (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h1 := key (fun n => (hy0 n).le) hyr' (tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun n => norm_nonneg _) (fun n => (hys n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat))
  set y' : ℕ → ℂ := fun n => ((‖y n‖ * s : ℝ) : ℂ) with hy'
  have hn (n) : ‖y' n‖ = ‖y n‖ := by simp [hy', hs]
  have h2 := key (y := y') (fun n => by simp [hy']) (by simpa only [hn] using hyr')
    (tendsto_const_nhds.congr fun n => by
      have : 0 < ‖y n‖ := (by positivity : (0 : ℝ) < n + 1).trans_le (hyr n)
      simp only [hy', Complex.ofReal_mul, Complex.arg_real_mul _ this])
  obtain ⟨r, -, hr⟩ := h.isAsymptoticToCylinder.exists_forall_ne c.norm_start c.length_pos hR
  obtain ⟨r', -, hr'⟩ := exists_symm_mem_puncturedHalf (D := D) e
  obtain ⟨n, h3, h4, h5, h6⟩ := ((h1.eventually_lt_const hε).and ((h2.eventually_lt_const hε).and
    ((hyr'.eventually_ge_atTop r).and (hyr'.eventually_ge_atTop r')))).exists
  have h7 := hZp _ (hyZ n) h3
  have h8 : (D.toFun ((D.endCoordinate e).symm (y' n))).1 = p₀ := by
    refine hZp _ (hZ ?_) h4
    have h9 := hr' (y' n) (by simp [hy']) (by rwa [hn])
    have h10 : ((D.endCoordinate e).symm (y' n)).im = 0 := by
      rcases e with _ | i
      · exact Complex.ofReal_im _
      · rw [endCoordinate_some_symm, hy', ← Complex.ofReal_inv, ← Complex.ofReal_sub,
          Complex.ofReal_im]
    have h11 : (D.endCoordinate e).symm (y' n) = (((D.endCoordinate e).symm (y' n)).re : ℂ) :=
      Complex.ext rfl (by rw [h10, Complex.ofReal_im])
    rw [h11]
    exact D.isDisc.boundary _ fun i hi => h9.2 i (by rw [h11, hi])
  refine (hr (y n) (y' n) (hy0 n).le h5 (by simp [hy']) (by rwa [hn]) (fun h => ?_)).2
    (hn n).symm ?_
  · exact (hy0 n).ne' (by rw [h]; simp [hy'])
  · exact (congrArg C.map h7).trans (congrArg C.map h8).symm

end Cobordism.Disc

end KnotContact
