/-
Families of diffeomorphisms of the slab and their time slopes.
-/
import Canon.Lemmas.Analysis.ConvexPrimitive
import Canon.Lemmas.GaugeAnalysis.FoamIsotopy.Basic

/-!
# Families of diffeomorphisms of the slab

A family of diffeomorphisms of `[0, 1] × ℝ³` that fix the boundary multiplies the time near `0`
by a positive smooth function, its time slope.  The mirror image of such a family in time is
another one.

## Main results

* `GaugeAnalysis.FoamIsotopy.time_eq_mul_slope`, `slope_pos`: the time slope and its sign.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace GaugeAnalysis.FoamIsotopy

open InstantonWeb

/-- A smooth family of diffeomorphisms `h` of the slab fixing its boundary, with the family `k`
of their inverses. -/
structure IsSlabFamily (h k : ℝ × SpaceTime → SpaceTime) : Prop where
  /-- The family is smooth. -/
  smooth_left : ContDiffOn ℝ ∞ h (univ ×ˢ Foam.slab)
  /-- The family of inverses is smooth. -/
  smooth_right : ContDiffOn ℝ ∞ k (univ ×ˢ Foam.slab)
  /-- The family keeps the slab. -/
  mapsTo_left : ∀ s, ∀ q ∈ Foam.slab, h (s, q) ∈ Foam.slab
  /-- The family of inverses keeps the slab. -/
  mapsTo_right : ∀ s, ∀ q ∈ Foam.slab, k (s, q) ∈ Foam.slab
  /-- The second family undoes the first. -/
  left_inv : ∀ s, ∀ q ∈ Foam.slab, k (s, h (s, q)) = q
  /-- The first family undoes the second. -/
  right_inv : ∀ s, ∀ q ∈ Foam.slab, h (s, k (s, q)) = q
  /-- The boundary is fixed. -/
  fixed : ∀ s, ∀ q ∈ Foam.slab, q.1 = 0 ∨ q.1 = 1 → h (s, q) = q

variable {h k : ℝ × SpaceTime → SpaceTime}

/-- The inverses form a family of diffeomorphisms of the slab fixing its boundary. -/
theorem IsSlabFamily.symm (H : IsSlabFamily h k) : IsSlabFamily k h where
  smooth_left := H.smooth_right
  smooth_right := H.smooth_left
  mapsTo_left := H.mapsTo_right
  mapsTo_right := H.mapsTo_left
  left_inv := H.right_inv
  right_inv := H.left_inv
  fixed s q hq hb := by
    conv_lhs => rw [← H.fixed s q hq hb]
    exact H.left_inv s q hq

/-- The mirror image in time of an event. -/
def mirrorTime (q : SpaceTime) : SpaceTime :=
  (1 - q.1, q.2)

/-- The mirror image in time is an involution. -/
theorem mirrorTime_mirrorTime (q : SpaceTime) : mirrorTime (mirrorTime q) = q := by
  simp [mirrorTime]

/-- The mirror image in time keeps the slab. -/
theorem mirrorTime_mem {q : SpaceTime} (hq : q ∈ Foam.slab) : mirrorTime q ∈ Foam.slab :=
  ⟨⟨by simp only [mirrorTime]; linarith [hq.1.2], by simp only [mirrorTime]; linarith [hq.1.1]⟩,
    mem_univ _⟩

/-- The mirror image in time is smooth. -/
theorem contDiff_mirrorTime : ContDiff ℝ ∞ mirrorTime :=
  (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

/-- The mirror image in time of a family. -/
def mirrorFamily (h : ℝ × SpaceTime → SpaceTime) (p : ℝ × SpaceTime) : SpaceTime :=
  mirrorTime (h (p.1, mirrorTime p.2))

/-- The mirror image in time of a family of diffeomorphisms of the slab fixing its boundary is
one. -/
theorem IsSlabFamily.mirror (H : IsSlabFamily h k) :
    IsSlabFamily (mirrorFamily h) (mirrorFamily k) where
  smooth_left := contDiff_mirrorTime.comp_contDiffOn (H.smooth_left.comp
    (contDiff_fst.prodMk (contDiff_mirrorTime.comp contDiff_snd)).contDiffOn
    fun _ hp => ⟨mem_univ _, mirrorTime_mem hp.2⟩)
  smooth_right := contDiff_mirrorTime.comp_contDiffOn (H.smooth_right.comp
    (contDiff_fst.prodMk (contDiff_mirrorTime.comp contDiff_snd)).contDiffOn
    fun _ hp => ⟨mem_univ _, mirrorTime_mem hp.2⟩)
  mapsTo_left s q hq := mirrorTime_mem (H.mapsTo_left s _ (mirrorTime_mem hq))
  mapsTo_right s q hq := mirrorTime_mem (H.mapsTo_right s _ (mirrorTime_mem hq))
  left_inv s q hq := by
    simp only [mirrorFamily, mirrorTime_mirrorTime]
    rw [H.left_inv s _ (mirrorTime_mem hq), mirrorTime_mirrorTime]
  right_inv s q hq := by
    simp only [mirrorFamily, mirrorTime_mirrorTime]
    rw [H.right_inv s _ (mirrorTime_mem hq), mirrorTime_mirrorTime]
  fixed s q hq hb := by
    simp only [mirrorFamily]
    rw [H.fixed s _ (mirrorTime_mem hq) ?_, mirrorTime_mirrorTime]
    simp only [mirrorTime]
    rcases hb with hb | hb
    · right; linarith
    · left; linarith

/-- The parameters and events of a slab form a convex set. -/
theorem convex_domain : Convex ℝ ((univ : Set ℝ) ×ˢ Foam.slab) :=
  convex_univ.prod ((convex_Icc 0 1).prod convex_univ)

/-- The parameters and events of a slab have unique derivatives. -/
theorem uniqueDiffOn_domain : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Foam.slab) :=
  uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)

/-- The derivative of the time along the time direction. -/
def timeRate (h : ℝ × SpaceTime → SpaceTime) (p : ℝ × SpaceTime) : ℝ :=
  fderivWithin ℝ (fun z => (h z).1) (univ ×ˢ Foam.slab) p (0, (1, 0))

/-- The time slope: the mean derivative of the time along the segment from the boundary at time
zero. -/
def slope (h : ℝ × SpaceTime → SpaceTime) (p : ℝ × SpaceTime) : ℝ :=
  ∫ v in (0 : ℝ)..1, timeRate h (p.1, (v * p.2.1, p.2.2))

/-- The derivative of the time along the time direction is smooth up to the boundary. -/
theorem IsSlabFamily.contDiffOn_timeRate (H : IsSlabFamily h k) :
    ContDiffOn ℝ ∞ (timeRate h) (univ ×ˢ Foam.slab) :=
  (H.smooth_left.fst.fderivWithin uniqueDiffOn_domain (by simp)).clm_apply contDiffOn_const

/-- The segment from the boundary at time zero stays in the slab. -/
theorem segment_mem_domain {p : ℝ × SpaceTime} (hp : p ∈ (univ : Set ℝ) ×ˢ Foam.slab) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    ((p.1, (v * p.2.1, p.2.2)) : ℝ × SpaceTime) ∈ (univ : Set ℝ) ×ˢ Foam.slab :=
  ⟨mem_univ _, ⟨mul_nonneg hv.1 hp.2.1.1, mul_le_one₀ hv.2 hp.2.1.1 hp.2.1.2⟩, mem_univ _⟩

/-- The time slope is smooth up to the boundary. -/
theorem IsSlabFamily.contDiffOn_slope (H : IsSlabFamily h k) :
    ContDiffOn ℝ ∞ (slope h) (univ ×ˢ Foam.slab) :=
  ConvexPrimitive.contDiffOn_parametric_integral convex_domain uniqueDiffOn_domain
    (f := fun z : (ℝ × SpaceTime) × ℝ => timeRate h (z.1.1, (z.2 * z.1.2.1, z.1.2.2)))
    (H.contDiffOn_timeRate.comp
      ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.mul (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).prodMk
          (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))).contDiffOn
      fun _ hz => segment_mem_domain hz.1 hz.2)

/-- The new time is the old time times the time slope. -/
theorem IsSlabFamily.time_eq_mul_slope (H : IsSlabFamily h k) {p : ℝ × SpaceTime}
    (hp : p ∈ (univ : Set ℝ) ×ˢ Foam.slab) : (h p).1 = p.2.1 * slope h p := by
  obtain ⟨s, τ, x⟩ := p
  let c : ℝ → ℝ × SpaceTime := fun v => (s, (v * τ, x))
  have hc : MapsTo c (Icc 0 1) (univ ×ˢ Foam.slab) := fun v hv => segment_mem_domain hp hv
  have hcc : Continuous c := by fun_prop
  have hT : ContDiffOn ℝ ∞ (fun z => (h z).1) (univ ×ˢ Foam.slab) := H.smooth_left.fst
  have hder : ∀ v ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun v => (h (c v)).1) (τ * timeRate h (c v)) v := by
    intro v hv
    have h1 := (hT.differentiableOn (by simp) _ (hc (Ioo_subset_Icc_self hv))).hasFDerivWithinAt
    have h2 : HasDerivWithinAt c (0, ((1 : ℝ) * τ, (0 : Space))) (Icc 0 1) v :=
      ((hasDerivAt_const v s).prodMk
        (((hasDerivAt_id v).mul_const τ).prodMk (hasDerivAt_const v x))).hasDerivWithinAt
    have h3 := (h1.comp_hasDerivWithinAt v h2 hc).hasDerivAt (Icc_mem_nhds hv.1 hv.2)
    refine h3.congr_deriv ?_
    simp only [timeRate, c]
    rw [← smul_eq_mul τ ((fderivWithin _ _ _ _) _), ← map_smul, Prod.smul_mk, Prod.smul_mk,
      smul_zero, smul_zero, smul_eq_mul, mul_one, one_mul]
  have hint : IntervalIntegrable (fun v => τ * timeRate h (c v)) volume 0 1 :=
    ((H.contDiffOn_timeRate.continuousOn.comp hcc.continuousOn hc).const_smul τ
      ).intervalIntegrable_of_Icc zero_le_one
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hT.continuousOn.comp hcc.continuousOn hc) hder hint
  rw [intervalIntegral.integral_const_mul] at h4
  simp only [c, Function.comp_apply, one_mul, zero_mul] at h4
  rw [H.fixed s (0, x) ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩ (Or.inl rfl), sub_zero] at h4
  exact h4.symm

/-- Inside the slab a family keeps the time away from `0`. -/
theorem IsSlabFamily.time_pos (H : IsSlabFamily h k) {s : ℝ} {q : SpaceTime}
    (hq : q ∈ Foam.slab) (h0 : 0 < q.1) : 0 < (h (s, q)).1 := by
  refine ((H.mapsTo_left s q hq).1.1).lt_of_ne fun e => h0.ne ?_
  have hk := H.symm.fixed s _ (H.mapsTo_left s q hq) (Or.inl e.symm)
  rw [H.left_inv s q hq] at hk
  rw [hk]
  exact e

/-- The time slope is positive. -/
theorem IsSlabFamily.slope_pos (H : IsSlabFamily h k) {p : ℝ × SpaceTime}
    (hp : p ∈ (univ : Set ℝ) ×ˢ Foam.slab) : 0 < slope h p := by
  have hpos : ∀ z ∈ (univ : Set ℝ) ×ˢ Foam.slab, 0 < z.2.1 → 0 < slope h z := fun z hz h0 => by
    have e := H.time_eq_mul_slope hz
    have := H.time_pos (s := z.1) hz.2 h0
    exact pos_of_mul_pos_right (e ▸ this) h0.le
  rcases eq_or_lt_of_le hp.2.1.1 with h0 | h0
  swap
  · exact hpos p hp h0
  obtain ⟨s, τ, x⟩ := p
  simp only at h0
  subst h0
  have hc : ContinuousWithinAt (fun t => slope h (s, (t, x))) (Icc (0 : ℝ) 1) 0 :=
    ContinuousWithinAt.comp (x := (0 : ℝ)) (g := slope h)
      (f := fun t : ℝ => ((s, (t, x)) : ℝ × SpaceTime)) (t := (univ : Set ℝ) ×ˢ Foam.slab)
      (H.contDiffOn_slope.continuousOn _ hp)
      (by fun_prop : Continuous fun t : ℝ => ((s, (t, x)) : ℝ × SpaceTime)).continuousWithinAt
      fun t ht => ⟨mem_univ _, ht, mem_univ _⟩
  have hge : 0 ≤ slope h (s, (0, x)) := by
    have hne : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioc zero_ne_one]; simp)
    refine ge_of_tendsto (hc.mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hpos (s, (t, x)) ⟨mem_univ _, Ioc_subset_Icc_self ht, mem_univ _⟩ ht.1).le
  refine hge.lt_of_ne fun hzero => ?_
  set W : Set (ℝ × SpaceTime) := univ ×ˢ Foam.slab with hW
  set p₀ : ℝ × SpaceTime := (s, (0, x)) with hp₀
  have hslope : slope h p₀ = timeRate h p₀ := by
    simp [slope, p₀]
  have hh := (H.smooth_left.differentiableOn (by simp) p₀ hp).hasFDerivWithinAt
  set L := fderivWithin ℝ h W p₀
  have hTd : timeRate h p₀ = (L (0, (1, 0))).1 := by
    rw [timeRate, hh.fst.fderivWithin (uniqueDiffOn_domain p₀ hp)]
    rfl
  set b := (L (0, (1, 0))).2
  -- along the boundary the family is the identity
  have hbdry : L (0, (0, b)) = (0, b) := by
    have hc2 : HasDerivAt (fun v : ℝ => ((s, (0, x + v • b)) : ℝ × SpaceTime))
        (0, (0, (1 : ℝ) • b)) 0 :=
      (hasDerivAt_const _ s).prodMk ((hasDerivAt_const _ _).prodMk
        (((hasDerivAt_id _).smul_const b).const_add x))
    have h1 : HasDerivAt (fun v : ℝ => h (s, (0, x + v • b))) (L (0, (0, (1 : ℝ) • b))) 0 :=
      hh.comp_hasDerivAt_of_eq 0 hc2
        (Eventually.of_forall fun v => ⟨mem_univ _, ⟨le_rfl, zero_le_one⟩, mem_univ _⟩)
        (by simp [p₀])
    have h2 : (fun v : ℝ => h (s, (0, x + v • b))) = fun v => ((0 : ℝ), x + v • b) :=
      funext fun v => H.fixed s _ ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩ (Or.inl rfl)
    rw [h2] at h1
    have h3 := h1.unique ((hasDerivAt_const _ _).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const b).const_add x))
    simpa using h3
  -- the derivative of the family is injective
  have hinj : ∀ w : SpaceTime, L (0, w) = 0 → w = 0 := by
    intro w hw
    have hΦ : HasFDerivWithinAt (fun z : ℝ × SpaceTime => (z.1, h z))
        ((ContinuousLinearMap.fst ℝ ℝ SpaceTime).prod L) W p₀ :=
      hasFDerivWithinAt_fst.prodMk hh
    have himg : (p₀.1, h p₀) ∈ W := ⟨mem_univ _, H.mapsTo_left _ _ hp.2⟩
    have hmaps : MapsTo (fun z : ℝ × SpaceTime => (z.1, h z)) W W :=
      fun z hz => ⟨mem_univ _, H.mapsTo_left _ _ hz.2⟩
    have hk := (H.smooth_right.differentiableOn (by simp) _ himg).hasFDerivWithinAt
    have hcomp := hk.comp (f := fun z : ℝ × SpaceTime => (z.1, h z)) p₀ hΦ hmaps
    have hid : HasFDerivWithinAt (fun z : ℝ × SpaceTime => z.2)
        (ContinuousLinearMap.snd ℝ ℝ SpaceTime) W p₀ := hasFDerivWithinAt_snd
    have e := (uniqueDiffOn_domain p₀ hp).eq hcomp (hid.congr
      (fun z hz => H.left_inv z.1 z.2 hz.2) (H.left_inv _ _ hp.2))
    have := congrArg (fun T : (ℝ × SpaceTime) →L[ℝ] SpaceTime => T (0, w)) e
    simpa [hw, ← Prod.zero_eq_mk] using this.symm
  have hw : L (0, ((1 : ℝ), -b + (0 : Space))) = 0 := by
    have e : ((0 : ℝ), ((1 : ℝ), -b + (0 : Space))) =
        ((0 : ℝ), ((1 : ℝ), (0 : Space))) - ((0 : ℝ), ((0 : ℝ), b)) := by simp
    rw [e, map_sub, hbdry]
    refine Prod.ext ?_ (by simp [b])
    rw [Prod.fst_sub, ← hTd, ← hslope, ← hzero]
    simp
  exact one_ne_zero (congrArg Prod.fst (hinj _ hw))

end GaugeAnalysis.FoamIsotopy

end
