/-
The strip on which the lane along the braid is a chart of the surface of genus two.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Lane

/-!
# The strip of the lane

Everywhere near its middle line the lane is given either by the root of the hole function or by
the meridian angle, so it is smooth and lies on the surface there; its velocity across the line
does not vanish, so on a strip it is immersive and, the knot being embedded, one to one.

## Main results

* `exists_lane`: the strip.
-/

open Set Filter Manifold3 Manifold3.TunnelOne
open scoped Topology ContDiff

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid
open Knot.SphereTunnel (S3)

variable {w : ℕ} {a : ℤ} {n : ℕ}

/-- Whole turns do not move the point. -/
theorem doubledPoint_add_int (W : ℝ × ℝ) (x : ℝ) (d : ℤ) :
    doubledPoint W (Real.pi * (x + d)) = doubledPoint W (Real.pi * x) := by
  rw [doubledPoint, doubledPoint, doubledVec, doubledVec,
    show 2 * (Real.pi * (x + d)) = 2 * (Real.pi * x) + d * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The points given by a root lie on the surface. -/
theorem rootPoint_mem {p : ℝ × ℝ} (hp : p ∈ rootZone) {y : S3}
    (hy : y.1 = doubledPoint (rootVector p) (Real.pi * p.1)) : y ∈ frontier sideOne := by
  have pos : ∀ {p : ℝ × ℝ}, p ∈ rootZone → p.2 ≠ 0 → ∀ {y : S3},
      y.1 = doubledPoint (rootVector p) (Real.pi * p.1) → y ∈ frontier sideOne := by
    intro p hp hq y hy
    set b := if 0 ≤ p.2 then -rootAngle p else rootAngle p
    have hc : Real.cos b = Real.cos (rootAngle p) := by simp only [b]; split <;> simp
    obtain rfl : y = surfacePoint b p.1 := Subtype.ext (hy.trans (by
      show _ = surfaceUnit b p.1
      rw [surfaceUnit_eq_doubledPoint]
      congr 1
      refine Prod.ext ?_ (axial_congr hc).symm
      rw [rootVector_fst hp]
      simp only [b]
      split <;> rfl))
    have hpos : 0 < holeFn b p.1 := by
      rw [holeFn_congr hc, holeFn_rootAngle hp]
      exact sq_pos_iff.2 hq
    exact mem_frontier_of_mem_sides (surfacePoint_mem_sideOne hpos.le)
      (surfacePoint_mem_sideTwo_of_pos hpos)
  by_cases hq : p.2 = 0
  swap
  · exact pos hp hq hy
  obtain ⟨x, q⟩ := p
  obtain rfl : q = 0 := hq
  let R : ℝ → S3 := fun q => ⟨doubledPoint (rootVector (x, q)) (Real.pi * x), doubledPoint_mem _ _⟩
  have hR : ContinuousAt R 0 := by
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    have hV : ContinuousAt (fun q => rootVector (x, q)) 0 :=
      (contDiffAt_rootVector hp).continuousAt.comp (f := fun q => (x, q))
        (continuous_const.prodMk continuous_id).continuousAt
    have hD : Continuous fun W : ℝ × ℝ => doubledPoint W (Real.pi * x) :=
      (contDiff_doubledPoint contDiff_id contDiff_const).continuous
    exact hD.continuousAt.comp hV
  obtain rfl : y = R 0 := Subtype.ext hy
  refine isClosed_frontier.mem_of_tendsto (hR.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (isOpen_rootZone.mem_nhds hp))] with q hq hz
  exact pos hz hq rfl

/-- The blended shift is smooth off the passage where the root is in the zone. -/
theorem contDiffAt_laneShift {p : ℝ × ℝ} (h0 : p.1 ≠ 0)
    (h : (p.1, rootBase p.1 + p.2) ∈ rootZone) : ContDiffAt ℝ ∞ laneShift p := by
  have hA : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => rootAngle (p.1, rootBase p.1 + p.2)) p :=
    (contDiffAt_rootAngle h).comp (f := fun p : ℝ × ℝ => (p.1, rootBase p.1 + p.2)) p
      (contDiffAt_fst.prodMk (((contDiff_rootBase.comp contDiff_fst).add contDiff_snd).contDiffAt))
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => laneCut p.1) p :=
    (contDiff_laneCut.comp contDiff_fst).contDiffAt
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ᶠ q : ℝ × ℝ in 𝓝 p, (if 0 ≤ q.1 then (1 : ℝ) else -1) = σ := by
    rcases lt_or_gt_of_ne h0 with h | h
    · have hn : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 < 0 :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds h
      exact ⟨-1, hn.mono fun q hq => if_neg (not_le.2 hq)⟩
    · have hn : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < q.1 :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds h
      exact ⟨1, hn.mono fun q hq => if_pos (le_of_lt hq)⟩
  refine ((hc.mul (contDiffAt_const (c := σ) |>.mul
      ((contDiffAt_const (c := seamAngle)).sub hA))).add
    (((contDiffAt_const (c := (1 : ℝ))).sub hc).mul contDiffAt_snd.neg)).congr_of_eventuallyEq ?_
  filter_upwards [hσ] with q hq
  rw [laneShift, hq]

/-- Near a passage the turns from it are an affine function. -/
theorem laneOffset_eventually (hw : 0 < w) {T : ℝ} (h : |laneOffset w T| < w / 2) :
    ∀ᶠ S in 𝓝 T, laneOffset w S = S - w * round (T / w) := by
  have hc : ContinuousAt (fun S : ℝ => |S - w * round (T / w)|) T := by fun_prop
  exact (hc.eventually (gt_mem_nhds h)).mono fun S hS => laneOffset_eq hw hS

/-- Off the passages the place of the braid is an affine function near by. -/
theorem braidPlace_eventually (hw : 0 < w) {T : ℝ} (h0 : laneOffset w T ≠ 0) :
    (0 < braidPlace w T) ∧ ∀ᶠ S in 𝓝 T, braidPlace w S = S - w * ⌊T / (w : ℝ)⌋ := by
  obtain ⟨p0, p1⟩ := braidPlace_mem hw T
  have hpos : 0 < braidPlace w T := p0.lt_of_ne fun e => h0 (abs_nonpos_iff.1 <| by
    have h := abs_laneOffset_le hw T ⌊T / (w : ℝ)⌋
    rwa [show T - w * ⌊T / (w : ℝ)⌋ = 0 from e.symm, abs_zero] at h)
  refine ⟨hpos, ?_⟩
  rw [braidPlace] at hpos p1
  filter_upwards [Ioo_mem_nhds (show (w : ℝ) * ⌊T / (w : ℝ)⌋ < T by linarith)
    (show T < w * (⌊T / (w : ℝ)⌋ + 1) by linarith)] with S hS
  exact braidPlace_eq hw hS.1.le hS.2

/-- Off the passage the middle line misses the hole. -/
theorem holeFn_laneAngle_pos (hw : 0 < w) (hn : 0 < n) {T : ℝ} (h0 : laneOffset w T ≠ 0) :
    0 < holeFn (laneAngle w a n (T, 0)) T := by
  obtain ⟨hpos, -⟩ := braidPlace_eventually hw h0
  have h := holeFn_braidAngle_pos (a := a) hw hn hpos (braidPlace_mem hw T).2
  rw [laneAngle, laneShift_zero, add_zero]
  rwa [show T = braidPlace w T + ((w * ⌊T / (w : ℝ)⌋ : ℤ) : ℝ) by
    rw [braidPlace]; push_cast; ring, holeFn_add_intCast, ← show T = braidPlace w T +
      ((w * ⌊T / (w : ℝ)⌋ : ℤ) : ℝ) by rw [braidPlace]; push_cast; ring]

/-- The side condition for the chart of the angle holds near a point off the passage. -/
theorem chart_eventually (hw : 0 < w) {T : ℝ} (h0 : laneOffset w T ≠ 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)), |laneOffset w p.1| ≤ 1 / 48 →
      (laneOffset w p.1, rootBase (laneOffset w p.1) + p.2) ∈ rootZone ∧
        0 < laneOffset w p.1 * (rootBase (laneOffset w p.1) + p.2) := by
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  rcases le_or_gt |laneOffset w T| (1 / 24) with hx | hx
  · set x := laneOffset w T
    set k := round (T / (w : ℝ))
    let u : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - w * k, rootBase (p.1 - w * k) + p.2)
    have hu : Continuous u := by
      have := contDiff_rootBase.continuous
      fun_prop
    have hu0 : u (T, 0) = (x, rootBase x) := by simp [u, x, k, laneOffset]
    have hz : (x, rootBase x) ∈ rootZone := (rootBase_spec (by linarith)).1
    have hs : 0 < x * rootBase x := by
      obtain ⟨hp, hm⟩ := rootBase_sign (show |x| < 1 by linarith)
      rcases lt_or_gt_of_ne h0 with h | h
      · exact mul_pos_of_neg_of_neg h (hm h)
      · exact mul_pos h (hp h)
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)), u p ∈ rootZone :=
      hu.continuousAt.preimage_mem_nhds (isOpen_rootZone.mem_nhds (hu0 ▸ hz))
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)), 0 < (u p).1 * (u p).2 :=
      ((continuous_fst.comp hu).mul (continuous_snd.comp hu)).continuousAt.eventually
        (lt_mem_nhds (by simpa [hu0] using hs))
    filter_upwards [h1, h2, (continuous_fst.tendsto (T, (0 : ℝ))).eventually
      (laneOffset_eventually hw (show |laneOffset w T| < w / 2 by linarith))] with p p1 p2 p3 _
    rw [p3]
    exact ⟨p1, p2⟩
  · have h : ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)), |p.1 - T| < |laneOffset w T| - 1 / 24 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hx)
    filter_upwards [h] with p hp hle
    have := abs_laneOffset_le hw T (round (p.1 / (w : ℝ)))
    have e : T - w * round (p.1 / (w : ℝ)) = laneOffset w p.1 - (p.1 - T) := by
      rw [laneOffset]; ring
    rw [e] at this
    have := abs_sub (laneOffset w p.1) (p.1 - T)
    linarith

/-- Near a point off the passage the angle of the lane is smooth. -/
theorem contDiffAt_laneAngle_eventually (hw : 0 < w) {T : ℝ} (h0 : laneOffset w T ≠ 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)), ContDiffAt ℝ ∞ (laneAngle w a n) p := by
  obtain ⟨-, hP⟩ := braidPlace_eventually hw h0
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hB : ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)), ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => braidAngle w a n (braidPlace w p.1)) p :=
    ((continuous_fst.tendsto (T, (0 : ℝ))).eventually hP.eventually_nhds).mono fun p hp =>
      (((contDiff_braidAngle (w := w) (a := a) (n := n)).comp
          (contDiff_fst.sub (contDiff_const (c := (w : ℝ) *
        ⌊T / (w : ℝ)⌋)))).contDiffAt).congr_of_eventuallyEq
        (((continuous_fst.tendsto p).eventually hp).mono fun q hq => by simp [hq])
  suffices hS : ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)),
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => laneShift (laneOffset w p.1, p.2)) p from
    (hB.and hS).mono fun p hp => hp.1.add hp.2
  rcases le_or_gt |laneOffset w T| (1 / 24) with hx | hx
  · set x := laneOffset w T
    set k := round (T / (w : ℝ))
    let v : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - w * k, p.2)
    have hv : ContDiff ℝ ∞ v := (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    let u : ℝ × ℝ → ℝ × ℝ := fun p => ((v p).1, rootBase (v p).1 + (v p).2)
    have hu : Continuous u := by
      have := contDiff_rootBase.continuous
      fun_prop
    have hu0 : u (T, 0) = (x, rootBase x) := by simp [u, v, x, k, laneOffset]
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)), u p ∈ rootZone :=
      hu.continuousAt.preimage_mem_nhds
        (isOpen_rootZone.mem_nhds (hu0 ▸ (rootBase_spec (show |x| ≤ 1 / 16 by linarith)).1))
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)), (v p).1 ≠ 0 :=
      (isOpen_ne_fun (continuous_fst.comp hv.continuous) continuous_const).mem_nhds
        (by simpa [v, x, k, laneOffset] using h0)
    filter_upwards [h1, h2, (continuous_fst.tendsto (T, (0 : ℝ))).eventually
      (laneOffset_eventually hw (show |laneOffset w T| < w / 2 by linarith)).eventually_nhds]
      with p p1 p2 p3
    exact ((contDiffAt_laneShift p2 p1).comp (f := v) p hv.contDiffAt).congr_of_eventuallyEq
      (((continuous_fst.tendsto p).eventually p3).mono fun q hq => by simp [v, k, hq])
  · have h : ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)), |p.1 - T| < |laneOffset w T| - 1 / 24 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hx)
    refine h.eventually_nhds.mono fun p hp => contDiff_snd.neg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hp] with q hq
    refine laneShift_of_le ?_ _
    have := abs_laneOffset_le hw T (round (q.1 / (w : ℝ)))
    rw [show T - w * round (q.1 / (w : ℝ)) = laneOffset w q.1 - (q.1 - T) by
      rw [laneOffset]; ring] at this
    have := abs_sub (laneOffset w q.1) (q.1 - T)
    linarith

/-- **Near its middle line the lane is smooth and on the surface.** -/
theorem lane_near (hw : 0 < w) (hn : 0 < n) (T : ℝ) : ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)),
    ContDiffAt ℝ ∞ (laneVector w a n) p ∧ lanePoint w a n p ∈ frontier sideOne := by
  by_cases h0 : laneOffset w T = 0
  · set k := round (T / (w : ℝ))
    let u : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - w * k, rootBase (p.1 - w * k) + p.2)
    have hu : ContDiff ℝ ∞ u := (contDiff_fst.sub contDiff_const).prodMk
      ((contDiff_rootBase.comp (contDiff_fst.sub contDiff_const)).add contDiff_snd)
    have hT : T - w * k = 0 := h0
    have hu0 : u (T, 0) = (0, rootBase 0) := by simp [u, hT]
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)), u p ∈ rootZone :=
        hu.continuous.continuousAt.preimage_mem_nhds
      (isOpen_rootZone.mem_nhds (hu0 ▸ (rootBase_spec (by norm_num)).1))
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)), |p.1 - w * k| < 1 / 48 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hT])
    filter_upwards [h1, h2.eventually_nhds] with p p1 p2
    refine ⟨((contDiffAt_rootVector p1).comp p hu.contDiffAt).congr_of_eventuallyEq
      (p2.mono fun q hq => laneVector_root hw hq.le), rootPoint_mem p1 ?_⟩
    rw [lanePoint_val, show laneVector w a n p = rootVector (u p) from
      laneVector_root hw p2.self_of_nhds.le]
    conv_lhs => rw [show p.1 = (u p).1 + ((w * k : ℤ) : ℝ) by simp [u]]
    exact doubledPoint_add_int _ _ _
  have hA := contDiffAt_laneAngle_eventually (a := a) (n := n) hw h0
  have hc : ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)), 0 < holeFn (laneAngle w a n p) p.1 := by
    refine Filter.Tendsto.eventually ?_ (lt_mem_nhds (holeFn_laneAngle_pos (a := a) hw hn h0))
    have hh : Continuous fun q : ℝ × ℝ => holeFn q.1 q.2 := by unfold holeFn meridRadius; fun_prop
    exact hh.continuousAt.comp (f := fun p => (laneAngle w a n p, p.1))
      ((hA.self_of_nhds).continuousAt.prodMk continuousAt_fst)
  filter_upwards [hA, hc, (chart_eventually hw h0).eventually_nhds] with p hpA hpc hp
  have he : laneVector w a n =ᶠ[𝓝 p]
      fun q => (surfaceHeight (laneAngle w a n q) q.1, axial (laneAngle w a n q)) :=
    hp.mono fun q hq => laneVector_chart hw hn hq
  refine ⟨(((contDiffAt_surfaceHeight (p := (laneAngle w a n p, p.1)) hpc).comp
    (f := fun q => (laneAngle w a n q, q.1)) p (hpA.prodMk contDiffAt_fst)).prodMk
      (contDiff_axial.contDiffAt.comp p hpA)).congr_of_eventuallyEq he, ?_⟩
  rw [show lanePoint w a n p = surfacePoint (laneAngle w a n p) p.1 from Subtype.ext (by
    show doubledPoint (laneVector w a n p) _ = surfaceUnit _ _
    rw [laneVector_chart hw hn hp.self_of_nhds, surfaceUnit_eq_doubledPoint])]
  exact mem_frontier_of_mem_sides (surfacePoint_mem_sideOne hpc.le)
    (surfacePoint_mem_sideTwo_of_pos hpc)

/-- The velocity of the lane across its middle line. -/
theorem exists_deriv_laneVector (hw : 0 < w) (hn : 0 < n) (T : ℝ) :
    ∃ v, v ≠ 0 ∧ HasDerivAt (fun r => laneVector w a n (T, r)) v 0 := by
  by_cases h0 : laneOffset w T = 0
  · set k := round (T / (w : ℝ))
    have hT : T - w * k = 0 := h0
    have hb : rootBase 0 = 0 := by simp [rootBase]
    have hz : ((0 : ℝ), (0 : ℝ)) ∈ rootZone := by
      have := (rootBase_spec (x := 0) (by norm_num)).1
      rwa [hb] at this
    have hV : DifferentiableAt ℝ (fun r => rootVector (0, r)) 0 :=
      ((contDiffAt_rootVector hz).differentiableAt (by simp)).comp (f := fun r => ((0 : ℝ), r)) 0
        ((differentiableAt_const _).prodMk differentiableAt_id)
    have e : ∀ r, laneVector w a n (T, r) = rootVector (0, r) := fun r => by
      rw [laneVector_root hw (show |T - w * k| ≤ 1 / 48 by rw [hT]; norm_num), hT, hb, zero_add]
    simp only [e]
    refine ⟨deriv (fun r => rootVector (0, r)) 0, fun hv => ?_, hV.hasDerivAt⟩
    have h0' : HasDerivAt (fun r => (rootVector (0, r)).1)
        (deriv (fun r => rootVector (0, r)) 0).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hV.hasDerivAt
    have h1 := h0'.unique (hasDerivAt_rootVector_zero hz)
    rw [hv, Prod.fst_zero, zero_eq_neg, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact (sin_rootAngle_pos hz).ne' h1
    · exact (Real.sqrt_pos.2 (heightFactor_pos _ _)).ne' h1
  set x := laneOffset w T
  obtain ⟨d, hd0, hd⟩ : ∃ d, d ≠ 0 ∧ HasDerivAt (fun r => laneShift (x, r)) d 0 := by
    rcases le_or_gt (1 / 24) |x| with hx | hx
    · exact ⟨-1, by norm_num, (hasDerivAt_id (0 : ℝ)).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun r => laneShift_of_le hx r)⟩
    have hz : (x, rootBase x) ∈ rootZone := (rootBase_spec (by linarith)).1
    have hR : HasDerivAt (fun q => rootAngle (x, q)) (2 * rootBase x /
        (√(rootDisc (x, rootBase x)) * (meridHalf * Real.sin (rootAngle (x, rootBase x)))))
        (rootBase x) := by
      have h := hasDerivAt_rootAngle (p := (x, rootBase x)) hz
      dsimp only at h
      exact h
    have hA : HasDerivAt (fun r => rootAngle (x, rootBase x + r)) (2 * rootBase x /
        (√(rootDisc (x, rootBase x)) * (meridHalf * Real.sin (rootAngle (x, rootBase x))))) 0 :=
      HasDerivAt.comp_const_add (rootBase x) 0 (by rwa [add_zero])
    have hL := (((hA.const_sub seamAngle).const_mul (if 0 ≤ x then (1 : ℝ) else -1)).const_mul
      (laneCut x)).add ((hasDerivAt_id (0 : ℝ)).neg.const_mul (1 - laneCut x))
    refine ⟨_, ?_, hL.congr_of_eventuallyEq (f₁ := fun r => laneShift (x, r))
      (Eventually.of_forall fun r => by simp [laneShift])⟩
    obtain ⟨hp, hm⟩ := rootBase_sign (show |x| < 1 by linarith)
    have hden : 0 < √(rootDisc (x, rootBase x)) *
        (meridHalf * Real.sin (rootAngle (x, rootBase x))) :=
      mul_pos (Real.sqrt_pos.2 hz.1) (mul_pos meridHalf_pos (sin_rootAngle_pos hz))
    have hv : 0 < (if 0 ≤ x then (1 : ℝ) else -1) * (2 * rootBase x /
        (√(rootDisc (x, rootBase x)) * (meridHalf * Real.sin (rootAngle (x, rootBase x))))) := by
      rcases lt_or_gt_of_ne h0 with h | h
      · rw [if_neg h.not_ge, neg_one_mul, neg_pos]
        exact div_neg_of_neg_of_pos (by linarith [hm h]) hden
      · rw [if_pos h.le, one_mul]
        exact div_pos (by linarith [hp h]) hden
    have hc0 : 0 ≤ laneCut x := Real.smoothTransition.nonneg _
    have hc1 : laneCut x ≤ 1 := Real.smoothTransition.le_one _
    generalize 2 * rootBase x / (√(rootDisc (x, rootBase x)) *
      (meridHalf * Real.sin (rootAngle (x, rootBase x)))) = d at hv ⊢
    generalize (if 0 ≤ x then (1 : ℝ) else -1) = σ at hv ⊢
    generalize laneCut x = c at hc0 hc1 ⊢
    intro hsum
    rcases hc0.eq_or_lt with hc | hc
    · rw [← hc] at hsum; linarith
    · linarith [mul_pos hc hv]
  have hA : HasDerivAt (fun r => laneAngle w a n (T, r)) d 0 :=
    hd.const_add (braidAngle w a n (braidPlace w T))
  obtain ⟨v, hv0, hv⟩ := exists_deriv_surface (holeFn_laneAngle_pos (a := a) hw hn h0)
  refine ⟨d • v, smul_ne_zero hd0 hv0, (hv.scomp (0 : ℝ) hA).congr_of_eventuallyEq ?_⟩
  exact (((continuous_const.prodMk continuous_id).tendsto (0 : ℝ)).eventually
    (chart_eventually hw h0)).mono fun r hr => laneVector_chart hw hn hr

/-- **The lane is immersive along its middle line.** -/
theorem injective_fderiv_lane (hw : 0 < w) (hn : 0 < n) (T : ℝ) :
    Function.Injective (fderiv ℝ
      (fun p => (lanePoint w a n p : EuclideanSpace ℝ (Fin 4))) (T, 0)) := by
  obtain ⟨v, hv0, hv⟩ := exists_deriv_laneVector (a := a) hw hn T
  have hW : DifferentiableAt ℝ (laneVector w a n) (T, 0) :=
    (lane_near hw hn T).self_of_nhds.1.differentiableAt (by simp)
  set F := fun p => (lanePoint w a n p : EuclideanSpace ℝ (Fin 4)) with hFdef
  have hF : DifferentiableAt ℝ F (T, 0) :=
    ((contDiff_doubledPoint (E := (ℝ × ℝ) × ℝ) (W := Prod.fst) contDiff_fst
      (contDiff_snd)).differentiable (by simp) _).comp (T, (0 : ℝ))
        (f := fun p : ℝ × ℝ => (laneVector w a n p, Real.pi * p.1))
        (hW.prodMk (differentiableAt_fst.const_mul _))
  rw [injective_iff_map_eq_zero]
  intro u hu
  -- the vector before scaling is a smooth function of the point
  let Φ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y =>
    (√(y 2 ^ 2 + y 3 ^ 2))⁻¹ • y
  have hΦ : ∀ p, Φ (F p) = doubledVec (laneVector w a n p) (Real.pi * p.1) := fun p => by
    have hpos : 0 < (√((laneVector w a n p).1 ^ 2 + (laneVector w a n p).2 ^ 2 + 1))⁻¹ :=
      inv_pos.2 (Real.sqrt_pos.2 (by positivity))
    simp only [Φ, F, lanePoint_val, doubledPoint]
    generalize (√((laneVector w a n p).1 ^ 2 + (laneVector w a n p).2 ^ 2 + 1))⁻¹ = c at hpos
    rw [show √((c • doubledVec (laneVector w a n p) (Real.pi * p.1)) 2 ^ 2 +
        (c • doubledVec (laneVector w a n p) (Real.pi * p.1)) 3 ^ 2) = c by
      simp [doubledVec, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, Real.sqrt_sq hpos.le],
      inv_smul_smul₀ hpos.ne']
  have hne : F (T, 0) 2 ^ 2 + F (T, 0) 3 ^ 2 ≠ 0 := fun h0 => by
    have e2 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 2) (hΦ (T, 0))
    have e3 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 3) (hΦ (T, 0))
    simp [Φ, h0, doubledVec] at e2 e3
    have := Real.sin_sq_add_cos_sq (2 * (Real.pi * T))
    rw [← e2, ← e3] at this
    norm_num at this
  have hΦd : DifferentiableAt ℝ Φ (F (T, 0)) := by
    have h2 : ∀ i : Fin 4, DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) => y i)
        (F (T, 0)) := fun i =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)).differentiableAt
    exact ((((h2 2).pow 2).add ((h2 3).pow 2)).sqrt hne |>.inv
      (fun h => hne (Real.sqrt_eq_zero (by positivity) |>.1 h))).smul differentiableAt_id
  have hγ : HasDerivAt (fun h : ℝ => (T, (0 : ℝ)) + h • u) u 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (T, (0 : ℝ)))
  have hline : HasDerivAt (fun h : ℝ => doubledVec (laneVector w a n ((T, 0) + h • u))
      (Real.pi * ((T, (0 : ℝ)) + h • u).1)) 0 0 := by
    have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (l := F) (0 : ℝ) hF.hasFDerivAt hγ (by simp)
    rw [hu] at h1
    have h2 := HasFDerivAt.comp_hasDerivAt_of_eq (l := Φ) (0 : ℝ) hΦd.hasFDerivAt h1 (by simp)
    rw [map_zero] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun h => (hΦ _).symm)
  have hc : ∀ i, HasDerivAt (fun h : ℝ => doubledVec (laneVector w a n ((T, 0) + h • u))
      (Real.pi * ((T, (0 : ℝ)) + h • u).1) i) 0 0 := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hline
  -- no velocity along the turns
  have hθ : HasDerivAt (fun h : ℝ => 2 * (Real.pi * (T + h * u.1))) (2 * (Real.pi * u.1)) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_add T).const_mul
      Real.pi).const_mul 2
  have c2 : HasDerivAt (fun h : ℝ => Real.cos (2 * (Real.pi * (T + h * u.1)))) 0 0 := by
    simpa [doubledVec] using hc 2
  have c3 : HasDerivAt (fun h : ℝ => Real.sin (2 * (Real.pi * (T + h * u.1)))) 0 0 := by
    simpa [doubledVec] using hc 3
  have d2 := hθ.cos.unique c2
  have d3 := hθ.sin.unique c3
  simp only [zero_mul, add_zero] at d2 d3
  have hu1 : u.1 = 0 := by
    have h : 2 * (Real.pi * u.1) = 0 := by
      linear_combination Real.cos (2 * (Real.pi * T)) * d3 -
        Real.sin (2 * (Real.pi * T)) * d2 -
        2 * (Real.pi * u.1) * Real.sin_sq_add_cos_sq (2 * (Real.pi * T))
    simpa [Real.pi_ne_zero] using h
  have hu2 : u.2 • v = 0 := by
    have c01 : HasDerivAt (fun h : ℝ => laneVector w a n ((T, 0) + h • u)) 0 0 := by
      have := ((hc 0).prodMk (hc 1))
      simpa [doubledVec, Prod.mk_zero_zero] using this
    have hv' := HasDerivAt.scomp_of_eq (g₁ := fun r => laneVector w a n (T, r))
      (h := fun h : ℝ => h * u.2) (0 : ℝ) hv
      (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const u.2) (by simp)
    refine hv'.unique (c01.congr_of_eventuallyEq (Eventually.of_forall fun h => ?_))
    show laneVector w a n (T, h * u.2) = laneVector w a n ((T, 0) + h • u)
    congr 1
    simp [Prod.ext_iff, hu1]
  exact Prod.ext hu1 ((smul_eq_zero.1 hu2).resolve_right hv0)

/-- **The strip.**  Near its middle line the lane is a chart of the surface. -/
theorem exists_lane (hw : 0 < w) (hn : 0 < n) : ∃ ε > 0,
    (∀ p : ℝ × ℝ, |p.2| < ε →
      ContDiffAt ℝ ∞ (fun p => (lanePoint w a n p : EuclideanSpace ℝ (Fin 4))) p ∧
      Function.Injective (fderiv ℝ
        (fun p => (lanePoint w a n p : EuclideanSpace ℝ (Fin 4))) p) ∧
      lanePoint w a n p ∈ frontier sideOne) ∧
    ∀ p q : ℝ × ℝ, |p.2| < ε → |q.2| < ε → lanePoint w a n p = lanePoint w a n q →
      p.2 = q.2 ∧ ∃ m : ℤ, p.1 = q.1 + w * m := by
  set F := fun p => (lanePoint w a n p : EuclideanSpace ℝ (Fin 4)) with hFdef
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hper : ∀ p : ℝ × ℝ, F (p.1 + w, p.2) = F p := fun p =>
    congrArg Subtype.val (lanePoint_add_period hw p)
  have hsmooth : ∀ T, ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)), ContDiffAt ℝ ∞ F p ∧
      lanePoint w a n p ∈ frontier sideOne := fun T =>
    (lane_near hw hn T).mono fun p hp =>
      ⟨((contDiff_doubledPoint (E := (ℝ × ℝ) × ℝ) (W := Prod.fst) contDiff_fst
        contDiff_snd).contDiffAt).comp p
          (f := fun p : ℝ × ℝ => (laneVector w a n p, Real.pi * p.1))
          (hp.1.prodMk (contDiffAt_const.mul contDiffAt_fst)), hp.2⟩
  have hall : ∀ T, ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)), ContDiffAt ℝ ∞ F p ∧
      Function.Injective (fderiv ℝ F p) ∧ lanePoint w a n p ∈ frontier sideOne := fun T => by
    have hd : ∀ᶠ p : ℝ × ℝ in 𝓝 (T, (0 : ℝ)), Function.Injective (fderiv ℝ F p) :=
      ((hsmooth T).self_of_nhds.1.continuousAt_fderiv (by simp)).preimage_mem_nhds
        (ContinuousLinearMap.isOpen_injective.mem_nhds (injective_fderiv_lane hw hn T))
    filter_upwards [hsmooth T, hd] with p hp hp'
    exact ⟨hp.1, hp', hp.2⟩
  obtain ⟨ε₁, hε₁, h1⟩ := exists_strip hw' (fun p => by
    have e : (fun q : ℝ × ℝ => F (q + ((w : ℝ), 0))) = F := funext fun q => by
      simpa [Prod.add_def] using hper q
    have hp : p + ((w : ℝ), (0 : ℝ)) = (p.1 + w, p.2) := by simp [Prod.add_def]
    have e1 : ContDiffAt ℝ ∞ F (p.1 + w, p.2) ↔ ContDiffAt ℝ ∞ F p := by
      rw [← hp]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h' := h.comp p (f := fun q : ℝ × ℝ => q + ((w : ℝ), 0))
          ((contDiff_id.add contDiff_const).contDiffAt)
        simp only [Function.comp_def] at h'
        rwa [e] at h'
      · have e' : (fun q : ℝ × ℝ => F (q - ((w : ℝ), 0))) = F := funext fun q => by
          have := hper (q.1 - w, q.2)
          simpa [Prod.sub_def] using this.symm
        have h' := ContDiffAt.comp (g := F) (f := fun q : ℝ × ℝ => q - ((w : ℝ), 0))
          (p + ((w : ℝ), (0 : ℝ))) (by rwa [add_sub_cancel_right])
          ((contDiff_id.sub contDiff_const).contDiffAt)
        simp only [Function.comp_def] at h'
        rwa [e'] at h'
    have e2 : fderiv ℝ F (p.1 + w, p.2) = fderiv ℝ F p := by
      rw [← hp]
      conv_rhs => rw [← e]
      exact (fderiv_comp_add_right ((w : ℝ), (0 : ℝ))).symm
    rw [e2, lanePoint_add_period hw]
    exact propext (and_congr_left' e1)) hall
  obtain ⟨ε₂, hε₂, h2⟩ := exists_injective_strip hw' hper
    (fun t => (hsmooth t).self_of_nhds.1.of_le (by simp))
    (injective_fderiv_lane hw hn) fun s t h => by
      have h' : lanePoint w a n (s, 0) = lanePoint w a n (t, 0) := Subtype.ext h
      rw [lanePoint_zero hw hn, lanePoint_zero hw hn] at h'
      obtain ⟨-, m, hm⟩ := (braidKnot hw hn a).injective h'
      refine ⟨m, ?_⟩
      field_simp at hm
      linarith
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp => h1 p (hp.trans_le (min_le_left _ _)),
    fun p q hp hq h => h2 p q (hp.trans_le (min_le_right _ _)) (hq.trans_le (min_le_right _ _))
      (congrArg Subtype.val h)⟩

end FloerLinks.Greene.Sporadic
