/-
Cuts read off crossing times.
-/
import Canon.Lemmas.HandleCalculus.Corner.FunctionTube
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Cuts

/-!
# Cuts from crossing times

The crossing time of a cut, shifted by a multiple of a function constant along orbits and clamped,
is a cut with the same orbits crossing it.  With the difference of the crossing times of two cuts
over the same zeros as the shift it interpolates between them, linearly in crossing times.

## Main definitions and results

* `HandleCalculus.Trisect.clampTime`: odd, the identity near zero, constant far from it.
* `HandleCalculus.Trisect.timeCut φ h S t`: the clamped shifted crossing time.
* `HandleCalculus.Trisect.IsTimeShift.contMDiff_timeCut`, `isFlowCut_timeCut`.
* `HandleCalculus.Trisect.isTimeShift_crossTime_sub`: the shift between two cuts.
-/

noncomputable section

open Set Filter Function Canon IsFlowCut
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- Odd, the identity on `[-3/4, 3/4]` and constant outside `[-5/4, 5/4]`. -/
def clampTime (t : ℝ) : ℝ := (softAbs (1 / 4) (t + 1) - softAbs (1 / 4) (t - 1)) / 2

/-- Clamping is smooth. -/
theorem contDiff_clampTime : ContDiff ℝ ∞ clampTime :=
  (((contDiff_softAbs _).comp (contDiff_id.add contDiff_const)).sub
    ((contDiff_softAbs _).comp (contDiff_id.sub contDiff_const))).div_const _

/-- Clamping is odd. -/
theorem clampTime_neg (t : ℝ) : clampTime (-t) = -clampTime t := by
  rw [clampTime, clampTime, show -t + 1 = -(t - 1) by ring, show -t - 1 = -(t + 1) by ring,
    softAbs_neg, softAbs_neg]
  ring

/-- Clamping fixes small times. -/
theorem clampTime_eq_self {t : ℝ} (h : |t| ≤ 3 / 4) : clampTime t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [clampTime, softAbs_eq_abs (by norm_num) (le_abs.2 (Or.inl (by linarith))),
    softAbs_eq_abs (by norm_num) (le_abs.2 (Or.inr (by linarith))), abs_of_pos (by linarith),
    abs_of_neg (by linarith)]
  ring

/-- Clamping takes late times to one. -/
theorem clampTime_eq_one {t : ℝ} (h : 5 / 4 ≤ t) : clampTime t = 1 := by
  rw [clampTime, softAbs_eq_abs (by norm_num) (le_abs.2 (Or.inl (by linarith))),
    softAbs_eq_abs (by norm_num) (le_abs.2 (Or.inl (by linarith))), abs_of_pos (by linarith),
    abs_of_pos (by linarith)]
  ring

/-- Clamping takes early times to minus one. -/
theorem clampTime_eq_neg_one {t : ℝ} (h : t ≤ -(5 / 4)) : clampTime t = -1 := by
  rw [← neg_neg t, clampTime_neg, clampTime_eq_one (by linarith)]

/-- Clamping keeps positive times positive. -/
theorem clampTime_pos {t : ℝ} (h : 0 < t) : 0 < clampTime t := by
  rcases le_or_gt t (3 / 4) with h1 | h1
  · rwa [clampTime_eq_self (abs_le.2 ⟨by linarith, h1⟩)]
  rcases le_or_gt (5 / 4) t with h2 | h2
  · rw [clampTime_eq_one h2]; exact one_pos
  have e := softAbs_le (by norm_num : (0 : ℝ) < 1 / 4) (t - 1)
  have : |t - 1| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [clampTime,
    softAbs_eq_abs (by norm_num) (le_abs.2 (Or.inl (by linarith : (1 : ℝ) / 4 ≤ t + 1))),
    abs_of_pos (by linarith)]
  linarith

/-- Clamping keeps the sign. -/
theorem clampTime_nonpos_iff {t : ℝ} : clampTime t ≤ 0 ↔ t ≤ 0 := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · have := clampTime_pos (neg_pos.2 h)
    rw [clampTime_neg] at this
    exact iff_of_true (by linarith) h.le
  · rw [clampTime_eq_self (by norm_num)]
  · exact iff_of_false (clampTime_pos h).not_ge h.not_ge

/-- Clamping keeps the sign. -/
theorem clampTime_nonneg_iff {t : ℝ} : 0 ≤ clampTime t ↔ 0 ≤ t := by
  rw [← neg_nonpos, ← clampTime_neg, clampTime_nonpos_iff, neg_nonpos]

/-- Clamping vanishes only at time zero. -/
theorem clampTime_eq_zero_iff {t : ℝ} : clampTime t = 0 ↔ t = 0 := by
  rw [le_antisymm_iff, clampTime_nonpos_iff, clampTime_nonneg_iff, ← le_antisymm_iff]

/-- Clamping has rate one at time zero. -/
theorem hasDerivAt_clampTime_zero : HasDerivAt clampTime 1 0 :=
  (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq <| by
    filter_upwards [eventually_abs_sub_lt (0 : ℝ) (show (0 : ℝ) < 3 / 4 by norm_num)] with t ht
    exact clampTime_eq_self (by simpa using ht.le)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h h' S : M → ℝ}

open Classical in
/-- On the crossed orbits the crossing time shifted by `t` times `S`, clamped; the sign of the cut
off them. -/
def timeCut (φ : ℝ → M → M) (h S : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  if x ∈ crossed φ h then clampTime (crossTime φ h x + t * S x) else if h x < 0 then -1 else 1

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- On crossed orbits the cut from times is the clamped shifted time. -/
theorem timeCut_of_mem {t : ℝ} {x : M} (hx : x ∈ crossed φ h) :
    timeCut φ h S t x = clampTime (crossTime φ h x + t * S x) := if_pos hx

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- Off the crossed orbits the cut from times is minus one below the cut and one above it. -/
theorem timeCut_of_notMem {t : ℝ} {x : M} (hx : x ∉ crossed φ h) :
    (h x < 0 → timeCut φ h S t x = -1) ∧ (¬h x < 0 → timeCut φ h S t x = 1) :=
  ⟨fun hn => by rw [timeCut, if_neg hx, if_pos hn], fun hn => by rw [timeCut, if_neg hx, if_neg hn]⟩

/-- The sign of the crossing time is that of the cut. -/
theorem crossTime_nonneg_iff (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M}
    (hx : x ∈ crossed φ h) : 0 ≤ crossTime φ h x ↔ 0 ≤ h x := by
  have h0 := apply_crossTime hx
  constructor
  · intro ht
    rcases ht.eq_or_lt with e | e
    · rw [← e, neg_zero, hφ.map_zero] at h0
      exact h0.ge
    · have := hh.pos_of_lt hφ h0.ge (neg_lt_zero.2 e)
      rw [hφ.map_zero] at this
      exact this.le
  · intro hxh
    by_contra! ht
    have := hh.pos_of_lt hφ (s := 0) (x := x) (by rwa [hφ.map_zero]) (neg_pos.2 ht)
    exact this.ne' h0

/-- The crossing time is negative exactly below the cut. -/
theorem crossTime_neg_iff (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M}
    (hx : x ∈ crossed φ h) : crossTime φ h x < 0 ↔ h x < 0 := by
  rw [← not_le, ← not_le, crossTime_nonneg_iff hh hφ hx]

/-- An orbit that does not cross stays strictly on one side. -/
theorem sign_of_notMem_crossed (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M}
    (hx : x ∉ crossed φ h) (s : ℝ) :
    h (φ s x) ≠ 0 ∧ (h (φ s x) < 0 ↔ h x < 0) := by
  have hc : Continuous fun s => h (φ s x) :=
    hh.contMDiff.continuous.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))
  have hne : ∀ s, h (φ s x) ≠ 0 := fun s e => hx ⟨s, e⟩
  refine ⟨hne s, ?_⟩
  have h0 : h (φ 0 x) = h x := by rw [hφ.map_zero]
  constructor <;> intro hl <;> by_contra hcon
  · obtain ⟨u, hu⟩ := intermediate_value_univ s 0 hc ⟨hl.le, by rw [h0]; exact not_lt.1 hcon⟩
    exact hne u hu
  · obtain ⟨u, hu⟩ := intermediate_value_univ 0 s hc ⟨by rw [h0]; exact hl.le, not_lt.1 hcon⟩
    exact hne u hu

/-- A function constant along the crossed orbits and smooth there. -/
structure IsTimeShift (φ : ℝ → M → M) (h S : M → ℝ) : Prop where
  /-- The shift is smooth on the crossed orbits. -/
  contMDiffAt : ∀ x ∈ crossed φ h, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ S x
  /-- The shift is constant along them. -/
  invariant : ∀ x ∈ crossed φ h, ∀ s, S (φ s x) = S x

/-- The shift from the crossing times of `h` to those of `h'`, when they cross the same orbits. -/
theorem isTimeShift_crossTime_sub (hh : IsFlowCut X h) (hh' : IsFlowCut X h') (hφ : IsFlowOf φ X)
    (he : crossed φ h' = crossed φ h) :
    IsTimeShift φ h fun x => crossTime φ h' x - crossTime φ h x where
  contMDiffAt x hx := (hh'.contMDiffAt_crossTime hφ (he ▸ hx : x ∈ crossed φ h')).2.sub
    (hh.contMDiffAt_crossTime hφ hx).2
  invariant x hx s := by
    simp only [(hh'.crossTime_flow hφ (he ▸ hx : x ∈ crossed φ h') s).2,
      (hh.crossTime_flow hφ hx s).2]
    ring

/-- Along a convergent flow two cuts with the same zeros below cross the same orbits, and an orbit
which does not cross is on one side of both. -/
theorem crossed_eq_of_neg_iff (hflow : IsConvergentFlow X φ) (hh : IsFlowCut X h)
    (hh' : IsFlowCut X h') (hz : ∀ p, X p = 0 → (h p < 0 ↔ h' p < 0)) :
    crossed φ h' = crossed φ h ∧ ∀ x ∉ crossed φ h, (h x < 0 ↔ h' x < 0) := by
  have hφ := hflow.isFlow
  have hpos : ∀ {u : M → ℝ}, IsFlowCut X u → ∀ {p}, X p = 0 → (0 < u p ↔ ¬u p < 0) :=
    fun hu _ hp => ⟨fun h0 => h0.asymm,
      fun h0 => lt_of_le_of_ne (not_lt.1 h0) (hu.ne_zero_of_field_eq_zero hp).symm⟩
  have he : crossed φ h' = crossed φ h := by
    ext x
    obtain ⟨a, ha, hta⟩ := hflow.exists_tendsto_atBot x
    obtain ⟨b, hb, htb⟩ := hflow.exists_tendsto_atTop x
    rw [hh'.mem_crossed_iff hφ ha hb hta htb, hh.mem_crossed_iff hφ ha hb hta htb, hz a ha,
      hpos hh hb, hpos hh' hb, hz b hb]
  refine ⟨he, fun x hx => ?_⟩
  obtain ⟨b, hb, htb⟩ := hflow.exists_tendsto_atTop x
  have key : ∀ {u : M → ℝ}, IsFlowCut X u → x ∉ crossed φ u → (u x < 0 ↔ u b < 0) := by
    intro u hu hxu
    have hlim : Tendsto (fun t => u (φ t x)) atTop (𝓝 (u b)) :=
      (hu.contMDiff.continuous.tendsto b).comp htb
    rcases (hu.ne_zero_of_field_eq_zero hb).lt_or_gt with h0 | h0
    · obtain ⟨s, hs⟩ := (hlim.eventually (eventually_lt_nhds h0)).exists
      exact iff_of_true ((sign_of_notMem_crossed hu hφ hxu s).2.1 hs) h0
    · obtain ⟨s, hs⟩ := (hlim.eventually (eventually_gt_nhds h0)).exists
      exact iff_of_false (fun hl => hs.not_gt ((sign_of_notMem_crossed hu hφ hxu s).2.2 hl))
        h0.asymm
  rw [key hh hx, key hh' (he ▸ hx : x ∉ crossed φ h'), hz b hb]

/-- The cut from shifted times has the sign of any cut which crosses the same orbits at these times
and lies on the same side of the others. -/
theorem timeCut_sign_iff {a a' : M → ℝ} (ha' : IsFlowCut X a') (hφ : IsFlowOf φ X)
    (hD : crossed φ a' = crossed φ a) {s : ℝ}
    (he : ∀ y ∈ crossed φ a, crossTime φ a y + s * S y = crossTime φ a' y)
    (hoff : ∀ y ∉ crossed φ a, (a y < 0 ↔ a' y < 0)) (y : M) :
    (timeCut φ a S s y ≤ 0 ↔ a' y ≤ 0) ∧ (0 ≤ timeCut φ a S s y ↔ 0 ≤ a' y) := by
  by_cases hy : y ∈ crossed φ a
  · have hy' : y ∈ crossed φ a' := hD.symm ▸ hy
    rw [timeCut_of_mem hy, he y hy, clampTime_nonpos_iff, clampTime_nonneg_iff]
    refine ⟨⟨fun hle => ?_, fun hle => ?_⟩, crossTime_nonneg_iff ha' hφ hy'⟩
    · rcases hle.lt_or_eq with e | e
      · exact ((crossTime_neg_iff ha' hφ hy').1 e).le
      · exact le_of_eq (by simpa [e, hφ.map_zero] using apply_crossTime hy')
    · rcases hle.lt_or_eq with e | e
      · exact ((crossTime_neg_iff ha' hφ hy').2 e).le
      · exact le_of_eq (ha'.crossTime_eq hφ (by rwa [neg_zero, hφ.map_zero]))
  · have hne := (sign_of_notMem_crossed ha' hφ (hD.symm ▸ hy : y ∉ crossed φ a') 0).1
    rw [hφ.map_zero] at hne
    by_cases hn : a y < 0
    · rw [(timeCut_of_notMem hy).1 hn]
      exact ⟨iff_of_true (by norm_num) ((hoff y hy).1 hn).le,
        iff_of_false (by norm_num) ((hoff y hy).1 hn).not_ge⟩
    · rw [(timeCut_of_notMem hy).2 hn]
      have hpos : 0 < a' y := lt_of_le_of_ne (not_lt.1 fun hl => hn ((hoff y hy).2 hl)) hne.symm
      exact ⟨iff_of_false (by norm_num) hpos.not_ge, iff_of_true zero_le_one hpos.le⟩

variable [CompactSpace M]

namespace IsTimeShift

variable (hS : IsTimeShift φ h S) (hh : IsFlowCut X h) (hφ : IsFlowOf φ X)
include hS hh hφ

/-- The shift is bounded. -/
theorem exists_abs_le : ∃ B, ∀ x ∈ crossed φ h, |S x| ≤ B := by
  obtain ⟨B, hB⟩ := (isClosed_eq hh.contMDiff.continuous continuous_const).isCompact
    |>.exists_bound_of_continuousOn (f := S) (s := {x | h x = 0}) fun x hx =>
      (hS.contMDiffAt x ⟨0, by rwa [hφ.map_zero]⟩).continuousAt.continuousWithinAt
  refine ⟨B, fun x hx => ?_⟩
  have := hB (φ (-crossTime φ h x) x) (apply_crossTime hx)
  rwa [hS.invariant x hx, Real.norm_eq_abs] at this

/-- The cut from times is smooth in the parameter and the point. -/
theorem contMDiff_timeCut :
    ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => timeCut φ h S q.1 q.2 := by
  obtain ⟨B, hB⟩ := hS.exists_abs_le hh hφ
  have hD : IsOpen (crossed φ h) :=
    isOpen_iff_mem_nhds.2 fun _ hx => (hh.contMDiffAt_crossTime hφ hx).1
  rintro ⟨t, x⟩
  by_cases hx : x ∈ crossed φ h
  · have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => clampTime (crossTime φ h q.2 + q.1 * S q.2)) (t, x) :=
      contDiff_clampTime.contMDiff.contMDiffAt.comp _
        (((hh.contMDiffAt_crossTime hφ hx).2.comp (t, x) contMDiffAt_snd).add
          (contMDiffAt_fst.mul ((hS.contMDiffAt x hx).comp (t, x) contMDiffAt_snd)))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hD.mem_nhds hx)] with q hq
    exact timeCut_of_mem hq
  set L := (|t| + 1) * |B| + 2 with hL
  have hL0 : 0 ≤ L := by positivity
  obtain ⟨hne, hside⟩ := sign_of_notMem_crossed hh hφ hx 0
  rw [hφ.map_zero] at hne
  have htime : Tendsto (fun q : ℝ × M => |q.1|) (𝓝 (t, x)) (𝓝 |t|) :=
    (continuous_abs.comp continuous_fst).tendsto _
  have hflowc : ∀ s, Continuous fun q : ℝ × M => h (φ s q.2) := fun s =>
    hh.contMDiff.continuous.comp (hφ.continuous.comp (continuous_const.prodMk continuous_snd))
  have hbound : ∀ q : ℝ × M, |q.1| < |t| + 1 → q.2 ∈ crossed φ h →
      |q.1 * S q.2| ≤ (|t| + 1) * |B| := fun q hq hqc => by
    rw [abs_mul]
    exact mul_le_mul hq.le ((hB _ hqc).trans (le_abs_self B)) (abs_nonneg _) (by positivity)
  rcases hne.lt_or_gt with hneg | hpos
  · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [((hflowc L).tendsto (t, x)).eventually
        (eventually_lt_nhds ((sign_of_notMem_crossed hh hφ hx L).2.2 hneg)),
      ((hh.contMDiff.continuous.comp continuous_snd).tendsto (t, x)).eventually
        (eventually_lt_nhds hneg), htime.eventually (eventually_lt_nhds (lt_add_one |t|))]
      with q hq hq' hqt
    by_cases hqc : q.2 ∈ crossed φ h
    · rw [timeCut_of_mem hqc]
      refine clampTime_eq_neg_one ?_
      obtain ⟨hqL, e⟩ := hh.crossTime_flow hφ hqc L
      have h1 := (crossTime_neg_iff hh hφ hqL).2 hq
      rw [e, hL] at h1
      have := (abs_le.1 (hbound q hqt hqc)).2
      linarith
    · exact (timeCut_of_notMem hqc).1 hq'
  · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have hposL : 0 < h (φ (-L) x) := lt_of_le_of_ne
      (not_lt.1 fun hl => hpos.not_gt ((sign_of_notMem_crossed hh hφ hx (-L)).2.1 hl))
      (sign_of_notMem_crossed hh hφ hx (-L)).1.symm
    filter_upwards [((hflowc (-L)).tendsto (t, x)).eventually (eventually_gt_nhds hposL),
      ((hh.contMDiff.continuous.comp continuous_snd).tendsto (t, x)).eventually
        (eventually_gt_nhds hpos), htime.eventually (eventually_lt_nhds (lt_add_one |t|))]
      with q hq hq' hqt
    by_cases hqc : q.2 ∈ crossed φ h
    · rw [timeCut_of_mem hqc]
      refine clampTime_eq_one ?_
      obtain ⟨hqL, e⟩ := hh.crossTime_flow hφ hqc (-L)
      have h1 := (crossTime_nonneg_iff hh hφ hqL).2 hq.le
      rw [e, hL] at h1
      have := (abs_le.1 (hbound q hqt hqc)).1
      linarith
    · exact (timeCut_of_notMem hqc).2 hq'.asymm

/-- The cut from times is a cut of the field. -/
theorem isFlowCut_timeCut (t : ℝ) : IsFlowCut X (timeCut φ h S t) := by
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (timeCut φ h S t) :=
    (hS.contMDiff_timeCut hh hφ).comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨hs, fun x hx => ?_⟩
  have hxc : x ∈ crossed φ h := by
    by_contra hc
    by_cases hn : h x < 0
    · rw [(timeCut_of_notMem hc).1 hn] at hx; norm_num at hx
    · rw [(timeCut_of_notMem hc).2 hn] at hx; exact one_ne_zero hx
  rw [timeCut_of_mem hxc, clampTime_eq_zero_iff] at hx
  have e : ∀ s, timeCut φ h S t (φ s x) = clampTime s := fun s => by
    obtain ⟨hc, e⟩ := hh.crossTime_flow hφ hxc s
    rw [timeCut_of_mem hc, e, hS.invariant x hxc]
    congr 1
    linarith
  rw [hφ.differential_eq_of_hasDerivAt hs
    (hasDerivAt_clampTime_zero.congr_of_eventuallyEq (Eventually.of_forall e))]
  exact one_pos

omit [CompactSpace M] hS in
/-- At a zero of the field the cut from times is negative exactly when the cut is. -/
theorem timeCut_neg_iff_of_field_eq_zero
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    [T2Space M] (t : ℝ) {p : M} (hp : X p = 0) : timeCut φ h S t p < 0 ↔ h p < 0 := by
  have hc : p ∉ crossed φ h := fun ⟨s, hs⟩ => hh.ne_zero_of_field_eq_zero hp
    (by rwa [hφ.eq_self_of_field_eq_zero hX hp] at hs)
  by_cases hn : h p < 0
  · rw [(timeCut_of_notMem hc).1 hn]; simp [hn]
  · rw [(timeCut_of_notMem hc).2 hn]; simp [hn]

end IsTimeShift

end HandleCalculus.Trisect

end
