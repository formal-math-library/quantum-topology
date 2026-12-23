/-
Crossing curves on a surface with the code that their arcs give.
-/
import Canon.HeegaardFloer.Hat
import Canon.Lemmas.Manifold3.CrossingChart
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Codes read off crossing curves

Closed curves on a surface cross at numbered points, charts there make them the axes, strips push
each arc between crossings off to one side and charts at the other points of the curves agree on
the side that they call upper.  In the angle of its curve an arc runs from one crossing to a
neighbouring one, since it arrives by another end, and covers what lies between; so the arcs met
by going straight cover the whole curve, and two arcs share an inner point only when they are one
arc read from its two ends.

## Main definitions

* `FloerTheory.BorderedUniqueness.curvePoints`: the points of all curves.
* `FloerTheory.BorderedUniqueness.IsCodePicture`: the curves, charts and strips of a code.
* `FloerTheory.BorderedUniqueness.arcSet`: the inner points of an arc.

## Main results

* `FloerTheory.BorderedUniqueness.IsCodePicture.exists_iterate`: going straight reaches each
  crossing of a curve.
* `FloerTheory.BorderedUniqueness.IsCodePicture.exists_arcSet`: arcs cover the curves with crossings.
* `FloerTheory.BorderedUniqueness.IsCodePicture.eq_or_eq_edge`: an inner point determines its arc.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer

namespace FloerTheory.BorderedUniqueness

variable {m : ℕ} {S : Type*} [TopologicalSpace S] {κ : Type*}

/-- The points of the curves. -/
def curvePoints (K : κ → Circle → S) : Set S :=
  ⋃ k, range (K k)

/-- The curves `K`, the crossings `pt` with charts `c`, the strips `strip` and the charts `side`
at the other points of the curves show the code `edge`, the end `d` being on the curve `own d`. -/
structure IsCodePicture (K : κ → Circle → S) (own : Fin m × ZMod 4 → κ)
    (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (pt : Fin m → S)
    (c : Fin m → OpenPartialHomeomorph S ℂ) (strip : Fin m × ZMod 4 → ℝ → ℝ → S)
    (side : S → OpenPartialHomeomorph S ℂ) : Prop where
  /-- The curves are embedded. -/
  isEmbedding : ∀ k, IsEmbedding (K k)
  /-- The crossings are numbered once. -/
  pt_injective : Injective pt
  /-- Two curves meet at crossings only. -/
  inter_subset : ∀ k k', k ≠ k' → range (K k) ∩ range (K k') ⊆ range pt
  /-- Opposite ends are on one curve. -/
  own_add_two : ∀ d, own (d.1, d.2 + 2) = own d
  /-- A crossing is on the curves of its ends only. -/
  exists_own : ∀ p k, pt p ∈ range (K k) → ∃ j, own (p, j) = k
  /-- The image of a chart at a crossing is the disc. -/
  target : ∀ p, (c p).target = Metric.ball 0 1
  /-- It is centred at the crossing. -/
  centre : ∀ p, (c p).symm 0 = pt p
  /-- The curves are the axes in it. -/
  axis : ∀ p, ∀ z ∈ Metric.ball (0 : ℂ) 1,
    ((c p).symm z ∈ curvePoints K ↔ z.im = 0 ∨ z.re = 0)
  /-- The curve of an end is the axis of its direction near the centre. -/
  own_axis : ∀ d, ∀ᶠ z in 𝓝 (0 : ℂ),
    ((c d.1).symm z ∈ range (K (own d)) ↔ (z * (-Complex.I) ^ d.2.val).im = 0)
  /-- An arc has two ends. -/
  edge_edge : ∀ d, edge (edge d) = d
  /-- They differ. -/
  edge_ne : ∀ d, edge d ≠ d
  /-- The strips are continuous. -/
  strip_continuous : ∀ d, ContinuousOn (uncurry (strip d)) (Icc 0 1 ×ˢ Icc 0 1)
  /-- An arc joins the crossings of its ends. -/
  strip_ends : ∀ d, strip d 0 0 = pt d.1 ∧ strip d 1 0 = pt (edge d).1
  /-- Inside it runs on the curves and avoids the crossings. -/
  strip_mem : ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1, strip d t 0 ∈ curvePoints K ∧ strip d t 0 ∉ range pt
  /-- It leaves along its first end. -/
  strip_start : ∀ d, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
    strip d t 0 = (c d.1).symm (r * Complex.I ^ d.2.val)
  /-- It arrives along its second end. -/
  strip_finish : ∀ d, ∀ᶠ t in 𝓝[<] (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
    strip d t 0 = (c (edge d).1).symm (r * Complex.I ^ (edge d).2.val)
  /-- The pushed arc runs from the corner of the end to the next corner, off the curves. -/
  strip_off : ∀ d, ∀ s ∈ Ioc (0 : ℝ) 1, strip d 0 s ∈ (c d.1).symm '' sector d.2 ∧
    strip d 1 s ∈ (c (faceNext edge d).1).symm '' sector (faceNext edge d).2 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, strip d t s ∉ curvePoints K
  /-- The chart at a point of a curve which is no crossing is centred there and maps onto the
  disc. -/
  side_centre : ∀ y ∈ curvePoints K \ range pt, y ∈ (side y).source ∧ side y y = 0 ∧
    (side y).target = Metric.ball 0 1
  /-- It misses the crossings and the curves are the real axis in it. -/
  side_axis : ∀ y ∈ curvePoints K \ range pt, ∀ x ∈ (side y).source,
    x ∉ range pt ∧ (x ∈ curvePoints K ↔ (side y x).im = 0)
  /-- Nearby charts agree on the upper side. -/
  side_coherent : ∀ y ∈ curvePoints K \ range pt, ∀ y' ∈ (side y).source ∩ curvePoints K,
    ∀ᶠ x in 𝓝 y', 0 < (side y' x).im ↔ 0 < (side y x).im

/-- A point of a radius is in the disc. -/
theorem ray_mem_ball {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (j : ZMod 4) :
    (r : ℂ) * Complex.I ^ j.val ∈ Metric.ball (0 : ℂ) 1 := by
  simpa [abs_of_pos hr.1] using hr.2

/-- Turned back by the direction of a radius, a point of another is on the axis exactly for equal
or opposite directions, and to the right exactly for equal ones. -/
theorem ray_turned {r : ℝ} (hr : 0 < r) (j k : ZMod 4) :
    (((r : ℂ) * Complex.I ^ j.val * (-Complex.I) ^ k.val).im = 0 ↔ j = k ∨ j = k + 2) ∧
      (0 < ((r : ℂ) * Complex.I ^ j.val * (-Complex.I) ^ k.val).re ↔ j = k) := by
  have h4 := (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3)
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  rcases h4 j with rfl | rfl | rfl | rfl <;> rcases h4 k with rfl | rfl | rfl | rfl <;>
    simp [h1, h2, h3, pow_succ, hr, hr.ne', hr.le.not_gt] <;> decide

/-- A point of the axes other than the centre is on a radius. -/
theorem exists_ray {z : ℂ} (h : z.im = 0 ∨ z.re = 0) :
    ∃ j : ZMod 4, z = (‖z‖ : ℂ) * Complex.I ^ j.val := by
  rcases h with h | h
  · have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [h])
    rcases le_or_gt 0 z.re with hs | hs
    · exact ⟨0, by rw [e]; simp [abs_of_nonneg hs]⟩
    · exact ⟨2, by rw [e]; simp [abs_of_neg hs, show (2 : ZMod 4).val = 2 from rfl]⟩
  · have e : z = (z.im : ℂ) * Complex.I := Complex.ext (by simp [h]) (by simp)
    rcases le_or_gt 0 z.im with hs | hs
    · exact ⟨1, by rw [e]; simp [abs_of_nonneg hs, show (1 : ZMod 4).val = 1 from rfl]⟩
    · exact ⟨3, by rw [e]; simp [abs_of_neg hs, show (3 : ZMod 4).val = 3 from rfl, pow_succ]⟩

variable {K : κ → Circle → S} {own : Fin m × ZMod 4 → κ}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {pt : Fin m → S}
  {c : Fin m → OpenPartialHomeomorph S ℂ} {strip : Fin m × ZMod 4 → ℝ → ℝ → S}
  {side : S → OpenPartialHomeomorph S ℂ}

/-- The inner points of the arc of an end. -/
def arcSet (strip : Fin m × ZMod 4 → ℝ → ℝ → S) (d : Fin m × ZMod 4) : Set S :=
  (fun t => strip d t 0) '' Ioo 0 1

namespace IsCodePicture

variable (h : IsCodePicture K own edge pt c strip side)
include h

/-- A point of the chart at a crossing is in its source and has itself as coordinate. -/
theorem symm_mem {p : Fin m} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (c p).symm z ∈ (c p).source ∧ c p ((c p).symm z) = z :=
  ⟨(c p).map_target (h.target p ▸ hz), (c p).right_inv (h.target p ▸ hz)⟩

/-- A crossing is the centre of its chart. -/
theorem pt_mem_source (p : Fin m) : pt p ∈ (c p).source ∧ c p (pt p) = 0 :=
  h.centre p ▸ h.symm_mem (Metric.mem_ball_self one_pos)

/-- A crossing is on the curve of each of its ends. -/
theorem pt_mem_range (d : Fin m × ZMod 4) : pt d.1 ∈ range (K (own d)) := by
  have := (h.own_axis d).self_of_nhds
  rw [h.centre] at this
  exact this.2 (by simp)

/-- A point of a radius is on the curves. -/
theorem ray_mem_curvePoints (p : Fin m) (j : ZMod 4) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (c p).symm (r * Complex.I ^ j.val) ∈ curvePoints K := by
  refine (h.axis p _ (ray_mem_ball hr j)).2 ?_
  have h4 := (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3)
  rcases h4 j with rfl | rfl | rfl | rfl <;>
    simp [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl, pow_succ]

/-- The first part of an arc in the chart of its first end. -/
theorem strip_zero_continuous (d : Fin m × ZMod 4) :
    ContinuousOn (fun t => strip d t 0) (Icc 0 1) :=
  (h.strip_continuous d).comp (continuousOn_id.prodMk continuousOn_const)
    fun _ ht => ⟨ht, left_mem_Icc.2 zero_le_one⟩

/-- Near the first end the arc is on the curve of that end. -/
theorem eventually_mem_range (d : Fin m × ZMod 4) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), strip d t 0 ∈ range (K (own d)) := by
  have hlim : Tendsto (fun t => strip d t 0) (𝓝[>] 0) (𝓝 (pt d.1)) := by
    have := h.strip_zero_continuous d 0 (left_mem_Icc.2 zero_le_one)
    rw [ContinuousWithinAt, (h.strip_ends d).1] at this
    exact this.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
  have hc : Tendsto (fun t => c d.1 (strip d t 0)) (𝓝[>] 0) (𝓝 0) := by
    rw [← (h.pt_mem_source d.1).2]
    exact ((c d.1).continuousAt (h.pt_mem_source d.1).1).tendsto.comp hlim
  filter_upwards [h.strip_start d, hc.eventually (h.own_axis d)] with t ⟨r, hr, e⟩ ht
  rw [e, (h.symm_mem (ray_mem_ball hr d.2)).2] at ht
  exact e ▸ ht.2 ((ray_turned hr.1 d.2 d.2).1.2 (.inl rfl))

/-- Near the second end the arc is on the curve of that end. -/
theorem eventually_mem_range_finish (d : Fin m × ZMod 4) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), strip d t 0 ∈ range (K (own (edge d))) := by
  have hlim : Tendsto (fun t => strip d t 0) (𝓝[<] 1) (𝓝 (pt (edge d).1)) := by
    have := h.strip_zero_continuous d 1 (right_mem_Icc.2 zero_le_one)
    rw [ContinuousWithinAt, (h.strip_ends d).2] at this
    exact this.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
  have hc : Tendsto (fun t => c (edge d).1 (strip d t 0)) (𝓝[<] 1) (𝓝 0) := by
    rw [← (h.pt_mem_source (edge d).1).2]
    exact ((c (edge d).1).continuousAt (h.pt_mem_source (edge d).1).1).tendsto.comp hlim
  filter_upwards [h.strip_finish d, hc.eventually (h.own_axis (edge d))] with t ⟨r, hr, e⟩ ht
  rw [e, (h.symm_mem (ray_mem_ball hr _)).2] at ht
  exact e ▸ ht.2 ((ray_turned hr.1 (edge d).2 (edge d).2).1.2 (.inl rfl))

variable [T2Space S] [Finite κ]

/-- An arc stays on the curve of its first end, which is that of its second end. -/
theorem own_edge_and_mem (d : Fin m × ZMod 4) :
    own (edge d) = own d ∧ ∀ t ∈ Icc (0 : ℝ) 1, strip d t 0 ∈ range (K (own d)) := by
  have hF : ∀ k, IsClosed (range (K k)) := fun k =>
    (isCompact_range (h.isEmbedding k).continuous).isClosed
  set E := arcSet strip d
  have hE : IsPreconnected E :=
    isPreconnected_Ioo.image _ ((h.strip_zero_continuous d).mono Ioo_subset_Icc_self)
  have hone : ∀ k t, t ∈ Ioo (0 : ℝ) 1 → strip d t 0 ∈ range (K k) → E ⊆ range (K k) := by
    intro k t ht hk
    have hR : IsClosed (⋃ k' ∈ {k' | k' ≠ k}, range (K k')) :=
      (toFinite _).isClosed_biUnion fun k' _ => hF k'
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hE _ _ (hF k) hR ?_ ?_).resolve_right
      fun hsub => ?_
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨k', hk'⟩ := mem_iUnion.1 (h.strip_mem d s hs).1
      by_cases e : k' = k
      · exact .inl (e ▸ hk')
      · exact .inr (mem_biUnion e hk')
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨s, hs, rfl⟩, hx, hx'⟩
      obtain ⟨k', hne, hk'⟩ := mem_iUnion₂.1 hx'
      exact (h.strip_mem d s hs).2 (h.inter_subset k' k hne ⟨hk', hx⟩)
    · obtain ⟨k', hne, hk'⟩ := mem_iUnion₂.1 (hsub ⟨t, ht, rfl⟩)
      exact (h.strip_mem d t ht).2 (h.inter_subset k' k hne ⟨hk', hk⟩)
  obtain ⟨t, ht, ht'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
    (h.eventually_mem_range d)).exists
  obtain ⟨s, hs, hs'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))
    (h.eventually_mem_range_finish d)).exists
  refine ⟨by_contra fun hne => (h.strip_mem d s hs).2 (h.inter_subset _ _ hne
    ⟨hs', hone _ t ht ht' ⟨s, hs, rfl⟩⟩), fun u hu => ?_⟩
  have hsub := ContinuousOn.image_closure (s := Ioo (0 : ℝ) 1) (f := fun t => strip d t 0)
    (by rw [closure_Ioo zero_ne_one]; exact h.strip_zero_continuous d)
  rw [closure_Ioo zero_ne_one] at hsub
  exact closure_minimal (hone _ t ht ht') (hF _) (hsub (mem_image_of_mem _ hu))

/-- The inner points of an arc are on its curve and are no crossings. -/
theorem arcSet_subset (d : Fin m × ZMod 4) : arcSet strip d ⊆ range (K (own d)) \ range pt := by
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨(h.own_edge_and_mem d).2 t (Ioo_subset_Icc_self ht), (h.strip_mem d t ht).2⟩

omit [T2Space S] [Finite κ] in
/-- On either side of its angle at a crossing a curve runs along one radius. -/
theorem exists_side_eq (p : Fin m) {k : κ} {a : ℝ} (ha : K k (Circle.exp a) = pt p) :
    ∃ δ > 0, ∀ u v : ℝ, |u - a| < δ → |v - a| < δ → 0 < (u - a) * (v - a) →
      ∀ (j l : ZMod 4) (r r' : ℝ), r ∈ Ioo (0 : ℝ) 1 → r' ∈ Ioo (0 : ℝ) 1 →
        K k (Circle.exp u) = (c p).symm (r * Complex.I ^ j.val) →
        K k (Circle.exp v) = (c p).symm (r' * Complex.I ^ l.val) → j = l := by
  obtain ⟨i, hi⟩ := h.exists_own p k (ha ▸ mem_range_self _)
  set φ : ℝ → S := fun u => K k (Circle.exp u) with hφd
  have hφ : Continuous φ := (h.isEmbedding k).continuous.comp Circle.exp.continuous
  obtain ⟨hs, h0⟩ := h.pt_mem_source p
  have hlim : Tendsto (fun u => c p (φ u)) (𝓝 a) (𝓝 0) := by
    rw [← h0, ← ha]
    exact ((c p).continuousAt (show φ a ∈ (c p).source by
      rw [hφd]; simpa [ha] using hs)).tendsto.comp
      hφ.continuousAt
  have hown := h.own_axis (p, i)
  rw [hi] at hown
  have hsrc : ∀ᶠ u in 𝓝 a, φ u ∈ (c p).source :=
    hφ.continuousAt.eventually ((c p).open_source.eventually_mem
      (show φ a ∈ (c p).source by simpa [hφd, ha] using hs))
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 (hsrc.and (hlim.eventually hown))
  refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, fun u v hu hv huv j l r r' hr hr' hju hlv => ?_⟩
  set f : ℝ → ℝ := fun w => (c p (φ w) * (-Complex.I) ^ i.val).re
  have hline : ∀ w, |w - a| < min δ Real.pi → φ w ∈ (c p).source ∧
      (c p (φ w) * (-Complex.I) ^ i.val).im = 0 := fun w hw => by
    obtain ⟨h1, h2⟩ := hδs (show dist w a < δ from hw.trans_le (min_le_left _ _))
    rw [(c p).left_inv h1] at h2
    exact ⟨h1, h2.1 (mem_range_self _)⟩
  have hne : ∀ w, |w - a| < min δ Real.pi → w ≠ a → f w ≠ 0 := fun w hw hwa h0' => by
    obtain ⟨h1, h2⟩ := hline w hw
    have hz : c p (φ w) = 0 := by
      have : c p (φ w) * (-Complex.I) ^ i.val = 0 := Complex.ext h0' h2
      simpa using this
    have hexp : Circle.exp w = Circle.exp a := by
      refine (h.isEmbedding k).injective ?_
      rw [ha, ← h.centre, ← hz, (c p).left_inv h1]
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hexp
    rcases eq_or_ne n 0 with rfl | hn0
    · exact hwa (by simpa using hn)
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h2 : |w - a| = |(n : ℝ)| * (2 * Real.pi) := by
        rw [hn, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [min_le_right δ Real.pi, Real.pi_pos]
  have hsame : ∀ {w x}, |w - a| < min δ Real.pi → |x - a| < min δ Real.pi →
      0 < (w - a) * (x - a) → (0 < f w ↔ 0 < f x) := fun {w x} hw hx hwx => by
    have hmid : ∀ y ∈ uIcc w x, |y - a| < min δ Real.pi ∧ y ≠ a := fun y hy => by
      rw [mem_uIcc] at hy
      rw [abs_lt] at hw hx ⊢
      rcases mul_pos_iff.1 hwx with h' | h' <;>
        exact ⟨⟨by rcases hy with hy | hy <;> linarith, by rcases hy with hy | hy <;> linarith⟩,
          fun e => by rcases hy with hy | hy <;> linarith⟩
    have hc : ContinuousOn f (uIcc w x) :=
      Complex.continuous_re.comp_continuousOn
        (((c p).continuousOn.comp hφ.continuousOn fun y hy =>
          (hline y (hmid y hy).1).1).mul continuousOn_const)
    constructor <;> intro hpos <;> by_contra hcon <;>
      obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hc
        (show (0 : ℝ) ∈ uIcc (f w) (f x) by
          rw [mem_uIcc]; first | exact .inl ⟨not_lt.1 hcon, hpos.le⟩ |
            exact .inr ⟨not_lt.1 hcon, hpos.le⟩) <;>
      exact hne y (hmid y hy).1 (hmid y hy).2 hy0
  have hval : ∀ {w : ℝ} {q : ZMod 4} {s : ℝ}, |w - a| < min δ Real.pi → s ∈ Ioo (0 : ℝ) 1 →
      φ w = (c p).symm (s * Complex.I ^ q.val) → (q = i ∨ q = i + 2) ∧ (0 < f w ↔ q = i) := by
    intro w q s hw hs' e
    have h2 := (hline w hw).2
    simp only [f, e, (h.symm_mem (ray_mem_ball hs' q)).2] at h2 ⊢
    exact ⟨(ray_turned hs'.1 q i).1.1 h2, (ray_turned hs'.1 q i).2⟩
  obtain ⟨hj, hj'⟩ := hval hu hr hju
  obtain ⟨hl, hl'⟩ := hval hv hr' hlv
  have hiff : j = i ↔ l = i := hj'.symm.trans ((hsame hu hv huv).trans hl')
  rcases hj with rfl | rfl <;> rcases hl with rfl | rfl
  exacts [rfl, (hiff.1 rfl).symm, hiff.2 rfl, rfl]

/-- An arc is the part of its curve between the angles of its ends. -/
theorem exists_angles (d : Fin m × ZMod 4) :
    ∃ a b : ℝ, arcSet strip d = (fun u => K (own d) (Circle.exp u)) '' uIoo a b := by
  set k := own d
  obtain ⟨-, hon⟩ := h.own_edge_and_mem d
  let e := (h.isEmbedding k).toHomeomorph
  let u : C(unitInterval, Circle) := ⟨fun s => e.symm ⟨strip d s 0, hon s s.2⟩,
    e.symm.continuous.comp (((h.strip_zero_continuous d).comp_continuous continuous_subtype_val
      fun s => s.2).subtype_mk _)⟩
  have hu : ∀ s : unitInterval, K k (u s) = strip d s 0 := fun s =>
    congrArg Subtype.val (e.apply_symm_apply ⟨strip d s 0, hon s s.2⟩)
  obtain ⟨a, ha⟩ := Circle.exp_surjective (u 0)
  obtain ⟨Γ, hΓ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts u a ha.symm
  set θ : ℝ → ℝ := fun s => Γ (projIcc 0 1 zero_le_one s)
  have hθ : Continuous θ := Γ.continuous.comp continuous_projIcc
  have hθK : ∀ s ∈ Icc (0 : ℝ) 1, K k (Circle.exp (θ s)) = strip d s 0 := fun s hs' => by
    rw [show Circle.exp (θ s) = u (projIcc 0 1 zero_le_one s) from congrFun hΓ _, hu,
      projIcc_of_mem _ hs']
  have h0 : K k (Circle.exp (θ 0)) = pt d.1 :=
    (hθK 0 (left_mem_Icc.2 zero_le_one)).trans (h.strip_ends d).1
  have h1 : K k (Circle.exp (θ 1)) = pt (edge d).1 :=
    (hθK 1 (right_mem_Icc.2 zero_le_one)).trans (h.strip_ends d).2
  have havoid : ∀ s ∈ Ioo (0 : ℝ) 1, θ s ≠ θ 0 ∧ θ s ≠ θ 1 := fun s hs =>
    ⟨fun e' => (h.strip_mem d s hs).2
        ⟨d.1, by rw [← h0, ← e', hθK s (Ioo_subset_Icc_self hs)]⟩,
      fun e' => (h.strip_mem d s hs).2
        ⟨(edge d).1, by rw [← h1, ← e', hθK s (Ioo_subset_Icc_self hs)]⟩⟩
  have hord : (θ '' Ioo 0 1).OrdConnected :=
    (isPreconnected_Ioo.image θ hθ.continuousOn).ordConnected
  have hclos : ∀ x ∈ ({0, 1} : Set ℝ), θ x ∈ closure (θ '' Ioo 0 1) := fun x hx =>
    image_closure_subset_closure_image hθ (mem_image_of_mem θ (by
      rw [closure_Ioo zero_ne_one]; rcases hx with rfl | rfl <;> simp))
  -- the two ends are at different angles
  have hne : θ 0 ≠ θ 1 := fun e01 => by
    have hp : (edge d).1 = d.1 := h.pt_injective (by rw [← h1, ← h0, e01])
    obtain ⟨δ, hδ, hside⟩ := h.exists_side_eq d.1 h0
    have hnear : ∀ {l : Filter ℝ} {x : ℝ}, l ≤ 𝓝 x → θ x = θ 0 →
        ∀ᶠ s in l, |θ s - θ 0| < δ := fun {l x} hl hx => by
      have := hθ.continuousAt (x := x) |>.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)
      rw [hx] at this
      exact hl this
    obtain ⟨s, hsI, ⟨r, hr, hse⟩, hsδ⟩ := (Filter.Eventually.and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ)) ((h.strip_start d).and
        (hnear nhdsWithin_le_nhds rfl))).exists
    obtain ⟨s', hs'I, ⟨r', hr', hse'⟩, hs'δ⟩ := (Filter.Eventually.and
      (Ioo_mem_nhdsLT (zero_lt_one' ℝ)) ((h.strip_finish d).and
        (hnear nhdsWithin_le_nhds e01.symm))).exists
    rw [hp] at hse'
    have hpos : 0 < (θ s - θ 0) * (θ s' - θ 0) := by
      by_contra hle
      obtain ⟨w, hw, hw0⟩ := hord.uIcc_subset (mem_image_of_mem θ hsI) (mem_image_of_mem θ hs'I)
        (show θ 0 ∈ uIcc (θ s) (θ s') by
          rw [mem_uIcc]
          rcases lt_or_gt_of_ne (havoid s hsI).1 with hlt | hlt
          · exact .inl ⟨hlt.le, le_of_not_gt fun hlt' => hle
              (mul_pos_of_neg_of_neg (sub_neg.2 hlt) (sub_neg.2 hlt'))⟩
          · exact .inr ⟨le_of_not_gt fun hlt' => hle (mul_pos (sub_pos.2 hlt) (sub_pos.2 hlt')),
              hlt.le⟩)
      exact (havoid w hw).1 hw0
    exact h.edge_ne d (Prod.ext hp (hside _ _ hsδ hs'δ hpos d.2 (edge d).2 r r' hr hr'
      (by rw [hθK s (Ioo_subset_Icc_self hsI), hse])
      (by rw [hθK s' (Ioo_subset_Icc_self hs'I), hse'])).symm)
  refine ⟨θ 0, θ 1, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨θ s, ?_, hθK s (Ioo_subset_Icc_self hs)⟩
    obtain ⟨hn0, hn1⟩ := havoid s hs
    -- the other angles of the interior cannot pass an end
    have hkey : ∀ {x y}, x ∈ ({0, 1} : Set ℝ) → y ∈ ({0, 1} : Set ℝ) →
        (θ x < θ y ∧ θ y < θ s ∨ θ s < θ y ∧ θ y < θ x) → False := by
      intro x y hx hy hxy
      have hy' : θ y ∉ θ '' Ioo 0 1 := by
        rintro ⟨w, hw, hwy⟩
        rcases hy with rfl | rfl
        exacts [(havoid w hw).1 hwy, (havoid w hw).2 hwy]
      rcases hxy with ⟨hlt, hgt⟩ | ⟨hlt, hgt⟩
      · obtain ⟨z, hzy, hz⟩ := mem_closure_iff.1 (hclos x hx) _ isOpen_Iio hlt
        exact hy' (hord.out hz (mem_image_of_mem θ hs) ⟨le_of_lt hzy, hgt.le⟩)
      · obtain ⟨z, hzy, hz⟩ := mem_closure_iff.1 (hclos x hx) _ isOpen_Ioi hgt
        exact hy' (hord.out (mem_image_of_mem θ hs) hz ⟨hlt.le, le_of_lt hzy⟩)
    rcases lt_or_gt_of_ne hne with h01 | h01
    · refine mem_uIoo_of_lt (lt_of_not_ge fun hle => ?_) (lt_of_not_ge fun hle => ?_)
      · exact hkey (Or.inr rfl) (Or.inl rfl) (.inr ⟨lt_of_le_of_ne hle hn0, h01⟩)
      · exact hkey (Or.inl rfl) (Or.inr rfl) (.inl ⟨h01, lt_of_le_of_ne hle hn1.symm⟩)
    · refine mem_uIoo_of_gt (lt_of_not_ge fun hle => ?_) (lt_of_not_ge fun hle => ?_)
      · exact hkey (Or.inl rfl) (Or.inr rfl) (.inr ⟨lt_of_le_of_ne hle hn1, h01⟩)
      · exact hkey (Or.inr rfl) (Or.inl rfl) (.inl ⟨h01, lt_of_le_of_ne hle hn0.symm⟩)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, rfl⟩ := intermediate_value_uIcc hθ.continuousOn (uIoo_subset_uIcc_self hx)
    rw [uIcc_of_le zero_le_one] at hw
    refine ⟨w, ⟨lt_of_le_of_ne hw.1 ?_, lt_of_le_of_ne hw.2 ?_⟩, (hθK w hw).symm⟩
    · rintro rfl
      exact left_notMem_uIoo hx
    · rintro rfl
      exact right_notMem_uIoo hx

/-- An arc is open in its curve. -/
theorem arcSet_mem_nhdsWithin {d : Fin m × ZMod 4} {y : S} (hy : y ∈ arcSet strip d) :
    arcSet strip d ∈ 𝓝[range (K (own d))] y := by
  obtain ⟨a, b, hab⟩ := h.exists_angles d
  rw [hab] at hy ⊢
  obtain ⟨u, hu, rfl⟩ := hy
  rw [← (h.isEmbedding (own d)).map_nhds_eq]
  refine mem_of_superset (image_mem_map ((isLocalHomeomorph_circleExp.isOpenMap _
    isOpen_Ioo).mem_nhds (mem_image_of_mem Circle.exp hu))) ?_
  rw [image_image]
  rfl

omit [T2Space S] [Finite κ] in
/-- A beginning of an arc covers a beginning of its radius. -/
theorem exists_radius_subset_image (d : Fin m × ZMod 4) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r₀ ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) r₀,
      (c d.1).symm (r * Complex.I ^ d.2.val) ∈ (fun t => strip d t 0) '' Ioo 0 (min δ 1) := by
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h.strip_start d)
  set t₀ := min (min ε δ) 1 / 2
  have hε1 : 0 < min (min ε δ) 1 := lt_min (lt_min hε hδ) one_pos
  have ht₀ : 0 < t₀ ∧ t₀ < ε ∧ t₀ < 1 ∧ t₀ < δ := by
    refine ⟨half_pos hε1, ?_, ?_, ?_⟩ <;> simp only [t₀] <;>
      linarith [min_le_left (min ε δ) 1, min_le_right (min ε δ) 1, min_le_left ε δ,
        min_le_right ε δ]
  have hmem : ∀ t ∈ Icc (0 : ℝ) t₀, strip d t 0 ∈ (c d.1).source := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · rw [(h.strip_ends d).1]
      exact (h.pt_mem_source d.1).1
    · obtain ⟨r, hr, e⟩ := hsub ⟨h0, ht.2.trans_lt ht₀.2.1⟩
      exact e ▸ (h.symm_mem (ray_mem_ball hr d.2)).1
  have hρ : ContinuousOn (fun t => ‖c d.1 (strip d t 0)‖) (Icc 0 t₀) :=
    ((c d.1).continuousOn.comp
      ((h.strip_zero_continuous d).mono (Icc_subset_Icc_right ht₀.2.2.1.le)) hmem).norm
  obtain ⟨R, hR, hRe⟩ := hsub ⟨ht₀.1, ht₀.2.1⟩
  refine ⟨R, ⟨hR.1, hR.2.le⟩, fun r hr => ?_⟩
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc ht₀.1.le hρ (show r ∈ Icc _ _ from ⟨by
      simp only [(h.strip_ends d).1, (h.pt_mem_source d.1).2, norm_zero]; exact hr.1.le, by
      simp only [hRe, (h.symm_mem (ray_mem_ball hR d.2)).2]
      simpa [abs_of_pos hR.1] using hr.2.le⟩)
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun e => by
    subst e
    simp only [(h.strip_ends d).1, (h.pt_mem_source d.1).2, norm_zero] at hte
    exact hr.1.ne hte
  obtain ⟨r', hr', e⟩ := hsub ⟨ht0, ht.2.trans_lt ht₀.2.1⟩
  simp only [e, (h.symm_mem (ray_mem_ball hr' d.2)).2] at hte
  simp [abs_of_pos hr'.1] at hte
  exact ⟨t, ⟨ht0, lt_min (ht.2.trans_lt ht₀.2.2.2) (ht.2.trans_lt ht₀.2.2.1)⟩,
    e.trans (by rw [hte])⟩

omit [T2Space S] [Finite κ] in
/-- An arc covers a beginning of its radius. -/
theorem exists_radius_subset (d : Fin m × ZMod 4) :
    ∃ r₀ ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) r₀,
      (c d.1).symm (r * Complex.I ^ d.2.val) ∈ arcSet strip d := by
  obtain ⟨r₀, hr₀, hr⟩ := h.exists_radius_subset_image d one_pos
  exact ⟨r₀, hr₀, fun r hr' => image_mono (Ioo_subset_Ioo_right (min_le_right 1 1)) (hr r hr')⟩

/-- The crossings of the arcs met by going straight from an end, and arcs covering its curve. -/
theorem exists_cover (d : Fin m × ZMod 4) :
    ∀ y ∈ range (K (own d)),
      (∃ (k : ℕ), y = pt ((fun x => ((edge x).1, (edge x).2 + 2))^[k] d).1) ∨
        ∃ e, own e = own d ∧ y ∈ arcSet strip e := by
  classical
  set st : Fin m × ZMod 4 → Fin m × ZMod 4 := fun e => ((edge e).1, (edge e).2 + 2)
  have h22 : ∀ j : ZMod 4, j + 2 + 2 = j := by decide
  have hst : Injective st := fun e e' hee => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hee
    rw [← h.edge_edge e, ← h.edge_edge e',
      show edge e = edge e' from Prod.ext h1 (add_right_cancel h2)]
  set O : Set (Fin m × ZMod 4) := {e | ∃ k : ℕ, st^[k] d = e}
  have hOst : ∀ e ∈ O, ∃ e' ∈ O, st e' = e := by
    rintro e ⟨k, rfl⟩
    have hp := minimalPeriod_pos_of_mem_periodicPts (hst.mem_periodicPts d)
    refine ⟨st^[k + (minimalPeriod st d - 1)] d, ⟨_, rfl⟩, ?_⟩
    rw [← iterate_succ_apply' st, Nat.succ_eq_add_one,
      show k + (minimalPeriod st d - 1) + 1 = k + minimalPeriod st d by omega, iterate_add_apply,
      iterate_minimalPeriod]
  have hOown : ∀ e ∈ O, own e = own d := by
    rintro e ⟨k, rfl⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      exact ((h.own_add_two (edge (st^[k] d))).trans (h.own_edge_and_mem _).1).trans ih
  set A : Set (Fin m × ZMod 4) := O ∪ edge '' O
  have hAown : ∀ e ∈ A, own e = own d := by
    rintro e (he | ⟨e, he, rfl⟩)
    · exact hOown e he
    · exact (h.own_edge_and_mem e).1.trans (hOown e he)
  set γ : Fin m × ZMod 4 → ℝ → S := fun e t => strip e t 0
  set U : Set S := ⋃ e ∈ A, γ e '' Icc 0 1
  have hvert : ∀ e ∈ A, (∃ o ∈ O, o.1 = e.1) ∧ ∃ o ∈ O, o.1 = (edge e).1 := by
    rintro e (he | ⟨e, ⟨k, rfl⟩, rfl⟩)
    · exact ⟨⟨e, he, rfl⟩, st e,
        he.elim fun k hk => ⟨k + 1, by rw [iterate_succ_apply', hk]⟩, rfl⟩
    · exact ⟨⟨st (st^[k] d), ⟨k + 1, iterate_succ_apply' _ _ _⟩, rfl⟩,
        st^[k] d, ⟨k, rfl⟩, by rw [h.edge_edge]⟩
  have hU : IsClosed U := A.toFinite.isClosed_biUnion fun e _ =>
    (isCompact_Icc.image_of_continuousOn (h.strip_zero_continuous e)).isClosed
  -- a point of the cover is a crossing of the orbit or an inner point
  have hsplit : ∀ y ∈ U, (∃ o ∈ O, y = pt o.1) ∨ ∃ e ∈ A, y ∈ arcSet strip e := by
    intro y hy
    obtain ⟨e, he, t, ht, rfl⟩ := mem_iUnion₂.1 hy
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · obtain ⟨o, ho, hoe⟩ := (hvert e he).1
      exact .inl ⟨o, ho, (h.strip_ends e).1.trans (by rw [hoe])⟩
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · obtain ⟨o, ho, hoe⟩ := (hvert e he).2
      exact .inl ⟨o, ho, (h.strip_ends e).2.trans (by rw [hoe])⟩
    exact .inr ⟨e, he, t, ⟨ht0, ht1⟩, rfl⟩
  have hopen : ∀ y ∈ U, U ∈ 𝓝[range (K (own d))] y := by
    intro y hy
    rcases hsplit y hy with ⟨o, hoO, rfl⟩ | ⟨e, he, hye⟩
    · obtain ⟨o', ho', ho'o⟩ := hOst o hoO
      have hopp : edge o' = (o.1, o.2 + 2) := by
        rw [← ho'o]
        exact Prod.ext rfl (h22 _).symm
      have hoppA : (o.1, o.2 + 2) ∈ A := Or.inr ⟨o', ho', hopp⟩
      obtain ⟨r₁, hr₁, hsub₁⟩ := h.exists_radius_subset o
      obtain ⟨r₂, hr₂, hsub₂⟩ := h.exists_radius_subset (o.1, o.2 + 2)
      obtain ⟨hps, hp0⟩ := h.pt_mem_source o.1
      have hev : ∀ᶠ x in 𝓝 (pt o.1), x ∈ (c o.1).source ∧
          ‖c o.1 x‖ < min r₁ r₂ ∧ (x ∈ range (K (own o)) →
            (c o.1 x * (-Complex.I) ^ o.2.val).im = 0) := by
        have hc : Tendsto (c o.1) (𝓝 (pt o.1)) (𝓝 0) := hp0 ▸ (c o.1).continuousAt hps
        filter_upwards [(c o.1).open_source.mem_nhds hps,
          hc.eventually (Metric.ball_mem_nhds 0 (lt_min hr₁.1 hr₂.1)),
          hc.eventually (h.own_axis o)] with x hx hx' hown
        refine ⟨hx, by simpa using hx', fun hxK => ?_⟩
        rw [(c o.1).left_inv hx] at hown
        exact hown.1 hxK
      rw [hOown o hoO] at hev
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with x ⟨hx, hlt, him⟩ hxK
      set z := c o.1 x
      by_cases hz0 : z = 0
      · refine mem_iUnion₂.2 ⟨o, .inl hoO, 0, left_mem_Icc.2 zero_le_one, ?_⟩
        show strip o 0 0 = x
        rw [(h.strip_ends o).1, ← h.centre, ← hz0, (c o.1).left_inv hx]
      have hzA : z.im = 0 ∨ z.re = 0 := (h.axis o.1 z (h.target o.1 ▸ (c o.1).map_source hx)).1
        ((c o.1).left_inv hx ▸ mem_iUnion.2 ⟨_, hxK⟩)
      obtain ⟨j, hj⟩ := exists_ray hzA
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hjo := him hxK
      rw [hj, (ray_turned hn j o.2).1] at hjo
      rw [← (c o.1).left_inv hx, show c o.1 x = z from rfl, hj]
      rcases hjo with rfl | rfl
      · obtain ⟨t, ht, e⟩ := hsub₁ _ ⟨hn, hlt.trans_le (min_le_left _ _)⟩
        exact mem_iUnion₂.2 ⟨o, .inl hoO, t, Ioo_subset_Icc_self ht, e⟩
      · obtain ⟨t, ht, e⟩ := hsub₂ _ ⟨hn, hlt.trans_le (min_le_right _ _)⟩
        exact mem_iUnion₂.2 ⟨_, hoppA, t, Ioo_subset_Icc_self ht, e⟩
    · have := h.arcSet_mem_nhdsWithin hye
      rw [hAown e he] at this
      exact mem_of_superset this fun x ⟨t, ht, e'⟩ =>
        mem_iUnion₂.2 ⟨e, he, t, Ioo_subset_Icc_self ht, e'⟩
  have hemb := h.isEmbedding (own d)
  have hclopen : IsClopen (K (own d) ⁻¹' U) := ⟨hU.preimage hemb.continuous,
    isOpen_iff_mem_nhds.2 fun u hu => by
      have := hopen _ hu
      rw [← hemb.map_nhds_eq] at this
      exact this⟩
  obtain ⟨u₀, hu₀⟩ := h.pt_mem_range d
  have hne : (K (own d) ⁻¹' U).Nonempty := ⟨u₀, mem_iUnion₂.2
    ⟨d, .inl ⟨0, rfl⟩, 0, left_mem_Icc.2 zero_le_one, (h.strip_ends d).1.trans hu₀.symm⟩⟩
  rintro _ ⟨u, rfl⟩
  have huU : K (own d) u ∈ U := (hclopen.eq_univ hne).symm.subset (mem_univ u)
  rcases hsplit _ huU with ⟨o, ⟨k, rfl⟩, ho⟩ | ⟨e, he, hye⟩
  exacts [.inl ⟨k, ho⟩, .inr ⟨e, hAown e he, hye⟩]

/-- **Going straight reaches every crossing of a curve.** -/
theorem exists_iterate (d : Fin m × ZMod 4) {q : Fin m} (hq : pt q ∈ range (K (own d))) :
    ∃ k : ℕ, ((fun x => ((edge x).1, (edge x).2 + 2))^[k] d).1 = q := by
  rcases h.exists_cover d _ hq with ⟨k, hk⟩ | ⟨e, -, he⟩
  · exact ⟨k, (h.pt_injective hk).symm⟩
  · exact absurd ⟨q, rfl⟩ (h.arcSet_subset e he).2

/-- **The arcs cover a curve with a crossing.** -/
theorem exists_arcSet (d : Fin m × ZMod 4) {y : S} (hy : y ∈ range (K (own d)))
    (hy' : y ∉ range pt) : ∃ e, own e = own d ∧ y ∈ arcSet strip e := by
  rcases h.exists_cover d y hy with ⟨k, hk⟩ | he
  exacts [absurd ⟨_, hk.symm⟩ hy', he]

/-- Two arcs with a common inner point have the same inner points. -/
theorem arcSet_subset_arcSet {d e : Fin m × ZMod 4} {y : S} (hd : y ∈ arcSet strip d)
    (he : y ∈ arcSet strip e) : arcSet strip e ⊆ arcSet strip d := by
  have hk : own e = own d := by_contra fun hne => (h.arcSet_subset d hd).2
    (h.inter_subset _ _ hne ⟨(h.arcSet_subset e he).1, (h.arcSet_subset d hd).1⟩)
  have hE : IsPreconnected (arcSet strip e) :=
    isPreconnected_Ioo.image _ ((h.strip_zero_continuous e).mono Ioo_subset_Icc_self)
  have hC : IsClosed ((fun t => strip d t 0) '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn (h.strip_zero_continuous d)).isClosed
  have hclo : ∀ x ∈ arcSet strip e, x ∈ (fun t => strip d t 0) '' Icc 0 1 →
      x ∈ arcSet strip d := by
    rintro x hx ⟨t, ht, rfl⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e' => ?_, lt_of_le_of_ne ht.2 fun e' => ?_⟩, rfl⟩
    · exact (h.arcSet_subset e hx).2 ⟨d.1, by subst e'; exact (h.strip_ends d).1.symm⟩
    · exact (h.arcSet_subset e hx).2 ⟨(edge d).1, by subst e'; exact (h.strip_ends d).2.symm⟩
  have hW : ∀ x ∈ arcSet strip d,
      ∃ W, IsOpen W ∧ x ∈ W ∧ W ∩ range (K (own d)) ⊆ arcSet strip d := fun x hx => by
    obtain ⟨W, hW, hxW, hsub⟩ := mem_nhdsWithin.1 (h.arcSet_mem_nhdsWithin hx)
    exact ⟨W, hW, hxW, hsub⟩
  choose W hWo hxW hWs using hW
  set V := ⋃ (x) (hx : x ∈ arcSet strip d), W x hx
  rcases isPreconnected_iff_subset_of_disjoint.1 hE V _
    (isOpen_iUnion fun x => isOpen_iUnion fun hx => hWo x hx) hC.isOpen_compl
    (fun x hx => by
      by_cases hxc : x ∈ (fun t => strip d t 0) '' Icc 0 1
      · exact .inl (mem_iUnion₂.2 ⟨x, hclo x hx hxc, hxW x _⟩)
      · exact .inr hxc)
    (eq_empty_of_forall_notMem fun x ⟨hxe, hxV, hxC⟩ => by
      obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hxV
      obtain ⟨t, ht, rfl⟩ := hWs w hw ⟨hxw, hk ▸ (h.arcSet_subset e hxe).1⟩
      exact hxC ⟨t, Ioo_subset_Icc_self ht, rfl⟩) with hV | hV
  · intro x hx
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 (hV hx)
    exact hWs w hw ⟨hxw, hk ▸ (h.arcSet_subset e hx).1⟩
  · obtain ⟨t, ht, hty⟩ := hd
    exact absurd ⟨t, Ioo_subset_Icc_self ht, hty⟩ (hV he)

/-- **An inner point determines its arc up to the choice of the first end.** -/
theorem eq_or_eq_edge {d e : Fin m × ZMod 4} {y : S} (hd : y ∈ arcSet strip d)
    (he : y ∈ arcSet strip e) : e = d ∨ e = edge d := by
  have heq : arcSet strip e ⊆ arcSet strip d := h.arcSet_subset_arcSet hd he
  -- the radius of `e` is covered near one end of `d`
  obtain ⟨r₀, hr₀, hrad⟩ := h.exists_radius_subset e
  set q : ℝ → S := fun r => (c e.1).symm (r * Complex.I ^ e.2.val)
  have hq0 : Tendsto q (𝓝[>] 0) (𝓝 (pt e.1)) := by
    rw [← h.centre]
    refine ((c e.1).continuousAt_symm
      (h.target e.1 ▸ Metric.mem_ball_self one_pos)).tendsto.comp ?_
    refine (show Continuous fun r : ℝ => (r : ℂ) * Complex.I ^ e.2.val by fun_prop).tendsto' 0 0
      (by simp) |>.mono_left nhdsWithin_le_nhds
  by_contra hcon
  obtain ⟨hne, hne'⟩ := not_or.1 hcon
  -- near each end of `d` the points are off that radius or far from the crossing
  have hend : ∀ (x : Fin m × ZMod 4) (l : Filter ℝ), e ≠ x →
      Tendsto (fun t => strip d t 0) l (𝓝 (pt x.1)) →
      (∀ᶠ t in l, ∃ r ∈ Ioo (0 : ℝ) 1, strip d t 0 = (c x.1).symm (r * Complex.I ^ x.2.val)) →
      ∃ T ∈ l, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ T, strip d t 0 ≠ q r := by
    intro x l hex hlim hray
    by_cases hp : e.1 = x.1
    · refine ⟨_, hray, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr t ⟨r', hr', e'⟩ heq'
      rw [e'] at heq'
      simp only [q, hp] at heq'
      have hco := congrArg (c x.1) heq'
      rw [(h.symm_mem (ray_mem_ball hr' _)).2, (h.symm_mem (ray_mem_ball hr _)).2] at hco
      have := (ray_turned hr'.1 x.2 e.2).2
      rw [hco, (ray_turned hr.1 e.2 e.2).2] at this
      exact hex (Prod.ext hp ((this.1 rfl).symm))
    · obtain ⟨U, V, hU, hV, hxU, heV, hd'⟩ := t2_separation (h.pt_injective.ne (Ne.symm hp))
      refine ⟨_, hlim (hU.mem_nhds hxU), ?_⟩
      filter_upwards [hq0 (hV.mem_nhds heV)] with r hr t ht heq'
      exact disjoint_left.1 hd' (show strip d t 0 ∈ U from ht) (by rw [heq']; exact hr)
  have hcont := h.strip_zero_continuous d
  obtain ⟨T₀, hT₀, hev₀⟩ := hend d (𝓝[>] 0) hne (by
    have := hcont 0 (left_mem_Icc.2 zero_le_one)
    rw [ContinuousWithinAt, (h.strip_ends d).1] at this
    exact this.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))) (h.strip_start d)
  obtain ⟨T₁, hT₁, hev₁⟩ := hend (edge d) (𝓝[<] 1) hne' (by
    have := hcont 1 (right_mem_Icc.2 zero_le_one)
    rw [ContinuousWithinAt, (h.strip_ends d).2] at this
    exact this.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))) (h.strip_finish d)
  obtain ⟨a, ha, haT⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hT₀
  obtain ⟨b, hb, hbT⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hT₁
  have hmid : IsClosed ((fun t => strip d t 0) '' Icc (max a 0) (min b 1)) :=
    (isCompact_Icc.image_of_continuousOn (hcont.mono
      (Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)))).isClosed
  have hevm : ∀ᶠ r in 𝓝[>] (0 : ℝ), q r ∉ (fun t => strip d t 0) '' Icc (max a 0) (min b 1) := by
    refine hq0 (hmid.isOpen_compl.mem_nhds ?_)
    rintro ⟨t, ht, hte⟩
    exact (h.strip_mem d t ⟨lt_of_lt_of_le (mem_Ioi.1 ha) ((le_max_left a 0).trans ht.1),
      lt_of_le_of_lt (ht.2.trans (min_le_left b 1)) (mem_Iio.1 hb)⟩).2 ⟨e.1, hte.symm⟩
  obtain ⟨r, h₀, h₁, hm, hr⟩ :=
    (hev₀.and (hev₁.and (hevm.and (Ioo_mem_nhdsGT hr₀.1)))).exists
  obtain ⟨t, ht, hte⟩ := heq (hrad r hr)
  rcases lt_or_ge t (max a 0) with hta | hta
  · rw [max_eq_left (mem_Ioi.1 ha).le] at hta
    exact h₀ t (haT ⟨ht.1, hta⟩) hte
  rcases lt_or_ge (min b 1) t with htb | htb
  · rw [min_eq_left (mem_Iio.1 hb).le] at htb
    exact h₁ t (hbT ⟨htb, ht.2⟩) hte
  exact hm ⟨t, ⟨hta, htb⟩, hte⟩

end IsCodePicture

end FloerTheory.BorderedUniqueness

end
