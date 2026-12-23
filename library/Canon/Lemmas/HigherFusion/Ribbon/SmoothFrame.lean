import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Smoothing normal fields of families of curves

A normal framing of a family of curves is continuous, while a framed tangle carries a smooth field
that is nowhere tangent.  A continuous field that is nowhere tangent to a smooth family of
velocities is joined, by straight segments of nowhere tangent fields, to a smooth one with the same
prescribed values at the ends of the arcs, and to a periodic one along closed curves.

## Main results

* `HigherFusion.Ribbon.exists_smooth_approx`: smooth approximation inside an open set of values
  with prescribed values on a closed set.
* `HigherFusion.Ribbon.exists_smooth_frame_arc`: smoothing along a family of arcs.
* `HigherFusion.Ribbon.exists_smooth_frame_circle`: smoothing along a family of closed curves.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A field on a compact set is approximated by a smooth one with prescribed values on a closed
part. -/
theorem exists_smooth_approx {Q B : Set P} (hQ : IsCompact Q) (hB : IsClosed B) {ξ e : P → V}
    (hξ : ContinuousOn ξ Q) (he : ContDiff ℝ ∞ e) (heq : ∀ p ∈ Q ∩ B, ξ p = e p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : P → V, ContDiff ℝ ∞ η ∧ (∀ p ∈ Q ∩ B, η p = e p) ∧
      ∀ p ∈ Q, dist (η p) (ξ p) < δ := by
  let t : P → Set V := fun p => {u | p ∈ Q → dist u (ξ p) < δ ∧ (p ∈ B → u = e p)}
  obtain ⟨η, hη, hηt⟩ := IsotopyExtension.exists_contDiff_forall_mem_convex_of_local (t := t)
    (fun p u hu w hw α β hα hβ hαβ hp =>
      ⟨(convex_ball (ξ p) δ) (hu hp).1 (hw hp).1 hα hβ hαβ, fun hpB => by
        rw [(hu hp).2 hpB, (hw hp).2 hpB, ← add_smul, hαβ, one_smul]⟩) fun p => by
    by_cases hp : p ∈ Q
    case neg =>
      exact ⟨Qᶜ, hQ.isClosed.isOpen_compl.mem_nhds hp, 0, contDiffOn_const,
        fun y hy hyQ => absurd hyQ hy⟩
    by_cases hpB : p ∈ B
    · have hev : ∀ᶠ y in 𝓝 p, y ∈ Q → dist (e y) (ξ y) < δ := by
        have h1 : Tendsto (fun y => dist (e y) (ξ y)) (𝓝[Q] p) (𝓝 0) := by
          have := (he.continuous.continuousAt.continuousWithinAt (s := Q) (x := p)).dist (hξ p hp)
          simpa [ContinuousWithinAt, heq p ⟨hp, hpB⟩] using this
        exact eventually_nhdsWithin_iff.1 (h1.eventually (Iio_mem_nhds hδ))
      exact ⟨_, hev, e, he.contDiffOn, fun y hy hyQ => ⟨hy hyQ, fun _ => rfl⟩⟩
    · have hev : ∀ᶠ y in 𝓝 p, y ∈ Q → dist (ξ p) (ξ y) < δ := by
        have h1 : Tendsto (fun y => dist (ξ p) (ξ y)) (𝓝[Q] p) (𝓝 0) := by
          simpa [ContinuousWithinAt] using (continuousWithinAt_const (b := ξ p)).dist (hξ p hp)
        exact eventually_nhdsWithin_iff.1 (h1.eventually (Iio_mem_nhds hδ))
      exact ⟨{y | y ∈ Q → dist (ξ p) (ξ y) < δ} ∩ Bᶜ,
        inter_mem hev (hB.isOpen_compl.mem_nhds hpB), fun _ => ξ p, contDiffOn_const,
        fun y hy hyQ => ⟨hy.1 hyQ, fun h => absurd h hy.2⟩⟩
  exact ⟨η, hη, fun p hp => (hηt p hp.1).2 hp.2, fun p hp => (hηt p hp).1⟩

/-- The pairs of a point and a vector that is nowhere a multiple of the velocity at the point. -/
def normalSet (w : P → V) : Set (P × V) :=
  {q | LinearIndependent ℝ ![w q.1, q.2]}

omit [FiniteDimensional ℝ P] [NormedSpace ℝ P] in
/-- Nowhere tangent vectors form an open set. -/
theorem isOpen_normalSet [FiniteDimensional ℝ V] {w : P → V} (hw : Continuous w) :
    IsOpen (normalSet w) :=
  (isOpen_setOfPred_linearIndependent (𝕜 := ℝ)).preimage (continuous_pi fun i => by
    fin_cases i
    · exact hw.comp continuous_fst
    · exact continuous_snd)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- Membership in the nowhere tangent set, spelled out. -/
theorem mem_normalSet {w : P → V} {p : P} {u : V} (hw : w p ≠ 0) :
    (p, u) ∈ normalSet w ↔ ∀ c : ℝ, u ≠ c • w p :=
  (LinearIndependent.pair_iff' hw).trans (forall_congr' fun _ => ne_comm)

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ P] [NormedSpace ℝ P] in
/-- Vectors close enough to a nowhere tangent field on a compact set are nowhere tangent. -/
theorem exists_normal_margin {w : P → V} (hw : Continuous w) {Q : Set P} (hQ : IsCompact Q)
    (hw0 : ∀ p ∈ Q, w p ≠ 0) {ξ : P → V} (hξ : ContinuousOn ξ Q)
    (hn : ∀ p ∈ Q, ∀ c : ℝ, ξ p ≠ c • w p) :
    ∃ δ > 0, ∀ p ∈ Q, ∀ u ∈ ball (ξ p) δ, ∀ c : ℝ, u ≠ c • w p := by
  obtain ⟨δ, hδ, hδG⟩ := (hQ.image_of_continuousOn
    (continuousOn_id.prodMk hξ)).exists_cthickening_subset_open (isOpen_normalSet hw)
    (image_subset_iff.2 fun p hp => (mem_normalSet (hw0 p hp)).2 (hn p hp))
  refine ⟨δ, hδ, fun p hp u hu => (mem_normalSet (hw0 p hp)).1 (hδG ?_)⟩
  refine mem_cthickening_of_dist_le (p, u) (p, ξ p) δ _ ⟨p, hp, rfl⟩ ?_
  rw [Prod.dist_eq, dist_self, max_le_iff]
  exact ⟨hδ.le, (mem_ball.1 hu).le⟩

/-- **Smoothing along a family of arcs.** -/
theorem exists_smooth_frame_arc {w : ℝ × ℝ → V} (hw : Continuous w) {s₀ s₁ : ℝ}
    (hw0 : ∀ p ∈ Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1, w p ≠ 0) {ξ : ℝ × ℝ → V}
    (hξ : ContinuousOn ξ (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1))
    (hn : ∀ p ∈ Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1, ∀ c : ℝ, ξ p ≠ c • w p)
    {e : ℝ × ℝ → V} (he : ContDiff ℝ ∞ e)
    (hend : ∀ s ∈ Icc s₀ s₁, ξ (s, 0) = e (s, 0) ∧ ξ (s, 1) = e (s, 1)) :
    ∃ η : ℝ × ℝ → V, ContDiff ℝ ∞ η ∧
      (∀ s ∈ Icc s₀ s₁, η (s, 0) = e (s, 0) ∧ η (s, 1) = e (s, 1)) ∧
      ∀ p ∈ Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1, ∀ u ∈ segment ℝ (ξ p) (η p), ∀ c : ℝ, u ≠ c • w p := by
  obtain ⟨δ, hδ, hball⟩ :=
    exists_normal_margin hw (isCompact_Icc.prod isCompact_Icc) hw0 hξ hn
  obtain ⟨η, hη, hηe, hdist⟩ := exists_smooth_approx (isCompact_Icc.prod isCompact_Icc)
    (B := Prod.snd ⁻¹' ({0, 1} : Set ℝ))
    (((Set.finite_singleton (1 : ℝ)).insert 0).isClosed.preimage continuous_snd) hξ he
    (fun p hp => by
      obtain ⟨s, t⟩ := p
      rcases hp.2 with h | h
      · obtain rfl : t = 0 := h
        exact (hend s hp.1.1).1
      · obtain rfl : t = 1 := h
        exact (hend s hp.1.1).2) hδ
  exact ⟨η, hη,
    fun s hs => ⟨hηe _ ⟨⟨hs, left_mem_Icc.2 zero_le_one⟩, Or.inl rfl⟩,
      hηe _ ⟨⟨hs, right_mem_Icc.2 zero_le_one⟩, Or.inr rfl⟩⟩,
    fun p hp u hu => hball p hp u
      ((convex_ball _ δ).segment_subset (mem_ball_self hδ) (hdist p hp) hu)⟩

/-- The weight of the shifted copy in the periodic blend: `0` up to `1/3` and `1` from `2/3` on. -/
def blend (x : ℝ) : ℝ := Real.smoothTransition (3 * x - 1)

/-- The blend, over the fractional part of the last coordinate, of a field and its shift. -/
def periodicBlend (f : ℝ × ℝ → V) (p : ℝ × ℝ) : V :=
  (1 - blend (Int.fract p.2)) • f (p.1, Int.fract p.2) +
    blend (Int.fract p.2) • f (p.1, Int.fract p.2 - 1)

omit [FiniteDimensional ℝ V] in
/-- Near an integer the blend is a shift of the field. -/
theorem periodicBlend_eq_shift (f : ℝ × ℝ → V) {k : ℤ} {p : ℝ × ℝ} (hk : |p.2 - k| < 1 / 3) :
    periodicBlend f p = f (p.1, p.2 - k) := by
  rw [abs_lt] at hk
  rcases lt_or_ge p.2 k with hlt | hge
  · have hfl : Int.fract p.2 = p.2 - (k - 1 : ℤ) :=
      Int.fract_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith, k - 1, by simp⟩
    have h1 : blend (Int.fract p.2) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [hfl]; push_cast; linarith)
    rw [periodicBlend, h1, sub_self, zero_smul, one_smul, zero_add, hfl]
    push_cast
    congr 2
    ring
  · have hfl : Int.fract p.2 = p.2 - k :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, k, by simp⟩
    have h1 : blend (Int.fract p.2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by rw [hfl]; linarith)
    rw [periodicBlend, h1, sub_zero, zero_smul, one_smul, add_zero, hfl]

omit [FiniteDimensional ℝ V] in
/-- The blend of a smooth field is smooth. -/
theorem contDiff_periodicBlend {f : ℝ × ℝ → V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (periodicBlend f) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have hshift : ∀ r : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => f (q.1, q.2 - r) := fun r =>
    hf.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  set k : ℤ := ⌊p.2⌋
  have hfloor := Int.fract_add_floor p.2
  by_cases h0 : Int.fract p.2 = 0
  · refine (hshift k).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt ((continuous_snd.sub continuous_const).abs)
      continuous_const).mem_nhds (show |p.2 - k| < 1 / 3 by
        rw [show p.2 - k = 0 by linarith]; norm_num)] with q hq
    exact periodicBlend_eq_shift f hq
  · have hpos : 0 < Int.fract p.2 := (Int.fract_nonneg _).lt_of_ne (Ne.symm h0)
    have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ => blend (q.2 - k) :=
      Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_snd.sub contDiff_const)).sub contDiff_const)
    refine (((contDiff_const (c := (1 : ℝ))).sub hb).smul (hshift k)).add
      (hb.smul (hshift (k + 1))) |>.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
      (show p.2 ∈ Ioo (k : ℝ) (k + 1) from
        ⟨by linarith, Int.lt_floor_add_one _⟩)] with q hq
    have hfl : Int.fract q.2 = q.2 - k :=
      Int.fract_eq_iff.2 ⟨by linarith [hq.1], by linarith [hq.2], k, by simp⟩
    simp only [periodicBlend, hfl, sub_sub]
    rfl

/-- **Smoothing along a family of closed curves.** -/
theorem exists_smooth_frame_circle {w : ℝ × ℝ → V} (hw : Continuous w)
    (hwp : ∀ s t, w (s, t + 1) = w (s, t)) {s₀ s₁ : ℝ}
    (hw0 : ∀ s ∈ Icc s₀ s₁, ∀ t, w (s, t) ≠ 0) {ξ : ℝ × ℝ → V}
    (hξ : ContinuousOn ξ (Icc s₀ s₁ ×ˢ univ)) (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t))
    (hn : ∀ s ∈ Icc s₀ s₁, ∀ t, ∀ c : ℝ, ξ (s, t) ≠ c • w (s, t)) :
    ∃ η : ℝ × ℝ → V, ContDiff ℝ ∞ η ∧ (∀ s t, η (s, t + 1) = η (s, t)) ∧
      ∀ s ∈ Icc s₀ s₁, ∀ t, ∀ u ∈ segment ℝ (ξ (s, t)) (η (s, t)), ∀ c : ℝ,
        u ≠ c • w (s, t) := by
  have hQ : Icc s₀ s₁ ×ˢ Icc (-1 : ℝ) 1 ⊆ Icc s₀ s₁ ×ˢ univ :=
    Set.prod_mono subset_rfl (subset_univ _)
  obtain ⟨δ, hδ, hball⟩ := exists_normal_margin hw (isCompact_Icc.prod isCompact_Icc)
    (fun p hp => hw0 p.1 hp.1 p.2) (hξ.mono hQ) fun p hp => hn p.1 hp.1 p.2
  obtain ⟨η₀, hη₀, -, hdist⟩ := exists_smooth_approx
    (isCompact_Icc.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) isClosed_empty (hξ.mono hQ)
    (contDiff_const (c := (0 : V))) (fun p hp => hp.2.elim) hδ
  let η : ℝ × ℝ → V := periodicBlend η₀
  have hsm : ContDiff ℝ ∞ η := contDiff_periodicBlend hη₀
  have hper : ∀ {f : ℝ × ℝ → V}, (∀ s t, f (s, t + 1) = f (s, t)) → ∀ s t,
      f (s, Int.fract t) = f (s, t) := fun {f} hf s t => by
    have h : Function.Periodic (fun t => f (s, t)) 1 := hf s
    rw [← Int.self_sub_floor]
    simpa using h.sub_int_mul_eq (x := t) ⌊t⌋
  refine ⟨η, hsm, fun s t => ?_, fun s hs t u hu => ?_⟩
  · show periodicBlend η₀ (s, t + 1) = periodicBlend η₀ (s, t)
    simp only [periodicBlend, Int.fract_add_one]
  · have h0 := Int.fract_nonneg t
    have h1 := (Int.fract_lt_one t).le
    have hin : η (s, t) ∈ ball (ξ (s, Int.fract t)) δ := by
      refine (convex_ball _ δ) (hdist (s, Int.fract t) ⟨hs, by linarith, h1⟩) ?_
        (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
        (sub_add_cancel 1 _)
      have h := hdist (s, Int.fract t - 1) ⟨hs, by linarith, by linarith⟩
      rw [← hξp s (Int.fract t - 1), sub_add_cancel] at h
      exact h
    rw [← hper hξp s t] at hu
    rw [← hper hwp s t]
    exact hball (s, Int.fract t) ⟨hs, by linarith, h1⟩ u
      ((convex_ball _ δ).segment_subset (mem_ball_self hδ) hin hu)

end HigherFusion.Ribbon
