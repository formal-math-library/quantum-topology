/-
Limits of the values on a segment that moves with the disc.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.SumFormula

/-!
# Limits on a moving segment

Let a function `θ` measure the time along the middle line of some discs: along `w` it grows with the
speed one from the value `T w` at the centre.  Then the segment at the height `τ - T w` moves along
with a disc that is translated.  So if discs converge after translations, then their values on this
segment converge, too.

## Main results

* `SymplecticKhovanov.exists_forall_dist_moving`: discs near a translate of a disc.
* `SymplecticKhovanov.tendstoUniformlyOn_moving`: convergence of the values of a function.
-/

open scoped Topology
open Set Filter Metric HeegaardFloer FloerAnalysis SeidelSmith
open FloerAnalysis.GLUB (stripCurve splice)

noncomputable section

namespace SymplecticKhovanov

variable {ι X W : Type*} [TopologicalSpace X] [MetricSpace W] {e : X → W}

section Ends

variable {u v : C(closedBall (0 : ℂ) 1, X)} {S : Set C(closedBall (0 : ℂ) 1, X)} {w : S} {η : ℝ}

/-- Discs near `u`, followed by `v` late, are near `u` and near a late translate of `v`. -/
theorem forall_dist_of_mem_laterDiscs (hη : 0 < η) (h : w ∈ laterDiscs e S u v (η / 2)) :
    (∀ s, ∀ t, |t| < η⁻¹ → dist (stripCurve e w.1 s (t + 0)) (stripCurve e u s t) < η) ∧
      ∃ b, η⁻¹ < b ∧ ∀ s, ∀ t, |t| < η⁻¹ →
        dist (stripCurve e w.1 s (t + b)) (stripCurve e v s t) < η := by
  obtain ⟨b, δ, hδ, hb, hd⟩ := h
  have hb' : 2 * η⁻¹ < b := by rwa [inv_div, div_eq_mul_inv] at hb
  have hη' := inv_pos.2 hη
  refine ⟨fun s t ht => ?_, b, by linarith, fun s t ht => ?_⟩ <;> rw [abs_lt] at ht
  · rw [add_comm, ← GLUB.splice_add_left (stripCurve e u) (stripCurve e v) (a := 0) (b := b)
      (t := t) (by linarith) s]
    exact (hd s _).trans_lt (by linarith)
  · rw [add_comm, ← GLUB.splice_add_right (stripCurve e u) (stripCurve e v) (a := 0) (b := b)
      (t := t) (by linarith) s]
    exact (hd s _).trans_lt (by linarith)

/-- Discs near `v`, preceded by `u` early, are near `v` and near an early translate of `u`. -/
theorem forall_dist_of_mem_earlierDiscs (hη : 0 < η) (h : w ∈ earlierDiscs e S u v (η / 2)) :
    (∀ s, ∀ t, |t| < η⁻¹ → dist (stripCurve e w.1 s (t + 0)) (stripCurve e v s t) < η) ∧
      ∃ b, η⁻¹ < b ∧ ∀ s, ∀ t, |t| < η⁻¹ →
        dist (stripCurve e w.1 s (t + -b)) (stripCurve e u s t) < η := by
  obtain ⟨b, δ, hδ, hb, hd⟩ := h
  have hb' : 2 * η⁻¹ < b := by rwa [inv_div, div_eq_mul_inv] at hb
  have hη' := inv_pos.2 hη
  refine ⟨fun s t ht => ?_, b, by linarith, fun s t ht => ?_⟩ <;> rw [abs_lt] at ht
  · rw [add_comm, ← GLUB.splice_add_right (stripCurve e u) (stripCurve e v) (a := -b) (b := 0)
      (t := t) (by linarith) s]
    exact (hd s _).trans_lt (by linarith)
  · rw [add_comm, ← GLUB.splice_add_left (stripCurve e u) (stripCurve e v) (a := -b) (b := 0)
      (t := t) (by linarith) s]
    exact (hd s _).trans_lt (by linarith)

end Ends

variable (he : Topology.IsEmbedding e) {θ : X → ℝ} {T : C(closedBall (0 : ℂ) 1, X) → ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)} (hu : ∀ c : ℝ, θ (stripForm u (1 / 2, c)) = T u + c)
  (hθ : ContinuousAt θ (stripForm u PointCondition.centre)) (τ : ℝ)
include he hu hθ

/-- **Discs near a translate of `u`** have nearly its time, moved by that of the translation, and
nearly its values on the segment that moves with the disc. -/
theorem exists_forall_dist_moving {ε : ℝ} (hε : 0 < ε) : ∃ η > 0,
    ∀ (w : C(closedBall (0 : ℂ) 1, X)) (c : ℝ), (∀ c : ℝ, θ (stripForm w (1 / 2, c)) = T w + c) →
      (∀ s, ∀ t, |t| < η⁻¹ → dist (stripCurve e w s (t + c)) (stripCurve e u s t) < η) →
        |T w + c - T u| < ε ∧
          ∀ s, dist (stripCurve e w s (τ - T w)) (stripCurve e u s (τ - T u)) < ε := by
  obtain ⟨ρ, hρ, h1⟩ : ∃ ρ > 0, ∀ t, |t - (τ - T u)| < ρ → ∀ s,
      dist (stripCurve e u s t) (stripCurve e u s (τ - T u)) < ε / 2 := by
    have hc := GLUB.continuous_stripCurve he.continuous u
    have h2 := (hc.comp continuous_swap).dist
      (hc.comp (continuous_snd.prodMk (continuous_const (X := ℝ × Icc (0 : ℝ) 1) (y := τ - T u))))
    have h3 : ∀ᶠ t in 𝓝 (τ - T u), ∀ s ∈ (univ : Set (Icc (0 : ℝ) 1)),
        dist (stripCurve e u s t) (stripCurve e u s (τ - T u)) < ε / 2 := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
      refine (h2.tendsto (τ - T u, s)).eventually_lt_const ?_
      simpa using half_pos hε
    obtain ⟨ρ, hρ, h4⟩ := Metric.eventually_nhds_iff.1 h3
    exact ⟨ρ, hρ, fun t ht s => h4 (by rwa [Real.dist_eq]) s (mem_univ s)⟩
  obtain ⟨κ, hκ, h2⟩ : ∃ κ > 0, ∀ x, dist (e x) (e (stripForm u PointCondition.centre)) < κ →
      |θ x - T u| < min ε ρ := by
    have h3 := hθ.tendsto.eventually (ball_mem_nhds _ (lt_min hε hρ))
    rw [he.isInducing.nhds_eq_comap] at h3
    obtain ⟨V, hV, h4⟩ := h3
    obtain ⟨κ, hκ, h5⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨κ, hκ, fun x hx => ?_⟩
    have h6 : θ x ∈ ball _ _ := h4 (h5 hx)
    have h7 := hu 0
    rw [add_zero] at h7
    rwa [mem_ball, Real.dist_eq, show θ (stripForm u PointCondition.centre) = T u from h7] at h6
  have hη : 0 < min (min κ (ε / 2)) (|τ - T u| + ρ + 1)⁻¹ :=
    lt_min (lt_min hκ (half_pos hε)) (by positivity)
  refine ⟨_, hη, fun w c hw hwc => ?_⟩
  have h3 : |T w + c - T u| < min ε ρ := by
    rw [← hw c]
    refine h2 _ ?_
    have h4 := hwc ⟨1 / 2, by norm_num, by norm_num⟩ 0 (by rw [abs_zero]; exact inv_pos.2 hη)
    rw [stripCurve, stripCurve, GLUB.apply_stripPointIn, GLUB.apply_stripPointIn, zero_add] at h4
    exact h4.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨h3.trans_le (min_le_left _ _), fun s => ?_⟩
  have h4 : |τ - T w - c - (τ - T u)| < ρ := by
    rw [show τ - T w - c - (τ - T u) = -(T w + c - T u) by ring, abs_neg]
    exact h3.trans_le (min_le_right _ _)
  have h5 : |τ - T w - c| < (min (min κ (ε / 2)) (|τ - T u| + ρ + 1)⁻¹)⁻¹ := by
    refine lt_of_lt_of_le ?_ ((le_inv_comm₀ (by positivity) hη).2 (min_le_right _ _))
    have h6 := abs_sub_abs_le_abs_sub (τ - T w - c) (τ - T u)
    linarith
  have h6 := hwc s _ h5
  rw [sub_add_cancel] at h6
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add (h6.trans_le ((min_le_left _ _).trans
    (min_le_right _ _))) (h1 _ h4 s)).trans_le (add_halves ε).le)

/-- **The values of a function on the moving segment** along discs that converge to `u` after
translations by `c`. -/
theorem tendstoUniformlyOn_moving {E : X → ℂ} (hE : Continuous E) {s₀ s₁ : ℝ} (hs₀ : 0 < s₀)
    (hs : s₀ < s₁) (hs₁ : s₁ < 1) {l : Filter ι} {w : ι → C(closedBall (0 : ℂ) 1, X)}
    (hw : ∀ i, ∀ c : ℝ, θ (stripForm (w i) (1 / 2, c)) = T (w i) + c)
    (h : ∀ η > 0, ∀ᶠ i in l, ∃ c, ∀ s, ∀ t, |t| < η⁻¹ →
      dist (stripCurve e (w i) s (t + c)) (stripCurve e u s t) < η) :
    TendstoUniformlyOn
      (fun i t => planeForm E (stripForm (w i)) (segmentPoint s₀ s₁ (τ - T (w i)) t))
      (fun t => planeForm E (stripForm u) (segmentPoint s₀ s₁ (τ - T u) t)) l (Icc 0 1) := by
  have hseg := fun τ t ht => segmentPoint_mem_openStrip (t := t) τ hs₀ hs hs₁ ht
  refine tendstoUniformlyOn_comp_of_isEmbedding he hE isCompact_Icc (w := fun i t =>
      stripForm (w i) (Complex.equivRealProdCLM (segmentPoint s₀ s₁ (τ - T (w i)) t)))
    (u := fun t => stripForm u (Complex.equivRealProdCLM (segmentPoint s₀ s₁ (τ - T u) t)))
    ((StripDisc.continuousOn_stripForm u).comp ?_ fun t ht => TR.openStrip_subset_strip
      (hseg _ t ht)) (tendstoUniformlyOn_iff.2 fun ε hε => ?_)
  · exact (by fun_prop : Continuous fun t : ℝ => (s₀ + t * (s₁ - s₀), τ - T u)).continuousOn
  obtain ⟨η, hη, h1⟩ := exists_forall_dist_moving he hu hθ τ hε
  filter_upwards [h η hη] with i ⟨c, hc⟩ t ht
  have h2 := (h1 (w i) c (hw i) hc).2
    ⟨s₀ + t * (s₁ - s₀), Ioo_subset_Icc_self (hseg (τ - T u) t ht).1⟩
  rwa [dist_comm, stripCurve, stripCurve, GLUB.apply_stripPointIn, GLUB.apply_stripPointIn] at h2

section Step

variable {l : Filter ι} {w : ι → C(closedBall (0 : ℂ) 1, X)}
  (hw : ∀ i, ∀ c : ℝ, θ (stripForm (w i) (1 / 2, c)) = T (w i) + c)
include hw

/-- Discs that converge to `u` have its time on the same side of `τ`. -/
theorem eventually_lt_iff (hτ : T u ≠ τ) (h : ∀ η > 0, ∀ᶠ i in l, ∀ s, ∀ t, |t| < η⁻¹ →
    dist (stripCurve e (w i) s (t + 0)) (stripCurve e u s t) < η) :
    ∀ᶠ i in l, τ < T (w i) ↔ τ < T u := by
  obtain ⟨η, hη, h1⟩ := exists_forall_dist_moving he hu hθ τ (abs_pos.2 (sub_ne_zero.2 hτ))
  filter_upwards [h η hη] with i hi
  have h2 := (h1 (w i) 0 (hw i) hi).1
  rw [add_zero] at h2
  rcases lt_or_gt_of_ne hτ with h3 | h3
  · rw [abs_of_neg (sub_neg.2 h3), abs_lt] at h2
    constructor <;> intro <;> linarith
  · rw [abs_of_pos (sub_pos.2 h3), abs_lt] at h2
    constructor <;> intro <;> linarith

/-- If late translates of the discs converge, then the time becomes small. -/
theorem eventually_time_lt (h : ∀ η > 0, ∀ᶠ i in l, ∃ b, η⁻¹ < b ∧ ∀ s, ∀ t, |t| < η⁻¹ →
    dist (stripCurve e (w i) s (t + b)) (stripCurve e u s t) < η) : ∀ᶠ i in l, T (w i) < τ := by
  obtain ⟨η, hη, h1⟩ := exists_forall_dist_moving he hu hθ τ one_pos
  have h2 : 0 < min η (|T u| + |τ| + 1)⁻¹ := lt_min hη (by positivity)
  filter_upwards [h _ h2] with i ⟨b, hb, hi⟩
  have h3 := (h1 (w i) b (hw i) fun s t ht => (hi s t (ht.trans_le
    (inv_anti₀ h2 (min_le_left _ _)))).trans_le (min_le_left _ _)).1
  have h4 := (le_inv_comm₀ (by positivity) h2).2 (min_le_right η (|T u| + |τ| + 1)⁻¹)
  rw [abs_lt] at h3
  linarith [le_abs_self (T u), neg_abs_le τ]

/-- If early translates of the discs converge, then the time becomes large. -/
theorem eventually_lt_time (h : ∀ η > 0, ∀ᶠ i in l, ∃ b, η⁻¹ < b ∧ ∀ s, ∀ t, |t| < η⁻¹ →
    dist (stripCurve e (w i) s (t + -b)) (stripCurve e u s t) < η) : ∀ᶠ i in l, τ < T (w i) := by
  obtain ⟨η, hη, h1⟩ := exists_forall_dist_moving he hu hθ τ one_pos
  have h2 : 0 < min η (|T u| + |τ| + 1)⁻¹ := lt_min hη (by positivity)
  filter_upwards [h _ h2] with i ⟨b, hb, hi⟩
  have h3 := (h1 (w i) (-b) (hw i) fun s t ht => (hi s t (ht.trans_le
    (inv_anti₀ h2 (min_le_left _ _)))).trans_le (min_le_left _ _)).1
  have h4 := (le_inv_comm₀ (by positivity) h2).2 (min_le_right η (|T u| + |τ| + 1)⁻¹)
  rw [abs_lt] at h3
  linarith [neg_abs_le (T u), le_abs_self τ]

end Step

end SymplecticKhovanov
