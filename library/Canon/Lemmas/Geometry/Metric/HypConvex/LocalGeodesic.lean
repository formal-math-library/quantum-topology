/-
Local geodesics in spaces with hyperbolically convex balls, and geodesics near a given one.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Local geodesics

A local geodesic preserves distances, up to a common factor, near each parameter.  In a space
whose points are centres of hyperbolically convex balls, two local geodesics that stay close have
convex distance, and next to a given one there is one with any prescribed nearby ends.

## Main results

* `HypConvex.IsGeoOn.dist_le_chord`: two close local geodesics have convex distance.
* `HypConvex.IsGeoOn.exists_near`: existence near a given local geodesic.
-/

open Real Set Metric

namespace HypConvex

variable {X : Type*} [MetricSpace X] {c c' : ℝ → X} {a b : ℝ} {x : X} {r : ℝ}

/-- `c` preserves distances up to the factor `L` near each point of `[a, b]`. -/
def HasSpeedOn (c : ℝ → X) (L a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∃ δ > 0, ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, |s - t| < δ → |s' - t| < δ →
    dist (c s) (c s') = L * |s - s'|

/-- `c` is a local geodesic on `[a, b]`. -/
def IsGeoOn (c : ℝ → X) (a b : ℝ) : Prop :=
  ∃ L ≥ 0, HasSpeedOn c L a b

/-- A part of a speed-`L` curve has speed `L`. -/
theorem HasSpeedOn.mono {L a' b' : ℝ} (h : HasSpeedOn c L a b) (hsub : Icc a' b' ⊆ Icc a b) :
    HasSpeedOn c L a' b' := fun t ht =>
  let ⟨δ, hδ, hd⟩ := h t (hsub ht)
  ⟨δ, hδ, fun s hs s' hs' => hd s (hsub hs) s' (hsub hs')⟩

/-- A part of a local geodesic is one. -/
theorem IsGeoOn.mono {a' b' : ℝ} (h : IsGeoOn c a b) (hsub : Icc a' b' ⊆ Icc a b) :
    IsGeoOn c a' b' :=
  let ⟨L, hL, hc⟩ := h
  ⟨L, hL, hc.mono hsub⟩

/-- Curves that agree on the interval have the same speed. -/
theorem HasSpeedOn.congr {L : ℝ} (h : HasSpeedOn c L a b) (he : EqOn c c' (Icc a b)) :
    HasSpeedOn c' L a b := fun t ht =>
  let ⟨δ, hδ, hd⟩ := h t ht
  ⟨δ, hδ, fun s hs s' hs' h1 h2 => by rw [← he hs, ← he hs']; exact hd s hs s' hs' h1 h2⟩

/-- A curve with a speed is continuous. -/
theorem HasSpeedOn.continuousOn {L : ℝ} (h : HasSpeedOn c L a b) : ContinuousOn c (Icc a b) := by
  intro t ht
  obtain ⟨δ, hδ, hd⟩ := h t ht
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Filter.Tendsto (fun s => L * |s - t|) (nhdsWithin t (Icc a b)) (nhds 0) :=
    ((Continuous.tendsto' (by fun_prop) t 0 (by simp))).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)] with s hs hs'
  rw [mem_ball, Real.dist_eq] at hs'
  exact (hd s hs t ht hs' (by simpa using hδ)).symm

/-- A local geodesic is continuous. -/
theorem IsGeoOn.continuousOn (h : IsGeoOn c a b) : ContinuousOn c (Icc a b) :=
  let ⟨_, _, hc⟩ := h
  hc.continuousOn

/-- The affine parameter of `[a, b]` stays in it. -/
theorem affine_mem {u : ℝ} (hab : a ≤ b) (hu : u ∈ Icc (0 : ℝ) 1) :
    a + u * (b - a) ∈ Icc a b :=
  ⟨le_add_of_nonneg_right (mul_nonneg hu.1 (sub_nonneg.2 hab)),
    by nlinarith [mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.2 hab)]⟩

/-- A local geodesic in a convex ball is a segment, of length its speed times its time. -/
theorem HasSpeedOn.isSegment {L : ℝ} (h : HasSpeedOn c L a b) (hab : a < b) (hB : IsHypBall x r)
    (hm : MapsTo c (Icc a b) (ball x r)) :
    IsSegment (fun u => c (a + u * (b - a))) (c a) (c b) ∧ L * (b - a) = dist (c a) (c b) := by
  have hba : 0 < b - a := sub_pos.2 hab
  set u := fun τ => c (a + τ * (b - a)) with hu
  obtain ⟨w, hw, hwm⟩ := hB.segment (c a) (hm ⟨le_rfl, hab.le⟩) (c b) (hm ⟨hab.le, le_rfl⟩)
  have hum : MapsTo u (Icc 0 1) (ball x r) := fun τ hτ => hm (affine_mem hab.le hτ)
  have hucont : ContinuousOn u (Icc 0 1) :=
    h.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun τ hτ => affine_mem hab.le hτ
  have heq : EqOn u w (Icc 0 1) := fun τ hτ => by
    refine dist_le_zero.1 ((le_chord_of_midpoint (f := fun s => dist (u s) (w s))
      (continuous_dist.comp_continuousOn (hucont.prodMk hw.continuousOn)) (fun s hs => ?_)
      hτ).trans_eq ?_)
    swap
    · simp [hu, hw.zero, hw.one]
    obtain ⟨δ, hδ, hd⟩ := h _ (affine_mem hab.le (Ioo_subset_Icc_self hs))
    set d := min (min s (1 - s)) (δ / (2 * (b - a))) with hddef
    have hd0 : 0 < d := lt_min (lt_min hs.1 (sub_pos.2 hs.2)) (by positivity)
    have hd1 : d ≤ s := (min_le_left _ _).trans (min_le_left _ _)
    have hd2 : d ≤ 1 - s := (min_le_left _ _).trans (min_le_right _ _)
    have hd3 : d * (b - a) < δ := by
      have := (le_div_iff₀ (by positivity)).1 (min_le_right (min s (1 - s)) (δ / (2 * (b - a))))
      rw [← hddef] at this
      linarith
    have hl : s - d ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hd1, by linarith [hs.2]⟩
    have hr : s + d ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
    refine ⟨d, hd0, hl, hr, ?_⟩
    have hin : ∀ τ ∈ Icc (0 : ℝ) 1, s - d + τ * (s + d - (s - d)) ∈ Icc (0 : ℝ) 1 := fun τ hτ => by
      constructor <;> nlinarith [hl.1, hr.2, hτ.1, hτ.2]
    have hnear : ∀ τ ∈ Icc (0 : ℝ) 1,
        |a + (s - d + τ * (s + d - (s - d))) * (b - a) - (a + s * (b - a))| < δ := fun τ hτ => by
      rw [show a + (s - d + τ * (s + d - (s - d))) * (b - a) - (a + s * (b - a)) =
        (2 * τ - 1) * (d * (b - a)) by ring, abs_mul, abs_of_nonneg (mul_nonneg hd0.le hba.le)]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) ?_) hd3
      rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    have hpart : IsSegment (fun τ => u (s - d + τ * (s + d - (s - d)))) (u (s - d)) (u (s + d)) := by
      refine ⟨by simp, by simp, fun τ hτ τ' hτ' => ?_⟩
      have e := fun (σ σ' : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) (hσ' : σ' ∈ Icc (0 : ℝ) 1) =>
        hd _ (affine_mem hab.le (hin σ hσ)) _ (affine_mem hab.le (hin σ' hσ')) (hnear σ hσ)
          (hnear σ' hσ')
      have e1 := e 0 1 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at e1
      rw [hu]
      dsimp only
      rw [e τ τ' hτ hτ', e1,
        show a + (s - d + τ * (s + d - (s - d))) * (b - a) -
          (a + (s - d + τ' * (s + d - (s - d))) * (b - a)) =
            (τ - τ') * (2 * (d * (b - a))) by ring,
        show a + (s - d) * (b - a) - (a + (s + d) * (b - a)) = -(2 * (d * (b - a))) by ring,
        abs_neg, abs_mul]
      ring
    have := hB.dist_le_interp hpart (hw.part hl hr) (fun τ hτ => hum (hin τ hτ))
      (fun τ hτ => hwm (hin τ hτ)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [show s - d + 1 / 2 * (s + d - (s - d)) = s by ring] at this
    linarith
  refine ⟨⟨by simp [hu], by simp [hu], fun σ hσ τ hτ => ?_⟩, ?_⟩
  · simp only [hu]
    rw [show c (a + σ * (b - a)) = w σ from heq hσ, show c (a + τ * (b - a)) = w τ from heq hτ]
    exact hw.dist_eq σ hσ τ hτ
  obtain ⟨δ, hδ, hd⟩ := h a ⟨le_rfl, hab.le⟩
  set d := min 1 (δ / (2 * (b - a))) with hddef
  have hd0 : 0 < d := lt_min one_pos (by positivity)
  have hdm : d ∈ Icc (0 : ℝ) 1 := ⟨hd0.le, min_le_left _ _⟩
  have hd3 : d * (b - a) < δ := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right (1 : ℝ) (δ / (2 * (b - a))))
    rw [← hddef] at this
    linarith
  have e := hd _ (affine_mem hab.le hdm) a ⟨le_rfl, hab.le⟩
    (by rwa [add_sub_cancel_left, abs_of_pos (by positivity)]) (by simpa using hδ)
  rw [show c (a + d * (b - a)) = w d from heq hdm, add_sub_cancel_left, dist_comm,
    hw.dist_left hdm, abs_of_pos (by positivity)] at e
  exact mul_left_cancel₀ hd0.ne' (by linarith)

/-- A segment, run on `[a, b]`, is a local geodesic. -/
theorem IsSegment.isGeoOn {p q : X} (h : IsSegment c p q) (hab : a < b) :
    IsGeoOn (fun t => c ((t - a) / (b - a))) a b := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hm : ∀ s ∈ Icc a b, (s - a) / (b - a) ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨div_nonneg (sub_nonneg.2 hs.1) hba.le, (div_le_one hba).2 (sub_le_sub_right hs.2 a)⟩
  refine ⟨dist p q / (b - a), div_nonneg dist_nonneg hba.le,
    fun t _ => ⟨1, one_pos, fun s hs s' hs' _ _ => ?_⟩⟩
  rw [h.dist_eq _ (hm s hs) _ (hm s' hs'), ← sub_div, sub_sub_sub_cancel_right, abs_div,
    abs_of_pos hba]
  ring

/-- A local geodesic has near each inner point a symmetric part in a given ball, a segment. -/
theorem IsGeoOn.isSegment_part {l u : ℝ} (h : IsGeoOn c a b) (hl : a ≤ l) (hu : u ≤ b)
    (hlu : l < u) (hB : IsHypBall x r) (hm : MapsTo c (Icc l u) (ball x r)) :
    IsSegment (fun τ => c (l + τ * (u - l))) (c l) (c u) :=
  let ⟨_, _, hc⟩ := h
  ((hc.mono (Icc_subset_Icc hl hu)).isSegment hlu hB hm).1

/-- Two local geodesics, at each time in one convex ball, have distance below its chord. -/
theorem IsGeoOn.dist_le_chord (h : IsGeoOn c a b) (h' : IsGeoOn c' a b) (hab : a < b)
    (hnear : ∀ t ∈ Ioo a b, ∃ x r, IsHypBall x r ∧ c t ∈ ball x r ∧ c' t ∈ ball x r) {t : ℝ}
    (ht : t ∈ Icc a b) :
    dist (c t) (c' t) ≤
      (b - t) / (b - a) * dist (c a) (c' a) + (t - a) / (b - a) * dist (c b) (c' b) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hτ : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 ht.1) hba.le, (div_le_one hba).2 (sub_le_sub_right ht.2 a)⟩
  have key := le_chord_of_midpoint
    (f := fun s => dist (c (a + s * (b - a))) (c' (a + s * (b - a)))) ?_ (fun s hs => ?_) hτ
  · simp only [div_mul_cancel₀ _ hba.ne', add_sub_cancel, zero_mul, add_zero, one_mul] at key
    rwa [show 1 - (t - a) / (b - a) = (b - t) / (b - a) by field_simp; ring] at key
  · exact continuous_dist.comp_continuousOn <|
      (h.continuousOn.comp (Continuous.continuousOn (by fun_prop))
        fun s hs => affine_mem hab.le hs).prodMk
      (h'.continuousOn.comp (Continuous.continuousOn (by fun_prop))
        fun s hs => affine_mem hab.le hs)
  set t₀ := a + s * (b - a) with ht₀
  have ht₀m : t₀ ∈ Ioo a b := ⟨lt_add_of_pos_right a (mul_pos hs.1 hba), by nlinarith [hs.2]⟩
  obtain ⟨x, r, hB, hc, hc'⟩ := hnear t₀ ht₀m
  have hnh : Icc a b ∈ nhds t₀ := Icc_mem_nhds ht₀m.1 ht₀m.2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hnh (Filter.inter_mem
    ((h.continuousOn.continuousAt hnh).preimage_mem_nhds (isOpen_ball.mem_nhds hc))
    ((h'.continuousOn.continuousAt hnh).preimage_mem_nhds (isOpen_ball.mem_nhds hc'))))
  have hsub : ∀ τ ∈ Icc (t₀ - ε / 2) (t₀ + ε / 2), τ ∈ ball t₀ ε := fun τ hτ => by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2]
  obtain ⟨hlu₀, -⟩ := hball (hsub (t₀ - ε / 2) ⟨le_rfl, by linarith⟩)
  obtain ⟨hlu₁, -⟩ := hball (hsub (t₀ + ε / 2) ⟨by linarith, le_rfl⟩)
  have hlu : t₀ - ε / 2 < t₀ + ε / 2 := by linarith
  have hm : MapsTo c (Icc (t₀ - ε / 2) (t₀ + ε / 2)) (ball x r) := fun τ hτ =>
    (hball (hsub τ hτ)).2.1
  have hm' : MapsTo c' (Icc (t₀ - ε / 2) (t₀ + ε / 2)) (ball x r) := fun τ hτ =>
    (hball (hsub τ hτ)).2.2
  have key := hB.dist_le_interp (h.isSegment_part hlu₀.1 hlu₁.2 hlu hB hm)
    (h'.isSegment_part hlu₀.1 hlu₁.2 hlu hB hm') (fun τ hτ => hm (affine_mem hlu.le hτ))
    (fun τ hτ => hm' (affine_mem hlu.le hτ)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [show t₀ - ε / 2 + 1 / 2 * (t₀ + ε / 2 - (t₀ - ε / 2)) = t₀ by ring] at key
  refine ⟨ε / 2 / (b - a), by positivity, ?_, ?_, ?_⟩
  · have : ε / 2 ≤ s * (b - a) := by linarith [hlu₀.1]
    exact ⟨sub_nonneg.2 ((div_le_iff₀ hba).2 this),
      by linarith [hs.2, div_pos (half_pos hε) hba]⟩
  · have : ε / 2 ≤ (1 - s) * (b - a) := by linarith [hlu₁.2]
    exact ⟨by linarith [hs.1, div_pos (half_pos hε) hba],
      by linarith [(div_le_iff₀ hba).2 this]⟩
  simp only [sub_mul, add_mul, div_mul_cancel₀ _ hba.ne', ← add_sub_assoc, ← add_assoc, ← ht₀]
  linarith

/-- Two close local geodesics are within the larger distance of their ends. -/
theorem IsGeoOn.dist_le_max (h : IsGeoOn c a b) (h' : IsGeoOn c' a b) (hab : a < b)
    (hnear : ∀ t ∈ Ioo a b, ∃ x r, IsHypBall x r ∧ c t ∈ ball x r ∧ c' t ∈ ball x r) {t : ℝ}
    (ht : t ∈ Icc a b) : dist (c t) (c' t) ≤ max (dist (c a) (c' a)) (dist (c b) (c' b)) := by
  refine (h.dist_le_chord h' hab hnear ht).trans ?_
  have hba : 0 < b - a := sub_pos.2 hab
  set A := dist (c a) (c' a)
  set B := dist (c b) (c' b)
  refine (add_le_add (mul_le_mul_of_nonneg_left (le_max_left A B)
    (div_nonneg (sub_nonneg.2 ht.2) hba.le)) (mul_le_mul_of_nonneg_left (le_max_right A B)
    (div_nonneg (sub_nonneg.2 ht.1) hba.le))).trans_eq ?_
  rw [← add_mul, ← add_div, show b - t + (t - a) = b - a by ring, div_self hba.ne', one_mul]

/-- Two local geodesics on overlapping intervals that agree on the overlap give one. -/
theorem IsGeoOn.glue {p q : ℝ} {γ δ : ℝ → X} (hap : a ≤ p) (hpq : p < q) (hqb : q ≤ b)
    (hγ : IsGeoOn γ a q) (hδ : IsGeoOn δ p b) (he : EqOn γ δ (Icc p q)) :
    IsGeoOn (fun t => if t ≤ q then γ t else δ t) a b := by
  obtain ⟨L, hL, hγ⟩ := hγ
  obtain ⟨L', hL', hδ⟩ := hδ
  set m := (p + q) / 2 with hm
  obtain ⟨ε, hε, hεd⟩ := hγ m ⟨by linarith, by linarith⟩
  obtain ⟨ε', hε', hεd'⟩ := hδ m ⟨by linarith, by linarith⟩
  have hLL : L = L' := by
    set η := min (min ε ε') (q - p) / 4 with hη
    have h0 : 0 < η := div_pos (lt_min (lt_min hε hε') (sub_pos.2 hpq)) (by norm_num)
    have h1 : min (min ε ε') (q - p) ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : min (min ε ε') (q - p) ≤ ε' := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : min (min ε ε') (q - p) ≤ q - p := min_le_right _ _
    have e := hεd m ⟨by linarith, by linarith⟩ (m + η) ⟨by linarith, by linarith⟩
      (by simpa using hε) (by rw [add_sub_cancel_left, abs_of_pos h0]; linarith)
    have e' := hεd' m ⟨by linarith, by linarith⟩ (m + η) ⟨by linarith, by linarith⟩
      (by simpa using hε') (by rw [add_sub_cancel_left, abs_of_pos h0]; linarith)
    rw [he ⟨by linarith, by linarith⟩, he ⟨by linarith, by linarith⟩, e'] at e
    simpa [h0.ne'] using e.symm
  refine ⟨L, hL, fun t ht => ?_⟩
  rcases lt_or_ge t q with htq | htq
  · obtain ⟨d, hd, hdd⟩ := hγ t ⟨ht.1, htq.le⟩
    refine ⟨min d (q - t), lt_min hd (sub_pos.2 htq), fun s hs s' hs' h1 h2 => ?_⟩
    have hsq : s ≤ q := by linarith [(abs_lt.1 (h1.trans_le (min_le_right _ _))).2]
    have hsq' : s' ≤ q := by linarith [(abs_lt.1 (h2.trans_le (min_le_right _ _))).2]
    simp only [if_pos hsq, if_pos hsq']
    exact hdd s ⟨hs.1, hsq⟩ s' ⟨hs'.1, hsq'⟩ (h1.trans_le (min_le_left _ _))
      (h2.trans_le (min_le_left _ _))
  · obtain ⟨d, hd, hdd⟩ := hδ t ⟨hpq.le.trans htq, ht.2⟩
    refine ⟨min d (t - p), lt_min hd (by linarith), fun s hs s' hs' h1 h2 => ?_⟩
    have hps : p ≤ s := by linarith [(abs_lt.1 (h1.trans_le (min_le_right _ _))).1]
    have hps' : p ≤ s' := by linarith [(abs_lt.1 (h2.trans_le (min_le_right _ _))).1]
    have e : ∀ σ, p ≤ σ → (if σ ≤ q then γ σ else δ σ) = δ σ := fun σ hσ => by
      split_ifs with h
      exacts [he ⟨hσ, h⟩, rfl]
    simp only [e s hps, e s' hps', hLL]
    exact hdd s ⟨hps, hs.2⟩ s' ⟨hps', hs'.2⟩ (h1.trans_le (min_le_left _ _))
      (h2.trans_le (min_le_left _ _))

/-- On `[a, b]` a third of the way, and the overlap: one step of the construction of geodesics. -/
theorem exists_near_step [CompleteSpace X] {ρ : ℝ} (hab : a < b)
    (hc : IsGeoOn c a b) (hρ : ∀ t ∈ Icc a b, IsHypBall (c t) ρ)
    (ih : ∀ l u, a ≤ l → l < u → u ≤ b → u - l ≤ 2 / 3 * (b - a) → ∀ x y,
      dist x (c l) < ρ / 4 → dist y (c u) < ρ / 4 → ∃ c', IsGeoOn c' l u ∧ c' l = x ∧ c' u = y ∧
        ∀ t ∈ Icc l u, dist (c' t) (c t) < ρ / 4)
    {x y : X} (hx : dist x (c a) < ρ / 4) (hy : dist y (c b) < ρ / 4) :
    ∃ c', IsGeoOn c' a b ∧ c' a = x ∧ c' b = y ∧ ∀ t ∈ Icc a b, dist (c' t) (c t) < ρ / 4 := by
  set p := a + (b - a) / 3 with hp
  set q := b - (b - a) / 3 with hq
  have hap : a < p := by linarith
  have hpq : p < q := by linarith
  have hqb : q < b := by linarith
  set M := max (dist x (c a)) (dist y (c b)) with hM
  have hMρ : M < ρ / 4 := max_lt hx hy
  have hρ0 : 0 < ρ := (hρ a ⟨le_rfl, hab.le⟩).pos
  have near : ∀ {l u : ℝ} {γ γ' : ℝ → X}, a ≤ l → u ≤ b →
      (∀ t ∈ Icc l u, dist (γ t) (c t) < ρ / 4) → (∀ t ∈ Icc l u, dist (γ' t) (c t) < ρ / 4) →
      ∀ t ∈ Ioo l u, ∃ x r, IsHypBall x r ∧ γ t ∈ ball x r ∧ γ' t ∈ ball x r :=
    fun hl hu h1 h2 t ht => ⟨c t, ρ, hρ t ⟨hl.trans ht.1.le, ht.2.le.trans hu⟩,
      mem_ball.2 (by linarith [h1 t (Ioo_subset_Icc_self ht)]),
      mem_ball.2 (by linarith [h2 t (Ioo_subset_Icc_self ht)])⟩
  have self : ∀ {l u : ℝ}, ∀ t ∈ Icc l u, dist (c t) (c t) < ρ / 4 := fun t _ => by
    rw [dist_self]; positivity
  have hγ : ∀ z : closedBall (c q) M, ∃ γ, IsGeoOn γ a q ∧ γ a = x ∧ γ q = z ∧
      (∀ t ∈ Icc a q, dist (γ t) (c t) < ρ / 4) ∧ dist (γ p) (c p) ≤ M := fun z => by
    obtain ⟨γ, g, g0, g1, gd⟩ := ih a q le_rfl (by linarith) hqb.le (by linarith) x z hx
      (z.2.trans_lt hMρ)
    refine ⟨γ, g, g0, g1, gd, (g.dist_le_max (hc.mono (Icc_subset_Icc le_rfl hqb.le)) (by linarith)
      (near le_rfl hqb.le gd self) ⟨hap.le, hpq.le⟩).trans (max_le ?_ ?_)⟩
    · rw [g0]; exact le_max_left _ _
    · rw [g1]; exact z.2
  choose γ hγg hγ0 hγ1 hγd hγp using hγ
  have hδ : ∀ z, ∃ δ, IsGeoOn δ p b ∧ δ p = γ z p ∧ δ b = y ∧
      (∀ t ∈ Icc p b, dist (δ t) (c t) < ρ / 4) ∧ dist (δ q) (c q) ≤ M := fun z => by
    obtain ⟨δ, g, g0, g1, gd⟩ := ih p b hap.le (by linarith) le_rfl (by linarith) (γ z p) y
      ((hγp z).trans_lt hMρ) hy
    refine ⟨δ, g, g0, g1, gd, (g.dist_le_max (hc.mono (Icc_subset_Icc hap.le le_rfl)) (by linarith)
      (near hap.le le_rfl gd self) ⟨hpq.le, hqb.le⟩).trans (max_le ?_ ?_)⟩
    · rw [g0]; exact hγp z
    · rw [g1]; exact le_max_right _ _
  choose δ hδg hδ0 hδ1 hδd hδq using hδ
  have : Nonempty (closedBall (c q) M) :=
    ⟨⟨c q, mem_closedBall_self (dist_nonneg.trans (le_max_left _ _))⟩⟩
  have : CompleteSpace (closedBall (c q) M) := isClosed_closedBall.completeSpace_coe
  let Φ : closedBall (c q) M → closedBall (c q) M := fun z => ⟨δ z q, hδq z⟩
  have hΦ : ContractingWith (1 / 4) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
    have h1 := (hγg z).dist_le_chord (hγg z') (by linarith)
      (near le_rfl hqb.le (hγd z) (hγd z')) (t := p) ⟨hap.le, hpq.le⟩
    have h2 := (hδg z).dist_le_chord (hδg z') (by linarith)
      (near hap.le le_rfl (hδd z) (hδd z')) (t := q) ⟨hpq.le, hqb.le⟩
    have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
    have e1 : (p - a) / (q - a) = 1 / 2 := by
      rw [hp, hq, div_eq_iff (by linarith)]; ring
    have e2 : (b - q) / (b - p) = 1 / 2 := by
      rw [hp, hq, div_eq_iff (by linarith)]; ring
    rw [hγ0, hγ0, hγ1, hγ1, dist_self, mul_zero, zero_add, e1] at h1
    rw [hδ0, hδ0, hδ1, hδ1, dist_self, mul_zero, add_zero, e2] at h2
    rw [Subtype.dist_eq, Subtype.dist_eq]
    push_cast
    linarith
  set z := ContractingWith.fixedPoint Φ hΦ
  have hz : δ z q = γ z q := by
    rw [hγ1]; exact congrArg Subtype.val hΦ.fixedPoint_isFixedPt
  have he : EqOn (γ z) (δ z) (Icc p q) := fun t ht => by
    refine dist_le_zero.1 (((hγg z).mono (Icc_subset_Icc hap.le le_rfl)).dist_le_max
      ((hδg z).mono (Icc_subset_Icc le_rfl hqb.le)) hpq ?_ ht |>.trans_eq ?_)
    · exact near hap.le hqb.le (fun s hs => hγd z s ⟨hap.le.trans hs.1, hs.2⟩)
        (fun s hs => hδd z s ⟨hs.1, hs.2.trans hqb.le⟩)
    · rw [hδ0, hz]; simp
  refine ⟨_, IsGeoOn.glue hap.le hpq hqb.le (hγg z) (hδg z) he, ?_, ?_, fun t ht => ?_⟩
  · simp [(hap.trans hpq).le, hγ0]
  · simp [hqb.not_ge, hδ1]
  · split_ifs with h
    exacts [hγd z t ⟨ht.1, h⟩, hδd z t ⟨hpq.le.trans (not_le.1 h).le, ht.2⟩]

/-- **Next to a local geodesic** there is one with any prescribed nearby ends. -/
theorem IsGeoOn.exists_near [CompleteSpace X] {ρ : ℝ} (hab : a < b)
    (hc : IsGeoOn c a b) (hρ : ∀ t ∈ Icc a b, IsHypBall (c t) ρ) {x y : X}
    (hx : dist x (c a) < ρ / 4) (hy : dist y (c b) < ρ / 4) :
    ∃ c', IsGeoOn c' a b ∧ c' a = x ∧ c' b = y ∧ ∀ t ∈ Icc a b, dist (c' t) (c t) < ρ / 4 := by
  have hρ0 : 0 < ρ := (hρ a ⟨le_rfl, hab.le⟩).pos
  obtain ⟨h, hh, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn) (ρ / 4) (by positivity)
  suffices key : ∀ n : ℕ, ∀ l u, a ≤ l → l < u → u ≤ b → u - l < h * (3 / 2) ^ n → ∀ x y,
      dist x (c l) < ρ / 4 → dist y (c u) < ρ / 4 → ∃ c', IsGeoOn c' l u ∧ c' l = x ∧ c' u = y ∧
        ∀ t ∈ Icc l u, dist (c' t) (c t) < ρ / 4 by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b - a) / h) (by norm_num : (1 : ℝ) < 3 / 2)
    refine key n a b le_rfl hab le_rfl ?_ x y hx hy
    rwa [div_lt_iff₀ hh, mul_comm] at hn
  intro n
  induction n with
  | zero =>
    intro l u hl hlu hu hlen x y hx hy
    rw [pow_zero, mul_one] at hlen
    have hB := hρ l ⟨hl, hlu.le.trans hu⟩
    have hm : MapsTo c (Icc l u) (ball (c l) ρ) := fun t ht => mem_ball.2 <|
      (hunif t ⟨hl.trans ht.1, ht.2.trans hu⟩ l ⟨hl, hlu.le.trans hu⟩
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]; linarith [ht.2])).trans
        (by linarith)
    have hu' : dist (c u) (c l) < ρ / 4 := hunif u ⟨hl.trans hlu.le, hu⟩ l ⟨hl, hlu.le.trans hu⟩
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hlu.le)]; linarith)
    obtain ⟨w, hw, hwm⟩ := hB.segment x (mem_ball.2 (by linarith)) y
      (mem_ball.2 (by linarith [dist_triangle y (c u) (c l)]))
    have hmem : ∀ t ∈ Icc l u, (t - l) / (u - l) ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨div_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 hlu.le),
        (div_le_one (sub_pos.2 hlu)).2 (sub_le_sub_right ht.2 l)⟩
    refine ⟨fun t => w ((t - l) / (u - l)), hw.isGeoOn hlu, by simp [hw.zero],
      by simp [(sub_pos.2 hlu).ne', hw.one], fun t ht => ?_⟩
    refine ((hw.isGeoOn hlu).dist_le_max (hc.mono (Icc_subset_Icc hl hu)) hlu
      (fun s hs => ⟨c l, ρ, hB, hwm (hmem s (Ioo_subset_Icc_self hs)),
        hm (Ioo_subset_Icc_self hs)⟩) ht).trans_lt (max_lt ?_ ?_)
    · simpa [hw.zero] using hx
    · simpa [(sub_pos.2 hlu).ne', hw.one] using hy
  | succ n ih =>
    intro l u hl hlu hu hlen x y hx hy
    refine exists_near_step hlu (hc.mono (Icc_subset_Icc hl hu))
      (fun t ht => hρ t ⟨hl.trans ht.1, ht.2.trans hu⟩) (fun l' u' hl' hlu' hu' hlen' =>
        ih l' u' (hl.trans hl') hlu' (hu'.trans hu) ?_) hx hy
    rw [pow_succ] at hlen
    linarith

end HypConvex
