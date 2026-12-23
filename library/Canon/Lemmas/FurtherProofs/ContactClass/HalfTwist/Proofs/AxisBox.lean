/-
Twist boxes in which the arc of a page is the real axis.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Axis
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Proofs.BoxExists

/-!
# The arc in its twist box

In the twist box about the middle arc of a strip, the arc and its straight continuation beyond the
binding are the real axis at the time `0`, and the arc is the part between `-1` and `1`.

## Main results

* `HalfTwist.exists_isTwistBox_of_arc`: the box.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **Twist boxes about the arcs of a page**, with the arc as the real axis. -/
theorem exists_isTwistBox_of_arc {o : Manifold.Orientation (𝓡 3) M}
    (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π) (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {κ : Type*} {F : κ → ℝ × ℝ → M} {δ : ℝ} (h : IsStripSystem π T δ F) (i : κ) {W : Set M}
    (hW : IsOpen W) (hF : ∀ s ∈ Icc (0 : ℝ) 1, F i (s, 0) ∈ W) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (s : M → ℂ) (Φ : ℝ × ℂ → M) (ε : ℝ) (j₁ j₀ : Fin n) (t₁ t₀ c₁ c₀ : ℝ),
      IsBookFunction L π s ∧ IsTwistBox o s Φ ε ∧ ε ≤ ε₀ ∧ Φ '' box ε ⊆ W ∧ 0 < c₁ ∧ 0 < c₀ ∧
      F i (1, 0) = L j₁ t₁ ∧ F i (0, 0) = L j₀ t₀ ∧
      (∀ t, |t| < ε → Φ (t, 1) = L j₁ (t₁ + c₁ * t)) ∧
      (∀ t, |t| < ε → Φ (t, -1) = L j₀ (t₀ + c₀ * t)) ∧
      (∀ p ∈ box ε, Φ p ∈ longArc T (fun u => F i (u, 0)) j₁ j₀ t₁ t₀ ↔ p.1 = 0 ∧ p.2.im = 0) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (-1 : ℝ) 1, Φ (0, (x : ℂ)) = F i (u, 0) := by
  by_contra hG
  obtain ⟨H, hH, hadd, hturn, htube⟩ := exists_pageTurn hB.1 hπ
  have hsm := fun x hx => (hB.1 x hx).1
  obtain ⟨r, hr, hr1, hW'⟩ := exists_forall_pageTurn_mem hH hturn h i hW hF
  -- a thin strip with short ends
  have hη : 0 < min (1 / 65) (r / 1300) := lt_min (by norm_num) (by positivity)
  have hη1 := min_le_left (1 / 65) (r / 1300)
  have hη2 := min_le_right (1 / 65) (r / 1300)
  have hδ1 := min_le_right δ (r / 2)
  have hthin := h.thin i (lt_min h.pos (half_pos hr)) (min_le_left δ (r / 2)) (half_pos hr)
    ((div_le_one₀ zero_lt_two).2 (hr1.trans one_le_two))
  obtain ⟨Φ, j₁, j₀, t₁, t₀, c₁, c₀, k₁, k₀, hc₁, hc₀, hk₁, hk₀, he₁, he₀, hloc, hinj, hor, hoff,
    h₁, h₀, hz, hend, hx, hu⟩ := exists_chart_axis hT hsm hH hadd hturn htube hthin () hη
      (hη1.trans (by norm_num))
  obtain ⟨s, hs, hsE⟩ := exists_function_of_chart hsm (fun x hx => (hB.1 x hx).2.1) hπ hk₁ hk₀ hloc
    hinj hoff (fun p hp hp1 => h₁ p hp (by linarith)) fun p hp hp1 => h₀ p hp (by linarith)
  have hε : 0 < min ε₀ (min 1 (r / 2)) := lt_min hε₀ (lt_min one_pos (half_pos hr))
  have hε0 := min_le_right ε₀ (min 1 (r / 2))
  have hε1 := hε0.trans (min_le_left 1 (r / 2))
  have hε2 := hε0.trans (min_le_right 1 (r / 2))
  have hbox : box (min ε₀ (min 1 (r / 2))) ⊆ closedBox := fun p hp =>
    ⟨⟨(neg_le_neg hε1).trans hp.1.1.le, hp.1.2.le.trans hε1⟩, Metric.ball_subset_closedBall hp.2⟩
  have hbox' := hbox.trans closedBox_subset_largeBox
  have hline : ∀ t : ℝ, |t| < min ε₀ (min 1 (r / 2)) → ∀ ζ : ℂ, ‖ζ‖ = 1 →
      ((t, ζ) : ℝ × ℂ) ∈ largeBox :=
    fun t ht ζ hζ => hbox' ⟨abs_lt.1 ht, mem_ball_zero_iff.2 (by rw [hζ]; norm_num)⟩
  have hq := quarter_le_re_ratio (ζ := 1) (by norm_num)
  have hone : Φ (0, ((1 : ℝ) : ℂ)) = F i (1, 0) := by
    rw [Complex.ofReal_one, h₁ _ (hline 0 (by simpa using hε) 1 (by simp)) (by linarith),
      endMap_one, T.core]
    simpa using he₁.symm
  have hmone : Φ (0, ((-1 : ℝ) : ℂ)) = F i (0, 0) := by
    rw [Complex.ofReal_neg, Complex.ofReal_one,
      h₀ _ (hline 0 (by simpa using hε) (-1) (by simp)) (by
      rw [ratio_neg, Complex.neg_re]
      linarith), neg_neg, endMap_one, T.core]
    simpa using he₀.symm
  refine hG ⟨s, Φ, min ε₀ (min 1 (r / 2)), j₁, j₀, t₁, t₀, c₁ / 16, c₀ / 16, hs,
    ⟨hε, fun p hp => hloc p (hbox' hp), hinj.mono hbox', fun p hp => hor p (hbox' hp),
      fun p hp => hsE p (hbox hp)⟩, min_le_left _ _, ?_, by positivity, by positivity, ?_, ?_,
    fun t ht => ?_, fun t ht => ?_, fun p hp => ?_, fun u hu => ?_⟩
  · rintro x ⟨p, hp, rfl⟩
    obtain ⟨z, hz1, hz2, hz3⟩ := hz p (hbox' hp)
    have ht := abs_lt.2 hp.1
    have h3 := Real.pi_lt_d2
    have h4 : |turn p.2| ≤ 2 * Real.pi := by
      rw [turn_eq]
      linarith [abs_add_le (1 + p.2).arg (1 - p.2).arg, Complex.abs_arg_le_pi (1 + p.2),
        Complex.abs_arg_le_pi (1 - p.2)]
    have h5 := abs_add_le p.1 (turn p.2)
    rw [hz2]
    refine hW' _ (abs_le.1 (by linarith)) _ hz1.1 _ ?_ ?_
    · have := abs_lt.2 hz1.2
      rw [abs_mul, abs_of_pos (half_pos hr)]
      nlinarith
    · rcases hz3 with hz3 | hz3 | hz3
      · have := abs_turn_le (hz3.trans_le (hη1.trans (by norm_num)))
          (mem_ball_zero_iff.1 (hbox' hp).2)
        exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  · simpa using he₁
  · simpa using he₀
  · rw [h₁ _ (hline t ht 1 (by simp)) (by linarith), endMap_one, T.core]
  · rw [h₀ _ (hline t ht (-1) (by simp)) (by
      rw [ratio_neg, Complex.neg_re]
      linarith), neg_neg, endMap_one, T.core]
  · have h6 := mem_longArc_iff hπ hthin () hη (hη1.trans (by norm_num)) hk₁ hk₀ hinj
      (fun p hp hp1 hp2 => (hoff p hp hp1 hp2).2) h₁ h₀ hend hx hu (hbox' hp)
    simpa using h6
  · rcases hu.1.eq_or_lt with rfl | h1
    · exact ⟨-1, by norm_num, hmone⟩
    · rcases hu.2.eq_or_lt with rfl | h2
      · exact ⟨1, by norm_num, hone⟩
      · obtain ⟨x, hx1, hx2⟩ := hx u ⟨h1, h2⟩
        exact ⟨x, Ioo_subset_Icc_self hx1, by simpa using hx2⟩

end FurtherProofs.ContactClass.HalfTwist
