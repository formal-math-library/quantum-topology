/-
Twist boxes about the arcs of the pages of an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Proofs.BoxFunction
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Thin

/-!
# Twist boxes about arcs of pages

The middle arc of every strip in a page of an open book has a twist box in any given neighbourhood.

## Main results

* `HalfTwist.exists_isTwistBox`: the box.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- A page turn carries a thin part of a strip into a given neighbourhood of its middle arc. -/
theorem exists_forall_pageTurn_mem {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
    (hturn : HeegaardFloer.IsContactDiagram.IsPageTurn L π fun t => (H t).toHomeomorph)
    {κ : Type*} {F : κ → ℝ × ℝ → M} {δ : ℝ} (h : IsStripSystem π T δ F) (i : κ) {W : Set M}
    (hW : IsOpen W) (hF : ∀ s ∈ Icc (0 : ℝ) 1, F i (s, 0) ∈ W) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ θ ∈ Icc (-8 : ℝ) 8, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, |u| < r →
      (|θ| < r ∨ s < r ∨ 1 - r < s) → H θ (F i (s, u)) ∈ W := by
  let R : Set (ℝ × ℝ × ℝ) := Icc (-8) 8 ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)
  have hR : IsCompact R := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hG : ContinuousOn (fun q : ℝ × ℝ × ℝ => H q.1 (F i q.2)) R :=
    hH.continuous.comp_continuousOn (continuousOn_fst.prodMk
      ((h.continuousOn i).comp continuousOn_snd fun q hq => hq.2))
  have hC : IsCompact (R ∩ (fun q : ℝ × ℝ × ℝ => H q.1 (F i q.2)) ⁻¹' Wᶜ) :=
    hR.of_isClosed_subset (hG.preimage_isClosed_of_isClosed hR.isClosed hW.isClosed_compl)
      inter_subset_left
  have hend : ∀ s : ℝ, s = 0 ∨ s = 1 → F i (s, 0) ∈ ⋃ i, range (L i) := by
    rintro s (rfl | rfl)
    · obtain ⟨j, t, c, k, -, -, -, he⟩ := h.exists_end_zero i
      exact mem_iUnion.2 ⟨j, t, by rw [he 0 (by simp [h.pos.le]) 0 (by simp), ← T.core]; simp⟩
    · obtain ⟨j, t, c, k, -, -, -, he⟩ := h.exists_end_one i
      exact mem_iUnion.2 ⟨j, t, by rw [he 1 (by simp [h.pos.le]) 0 (by simp), ← T.core]; simp⟩
  -- the distance from the arc
  obtain ⟨r, hr, hrC⟩ := hC.exists_forall_le' (a := 0)
    (f := fun q : ℝ × ℝ × ℝ => max |q.2.2| (min |q.1| (min q.2.1 (1 - q.2.1))))
    (by fun_prop) fun q hq => by
    obtain ⟨⟨hq1, hq2, hq3⟩, hq4⟩ := hq
    by_contra! h0
    obtain ⟨h1, h2⟩ := max_le_iff.1 h0
    have h1 : q.2.2 = 0 := abs_nonpos_iff.1 h1
    have h3 : q.2 = (q.2.1, 0) := Prod.ext rfl h1
    refine hq4 ?_
    show H q.1 (F i q.2) ∈ W
    rw [h3]
    rcases min_le_iff.1 h2 with h2 | h2
    · rw [abs_nonpos_iff.1 h2]
      exact (hturn.2.1 _).symm ▸ hF _ hq2
    · have h4 : q.2.1 = 0 ∨ q.2.1 = 1 := by
        rcases min_le_iff.1 h2 with h2 | h2
        · exact Or.inl (le_antisymm h2 hq2.1)
        · exact Or.inr (le_antisymm hq2.2 (by linarith))
      exact (hturn.2.2.1 _ _ (hend _ h4)).symm ▸ hF _ hq2
  refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun θ hθ s hs u hu hc => ?_⟩
  by_contra hn
  have h1 := hrC (θ, s, u) ⟨⟨hθ, hs, abs_le.1 (hu.trans_le (min_le_right _ _)).le⟩, hn⟩
  refine h1.not_gt (max_lt (hu.trans_le (min_le_left _ _)) ?_)
  have h2 := min_le_left r 1
  rcases hc with hc | hc | hc
  · exact (min_le_left _ _).trans_lt (hc.trans_le h2)
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (hc.trans_le h2)
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)

/-- The map near `ζ = 1` on the line `ζ = 1`. -/
theorem endMap_one (a b k t : ℝ) : endMap a b k (t, 1) = (a + b / 16 * t, 0) := by
  have h2 : Complex.arg (1 + 1) = 0 := by
    rw [one_add_one_eq_two]
    exact Complex.arg_ofReal_of_nonneg (x := 2) (by norm_num)
  refine Prod.ext ?_ (by simp [endMap])
  simp [endMap, h2]
  ring

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **Twist boxes about the arcs of a page.** -/
theorem exists_isTwistBox {o : Manifold.Orientation (𝓡 3) M}
    (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π) (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {κ : Type*} {F : κ → ℝ × ℝ → M} {δ : ℝ} (h : IsStripSystem π T δ F) (i : κ) {W : Set M}
    (hW : IsOpen W) (hF : ∀ s ∈ Icc (0 : ℝ) 1, F i (s, 0) ∈ W) :
    ∃ (s : M → ℂ) (Φ : ℝ × ℂ → M) (ε : ℝ) (j₁ j₀ : Fin n) (t₁ t₀ c₁ c₀ : ℝ),
      IsBookFunction L π s ∧ IsTwistBox o s Φ ε ∧ Φ '' box ε ⊆ W ∧ 0 < c₁ ∧ 0 < c₀ ∧
      F i (1, 0) = L j₁ t₁ ∧ F i (0, 0) = L j₀ t₀ ∧
      (∀ t, |t| < ε → Φ (t, 1) = L j₁ (t₁ + c₁ * t)) ∧
      ∀ t, |t| < ε → Φ (t, -1) = L j₀ (t₀ + c₀ * t) := by
  obtain ⟨H, hH, hadd, hturn, htube⟩ := exists_pageTurn hB.1 hπ
  have hsm := fun x hx => (hB.1 x hx).1
  obtain ⟨r, hr, hr1, hW'⟩ := exists_forall_pageTurn_mem hH hturn h i hW hF
  -- a thin strip with short ends
  have hη : 0 < min (1 / 65) (r / 1300) := lt_min (by norm_num) (by positivity)
  have hη1 := min_le_left (1 / 65) (r / 1300)
  have hη2 := min_le_right (1 / 65) (r / 1300)
  have hδ1 := min_le_right δ (r / 2)
  obtain ⟨Φ, j₁, j₀, t₁, t₀, c₁, c₀, k₁, k₀, hc₁, hc₀, hk₁, hk₀, he₁, he₀, hloc, hinj, hor, hoff,
    h₁, h₀, hz⟩ := exists_chart hT hsm hH hadd hturn htube
      (h.thin i (lt_min h.pos (half_pos hr)) (min_le_left δ (r / 2)) (half_pos hr) (by linarith))
      () hη (hη1.trans (by norm_num))
  obtain ⟨s, hs, hsE⟩ := exists_function_of_chart hsm (fun x hx => (hB.1 x hx).2.1) hπ hk₁ hk₀ hloc
    hinj hoff (fun p hp hp1 => h₁ p hp (by linarith)) fun p hp hp1 => h₀ p hp (by linarith)
  have hε : 0 < min 1 (r / 2) := lt_min one_pos (half_pos hr)
  have hε1 := min_le_left 1 (r / 2)
  have hε2 := min_le_right 1 (r / 2)
  have hbox : box (min 1 (r / 2)) ⊆ closedBox := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, Metric.ball_subset_closedBall hp.2⟩
  have hbox' := hbox.trans closedBox_subset_largeBox
  have hline : ∀ t : ℝ, |t| < min 1 (r / 2) → ∀ ζ : ℂ, ‖ζ‖ = 1 → ((t, ζ) : ℝ × ℂ) ∈ largeBox :=
    fun t ht ζ hζ => hbox' ⟨abs_lt.1 ht, mem_ball_zero_iff.2 (by rw [hζ]; norm_num)⟩
  have hq := quarter_le_re_ratio (ζ := 1) (by norm_num)
  refine ⟨s, Φ, min 1 (r / 2), j₁, j₀, t₁, t₀, c₁ / 16, c₀ / 16, hs,
    ⟨hε, fun p hp => hloc p (hbox' hp), hinj.mono hbox', fun p hp => hor p (hbox' hp),
      fun p hp => hsE p (hbox hp)⟩, ?_, by positivity, by positivity, ?_, ?_, fun t ht => ?_,
    fun t ht => ?_⟩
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

end FurtherProofs.ContactClass.HalfTwist
