import Canon.Lemmas.FloerAnalysis.CPT.GradientBound
import Canon.Published2.MetricSpace.Corkscrew

/-!
# Inner discs and the corkscrew condition

In the proofs on the compactness of families of strips a part `S` of the plane has inner discs,
`FloerAnalysis.HasInnerDiscs`, when every small disc about a point of `S` contains a disc of half
the radius inside `S`.  For closed sets this is the interior corkscrew condition
`Published2.MetricSpace.IsCorkscrew` at the points of `S` with the constant `1 / 2` up to the scale
`1`.  The proofs use closed discs and the official notion open ones, so for sets which are not
closed the official notion is weaker: the open square of side `1` satisfies it and has no inner
discs.

## Main results

* `Published2.Links.InnerDiscs.hasInnerDiscs_iff`: the two conditions agree for closed sets.
* `Published2.Links.InnerDiscs.isCorkscrew_square`, `not_hasInnerDiscs_square`: they differ for the
  open square.
-/

open Metric Set FloerAnalysis Published2.MetricSpace

namespace Published2.Links.InnerDiscs

variable {S : Set (ℝ × ℝ)}

/-- A set with inner discs satisfies the interior corkscrew condition at its points. -/
theorem isCorkscrew_of_hasInnerDiscs (h : HasInnerDiscs S) : IsCorkscrew S S (1 / 2) 1 := by
  refine ⟨by norm_num, one_pos, fun x hx r hr hr1 => ?_⟩
  obtain ⟨p, hp⟩ := h x hx r hr hr1
  rw [one_div_mul_eq_div]
  refine ⟨p, subset_inter ?_ ?_⟩
  · rw [← interior_closedBall x hr.ne']
    exact interior_maximal (ball_subset_closedBall.trans (hp.trans inter_subset_right)) isOpen_ball
  · exact ball_subset_closedBall.trans (hp.trans inter_subset_left)

/-- A closed part of the plane has inner discs exactly when it satisfies the interior corkscrew
condition at its points with the constant `1 / 2` up to the scale `1`. -/
theorem hasInnerDiscs_iff (hS : IsClosed S) : HasInnerDiscs S ↔ IsCorkscrew S S (1 / 2) 1 := by
  refine ⟨isCorkscrew_of_hasInnerDiscs, fun h z hz r hr hr1 => ?_⟩
  obtain ⟨p, hp⟩ := h.2.2 z hz r hr hr1
  rw [one_div_mul_eq_div] at hp
  refine ⟨p, ?_⟩
  rw [← closure_ball p (half_pos hr).ne']
  exact closure_minimal (hp.trans fun y hy => ⟨hy.2, ball_subset_closedBall hy.1⟩)
    (hS.inter isClosed_closedBall)

/-- The open unit interval satisfies the interior corkscrew condition. -/
theorem isCorkscrew_interval : IsCorkscrew (Ioo (0 : ℝ) 1) (Ioo 0 1) (1 / 2) 1 := by
  refine ⟨by norm_num, one_pos, fun a ha r hr hr1 => ⟨max (r / 2) (min a (1 - r / 2)), ?_⟩⟩
  have h1 := le_max_left (r / 2) (min a (1 - r / 2))
  have h2 : max (r / 2) (min a (1 - r / 2)) ≤ 1 - r / 2 := max_le (by linarith) (min_le_right _ _)
  have h3 : a - r / 2 ≤ max (r / 2) (min a (1 - r / 2)) :=
    le_max_of_le_right (le_min (by linarith) (by linarith [ha.2]))
  have h4 : max (r / 2) (min a (1 - r / 2)) ≤ a + r / 2 :=
    max_le (by linarith [ha.1]) (min_le_of_left_le (by linarith))
  rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo]
  exact fun y hy => ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith [hy.1], by linarith [hy.2]⟩

/-- The open square of side `1` satisfies the interior corkscrew condition. -/
theorem isCorkscrew_square :
    IsCorkscrew (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (Ioo 0 1 ×ˢ Ioo 0 1) (1 / 2) 1 := by
  refine ⟨by norm_num, one_pos, fun x hx r hr hr1 => ?_⟩
  obtain ⟨c, hc⟩ := isCorkscrew_interval.2.2 x.1 hx.1 r hr hr1
  obtain ⟨d, hd⟩ := isCorkscrew_interval.2.2 x.2 hx.2 r hr hr1
  refine ⟨(c, d), ?_⟩
  rw [← ball_prod_same, ← Prod.mk.eta (p := x), ← ball_prod_same]
  exact fun y hy => ⟨⟨(hc hy.1).1, (hd hy.2).1⟩, (hc hy.1).2, (hd hy.2).2⟩

/-- The open square of side `1` has no inner discs. -/
theorem not_hasInnerDiscs_square : ¬ HasInnerDiscs (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  intro h
  obtain ⟨p, hp⟩ := h (1 / 2, 1 / 2) ⟨by norm_num, by norm_num⟩ 1 one_pos le_rfl
  have h0 := (hp (a := (p.1 - 1 / 2, p.2)) (by simp [Prod.dist_eq])).1.1.1
  have h1 := (hp (a := (p.1 + 1 / 2, p.2)) (by simp [Prod.dist_eq])).1.1.2
  simp only at h0 h1
  linarith

end Published2.Links.InnerDiscs
