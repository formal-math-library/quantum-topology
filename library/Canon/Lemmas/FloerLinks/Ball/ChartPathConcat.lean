/-
Paths of charts of the boundary of a linked ball run one after the other.
-/
import Canon.FoamCategories.Ball.Linked

/-!
# The concatenation of two paths of charts

Paths of charts rest near both ends, so two of them, each at double speed, make up a smooth path.
-/

open FoamCat
open scoped Manifold ContDiff Topology

namespace FloerLinks.Ball

variable {X : BallLink} {c c' c'' : LinkChart X}

/-- The first of two paths of charts, then the second, each at double speed. -/
theorem exists_isChartPath_concat {q q' : ℝ → X.space}
    {χ χ' : ℝ → EuclideanSpace ℝ (Fin 3) → X.space}
    (h : BallLink.IsChartPath c c' q χ) (h' : BallLink.IsChartPath c' c'' q' χ') :
    ∃ r w, BallLink.IsChartPath c c'' r w ∧
      (∀ t ≤ 1 / 2, w t = χ (2 * t)) ∧ ∀ t, 1 / 2 ≤ t → w t = χ' (2 * t - 1) := by
  obtain ⟨hq, hχ, hchart, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩⟩ := h
  obtain ⟨hq', hχ', hchart', ⟨ε₀', hε₀', h0'⟩, ⟨ε₁', hε₁', h1'⟩⟩ := h'
  have hmid : ∀ t, 1 / 2 - ε₁ / 2 < t → t < 1 / 2 + ε₀' / 2 →
      (q (2 * t) = q' (2 * t - 1) ∧ χ (2 * t) = χ' (2 * t - 1)) := fun t ht ht' => by
    obtain ⟨a, b⟩ := h1 (2 * t) (by linarith)
    obtain ⟨a', b'⟩ := h0' (2 * t - 1) (by linarith)
    exact ⟨a.trans a'.symm, b.trans b'.symm⟩
  refine ⟨fun t => if t ≤ 1 / 2 then q (2 * t) else q' (2 * t - 1),
    fun t => if t ≤ 1 / 2 then χ (2 * t) else χ' (2 * t - 1),
    ⟨?_, ?_, fun t => ?_, ⟨min (ε₀ / 2) (1 / 2), by positivity, fun t ht => ?_⟩,
      ⟨min (ε₁' / 2) (1 / 2), by positivity, fun t ht => ?_⟩⟩, fun t ht => if_pos ht,
    fun t ht => ?_⟩
  · intro t
    rcases lt_or_ge t (1 / 2) with ht | ht
    · refine ((hq.comp
        (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 2 * t).contMDiff) t).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds ht] with s hs
      exact if_pos hs.le
    · refine ((hq'.comp
        (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1).contMDiff) t).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds (show 1 / 2 - ε₁ / 2 < t by linarith)] with s hs
      by_cases hs' : s ≤ 1 / 2
      · exact (if_pos hs').trans (hmid s hs (by linarith)).1
      · exact if_neg hs'
  · rintro ⟨t, x⟩
    rcases lt_or_ge t (1 / 2) with ht | ht
    · refine ((hχ.comp (((by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 2 * t).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd)) (t, x)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.tendsto (t, x) (eventually_lt_nhds ht)] with s hs
      exact congrFun (if_pos (le_of_lt hs)) s.2
    · refine ((hχ'.comp (((by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd)) (t, x)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.tendsto (t, x)
        (eventually_gt_nhds (show 1 / 2 - ε₁ / 2 < t by linarith))] with s hs
      by_cases hs' : s.1 ≤ 1 / 2
      · exact congrFun ((if_pos hs').trans (hmid s.1 hs (by linarith)).2) s.2
      · exact congrFun (if_neg hs') s.2
  · dsimp only
    split_ifs
    exacts [hchart _, hchart' _]
  · have h2 : t < ε₀ / 2 ∧ t < 1 / 2 := lt_min_iff.1 ht
    dsimp only
    rw [if_pos h2.2.le, if_pos h2.2.le]
    exact h0 _ (by linarith)
  · have h2 : 1 - t < ε₁' / 2 ∧ 1 - t < 1 / 2 := lt_min_iff.1 (by linarith)
    dsimp only
    rw [if_neg (by linarith), if_neg (by linarith)]
    exact h1' _ (by linarith)
  · rcases ht.eq_or_lt with h | h
    · exact (if_pos h.ge).trans (hmid t (by linarith) (by linarith)).2
    · exact if_neg (not_le.2 h)

end FloerLinks.Ball
