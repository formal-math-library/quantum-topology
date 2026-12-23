/-
Charts of the ball over two half-spaces.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Collar
import Canon.Lemmas.Lasagna.Twist.Base.SplitCentre

/-!
# Charts over two half-spaces

The plane `x₀ = 0` of space and the hyperplane `x₀ = 0` of `ℝ⁴` have two sides.  Two embeddings of
space times an interval in the ball, each over one side and into that side, make a chart of the
ball over compact sets off the plane.

## Main definition and result

* `FurtherTheory.TreeChart.side`: the side of a point of space.
* `FurtherTheory.TreeChart.isCollarChart_of_sides`: the chart made of two.
-/

open Set Function Filter Metric Knot Lasagna
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.TreeChart

/-- The side of the plane `x₀ = 0` on which a point of space lies. -/
def side (x : R3) : Bool := decide (0 < x 0)

theorem side_of_neg {x : R3} (h : x 0 < 0) : side x = false := decide_eq_false (not_lt.2 h.le)

theorem side_of_pos {x : R3} (h : 0 < x 0) : side x = true := decide_eq_true h

theorem eventually_side {x : R3} (h : x 0 ≠ 0) : ∀ᶠ y in 𝓝 x, side y = side x := by
  have hc : Continuous fun y : R3 => y 0 := by fun_prop
  rcases h.lt_or_gt with h | h
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
    rw [side_of_neg hy, side_of_neg h]
  · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
    rw [side_of_pos hy, side_of_pos h]

/-- The image of a point in the hemisphere of its side. -/
theorem inSplitHemisphere_stereoInv {x : R3} (h : x 0 ≠ 0) :
    InSplitHemisphere (side x) (stereoInv x) := by
  have hp : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have e : (stereoInv x : R4) 0 = 2 * x 0 / (‖x‖ ^ 2 + 1) := by simp [stereoInv_apply]
  rw [InSplitHemisphere, splitCentre, EuclideanSpace.inner_single_left, e]
  rcases h.lt_or_gt with h | h
  · rw [side_of_neg h]
    have : 2 * x 0 / (‖x‖ ^ 2 + 1) < 0 := div_neg_of_neg_of_pos (by linarith) hp
    simp
    linarith
  · rw [side_of_pos h]
    have : 0 < 2 * x 0 / (‖x‖ ^ 2 + 1) := by positivity
    simp
    linarith

/-- **Charts over the two sides make a chart.** -/
theorem isCollarChart_of_sides {Q : Set R3} (hQ : IsCompact Q) (hQ0 : ∀ x ∈ Q, x 0 ≠ 0)
    {Φ : Bool → R3 × ℝ → R4} (hΦ : ∀ b, ContDiff ℝ ∞ (Φ b))
    (hinj : ∀ b, InjOn (Φ b) (univ ×ˢ Icc 0 1))
    (hbij : ∀ b q, q.2 ∈ Icc (0 : ℝ) 1 → Bijective (fderiv ℝ (Φ b) q))
    (htop : ∀ b x, Φ b (x, 1) = stereoInv x)
    (hlt : ∀ b x, ∀ t ∈ Ico (0 : ℝ) 1, ‖Φ b (x, t)‖ < 1)
    (hside : ∀ q : R3 × ℝ, q.1 0 ≠ 0 → q.2 ∈ Icc (0 : ℝ) 1 →
      InSplitHemisphere (side q.1) (Φ (side q.1) q)) :
    IsCollarChart Q {q | q.1 0 ≠ 0} fun q => Φ (side q.1) q := by
  have hev : ∀ q : R3 × ℝ, q.1 0 ≠ 0 → (fun q => Φ (side q.1) q) =ᶠ[𝓝 q] Φ (side q.1) :=
    fun q hq => by
      filter_upwards [continuousAt_fst.eventually (eventually_side hq)] with y hy
      rw [hy]
  refine ⟨hQ, isOpen_ne_fun (by fun_prop) continuous_const, fun q hq => hQ0 _ hq.1,
    fun q hq => ((hΦ _).contDiffAt.congr_of_eventuallyEq (hev q hq)).contDiffWithinAt,
    fun q hq q' hq' h => ?_, fun q hq => ?_, fun x _ => ?_, fun x _ t ht => hlt _ _ _ ht⟩
  · have hs : side q.1 = side q'.1 := eq_of_inSplitHemisphere (hside _ (hQ0 _ hq.1) hq.2)
      (show InSplitHemisphere (side q'.1) (Φ (side q.1) q) from
        h ▸ hside _ (hQ0 _ hq'.1) hq'.2)
    refine hinj (side q.1) ⟨mem_univ _, hq.2⟩ ⟨mem_univ _, hq'.2⟩ (h.trans ?_)
    rw [hs]
  · rw [(hev q (hQ0 _ hq.1)).fderiv_eq]
    exact hbij _ _ hq.2
  · show ‖Φ _ (x, 1)‖ = 1
    rw [htop, norm_eq_of_mem_sphere]

end FurtherTheory.TreeChart

end
