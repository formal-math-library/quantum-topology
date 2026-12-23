import Canon.Bridge.Proofs.Manifold.LocalDegree
import Mathlib.Topology.Instances.Irrational

/-!
# Local degree one

The proofs say that a map `g` of `ℝⁿ` to itself preserves orientation at a point `p` when on every
small sphere around `p` the map `u ↦ g (p + r u) - g p` can be deformed to the inclusion of the
sphere through maps without zeros.  The official notion asks for such a deformation on a whole
punctured ball.  The two agree for maps that are continuous near `p`, and the official notion holds
for no other map.

## Main results

* `Published2.Links.LocalDegree.isOrientationPreservingAt_iff`: the official notion is the notion of
  the proofs together with continuity near the point.
* `Published2.Links.LocalDegree.isOrientationPreservingAt_iff_of_continuousAt`: the two notions
  agree for maps that are continuous near the point.
* `Published2.Links.LocalDegree.exists_preservingAt_not_preservingAt`: they differ for some map that
  is not continuous.
-/

open Filter Metric Topology

namespace Published2.Links.LocalDegree

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {p : EuclideanSpace ℝ (Fin n)}

/-- A map of `ℝⁿ` to itself preserves orientation at `p` in the official sense exactly when it is
continuous near `p` and preserves orientation at `p` in the sense of the proofs. -/
theorem isOrientationPreservingAt_iff :
    IsOrientationPreservingAt g p ↔
      (∀ᶠ y in 𝓝 p, ContinuousAt g y) ∧ Canon.IsOrientationPreservingAt g p :=
  ⟨fun h => ⟨h.eventually_continuousAt, Bridge.otherPreservingAt_of_preservingAt h⟩,
    fun h => Bridge.preservingAt_of_otherPreservingAt h.1 h.2⟩

/-- For a map of `ℝⁿ` to itself that is continuous near `p`, for instance a homeomorphism, the
notion of the proofs and the official one agree at `p`. -/
theorem isOrientationPreservingAt_iff_of_continuousAt (hg : ∀ᶠ y in 𝓝 p, ContinuousAt g y) :
    Canon.IsOrientationPreservingAt g p ↔ IsOrientationPreservingAt g p := by
  rw [isOrientationPreservingAt_iff, and_iff_right hg]

/-- In every positive dimension the two notions differ for some map that is not continuous: the map
which fixes the vectors of rational length and doubles all others has local degree one at the
origin in the sense of the proofs only. -/
theorem exists_preservingAt_not_preservingAt (n : ℕ) [NeZero n] :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Canon.IsOrientationPreservingAt g 0 ∧ ¬ IsOrientationPreservingAt g 0 := by
  classical
  let c : ℝ → ℝ := fun r => if Irrational r then 2 else 1
  have hc : ∀ r, 0 < c r := fun r => by simp only [c]; split_ifs <;> norm_num
  refine ⟨fun y => c ‖y‖ • y, ?_, fun h => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0 < r := hr
    have hn : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := fun u => by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one]
    refine ⟨⟨fun u => ⟨(c r * r) • (u : EuclideanSpace ℝ (Fin n)),
      smul_ne_zero (mul_pos (hc r) hr).ne' (ne_of_mem_sphere u.2 one_ne_zero)⟩, by fun_prop⟩,
      fun u => ?_, NonvanishingHomotopy.homotopic_of_segment fun t ht u => ?_⟩
    · simp [hn, smul_smul]
    · change (1 - t) • (c r * r) • (u : EuclideanSpace ℝ (Fin n)) +
        t • (u : EuclideanSpace ℝ (Fin n)) ≠ 0
      rw [smul_smul, ← add_smul]
      refine smul_ne_zero ?_ (ne_of_mem_sphere u.2 one_ne_zero)
      rcases ht.1.eq_or_lt with h0 | h0
      · simp [← h0, hr.ne', (hc r).ne']
      · exact (add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.2 ht.2) (mul_pos (hc r) hr).le) h0).ne'
  · obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.1 h.eventually_continuousAt
    obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn hδ
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    have hval : ∀ s : ℝ, 0 < s → ‖c ‖s • e‖ • s • e‖ - 2 * s = (c s - 2) * s := fun s hs => by
      rw [norm_smul, norm_smul, he, mul_one, Real.norm_of_nonneg hs.le,
        Real.norm_of_nonneg (hc s).le, sub_mul]
    have hline : ContinuousAt (fun s : ℝ => ‖c ‖s • e‖ • s • e‖ - 2 * s) (q : ℝ) := by
      refine (ContinuousAt.norm (ContinuousAt.comp
        (g := fun y : EuclideanSpace ℝ (Fin n) => c ‖y‖ • y) (f := fun s : ℝ => s • e)
        (hδball ?_) (by fun_prop))).sub (by fun_prop)
      rw [dist_zero_right, norm_smul, he, mul_one, Real.norm_of_nonneg hq0.le]
      exact hqδ
    have hirr : ∃ᶠ s in 𝓝 (q : ℝ), Irrational s ∧ 0 < s :=
      (mem_closure_iff_frequently.1 (dense_irrational (q : ℝ))).and_eventually (lt_mem_nhds hq0)
    have hzero : (c q - 2) * q = 0 :=
      (hval q hq0).symm.trans (isClosed_singleton.mem_of_frequently_of_tendsto
        (hirr.mono fun s hs => (hval s hs.2).trans (by simp [c, hs.1])) hline)
    have h1 : c q = 1 := if_neg (Rat.not_irrational q)
    rw [h1] at hzero
    linarith

end Published2.Links.LocalDegree
