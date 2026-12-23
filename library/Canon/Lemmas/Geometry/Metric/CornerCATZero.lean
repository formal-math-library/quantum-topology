/-
Geodesic spaces in which two sides with a common corner are no thicker than in the plane.
-/
import Canon.Geometry.Metric.CATZero
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith

/-!
# CAT(0) from the comparison inequality at the corners

Any two points on a geodesic triangle lie on one side or on two sides with a common corner, so
a geodesic metric space in which two geodesics with a common start are no further apart than
two segments in the plane with the same ends is CAT(0).

## Main results

* `EMetric.isCATZero_of_corner`: the inequality at the corners gives CAT(0).
-/

open Set

namespace EMetric

variable {X : Type*} [MetricSpace X]

/-- The distances along a geodesic of a metric space. -/
theorem IsGeodesic.dist_eq {γ : ℝ → X} {L : ℝ} {x y : X} (h : IsGeodesic γ L x y) {s t : ℝ}
    (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) : dist (γ s) (γ t) = |s - t| := by
  have := h.2.2.2 s hs t ht
  rwa [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (abs_nonneg _)] at this

/-- The distances of a point of a geodesic from its two ends. -/
theorem IsGeodesic.dist_ends {γ : ℝ → X} {L : ℝ} {x y : X} (h : IsGeodesic γ L x y) {s : ℝ}
    (hs : s ∈ Icc 0 L) : dist x (γ s) = s ∧ dist (γ s) y = L - s ∧ dist x y = L := by
  have h0 : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.2 h.1
  have hL : L ∈ Icc 0 L := right_mem_Icc.2 h.1
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.2.1, h.dist_eq h0 hs, zero_sub, abs_neg, abs_of_nonneg hs.1]
  · rw [← h.2.2.1, h.dist_eq hs hL, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
  · conv_lhs => rw [← h.2.1, ← h.2.2.1]
    rw [h.dist_eq h0 hL, zero_sub, abs_neg, abs_of_nonneg h.1]

/-- **A geodesic metric space with the comparison inequality at the corners is CAT(0).** -/
theorem isCATZero_of_corner
    (hgeo : ∀ x y : X, ∃ (γ : ℝ → X) (L : ℝ), IsGeodesic γ L x y)
    (hcorner : ∀ {α β : ℝ → X} {b c : ℝ} {x y z : X}, IsGeodesic α c x y → IsGeodesic β b x z →
      ∀ {x' y' z' : EuclideanSpace ℝ (Fin 2)},
        dist x' y' = c → dist x' z' = b → dist y' z' = dist y z →
        ∀ {s t : ℝ}, s ∈ Icc 0 c → t ∈ Icc 0 b →
          dist (α s) (β t) ≤ dist (AffineMap.lineMap (k := ℝ) x' y' (s / c))
            (AffineMap.lineMap (k := ℝ) x' z' (t / b))) :
    IsCATZero X := by
  refine ⟨fun x y h => edist_eq_zero.1 h, hgeo, ?_⟩
  intro a γ L b hγ hb
  have hlen : ∀ k, dist (a k) (a (k + 1)) = L k := fun k =>
    ((hγ k).dist_ends (left_mem_Icc.2 (hγ k).1)).2.2
  have hadj : ∀ k : Fin 3, ∀ s ∈ Icc 0 (L k), ∀ t ∈ Icc 0 (L (k + 1)),
      edist (γ k s) (γ (k + 1) t) ≤
        edist (AffineMap.lineMap (k := ℝ) (b k) (b (k + 1)) (s / L k))
          (AffineMap.lineMap (k := ℝ) (b (k + 1)) (b (k + 1 + 1)) (t / L (k + 1))) := by
    intro k s hs t ht
    have hrev : IsGeodesic (fun u => γ k (L k - u)) (L k) (a (k + 1)) (a k) := by
      refine ⟨(hγ k).1, by simp [(hγ k).2.2.1], by simp [(hγ k).2.1], fun u hu v hv => ?_⟩
      rw [(hγ k).2.2.2 _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _
        ⟨by linarith [hv.2], by linarith [hv.1]⟩]
      congr 1
      rw [show L k - u - (L k - v) = v - u by ring, abs_sub_comm]
    have h3 : k + 1 + 1 + 1 = k := by fin_cases k <;> rfl
    have h := hcorner hrev (hγ (k + 1)) (x' := b (k + 1)) (y' := b k)
      (z' := b (k + 1 + 1)) (by rw [dist_comm, hb]) (hb (k + 1))
      (by
        have e1 := hb (k + 1 + 1)
        have e2 := hlen (k + 1 + 1)
        rw [h3] at e1 e2
        rw [dist_comm, e1, dist_comm (a k), e2])
      (s := L k - s) (t := t) ⟨by linarith [hs.2], by linarith [hs.1]⟩ ht
    simp only [sub_sub_cancel] at h
    rw [edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
    rcases eq_or_lt_of_le (hγ k).1 with hL | hL
    · have hbk : b k = b (k + 1) := dist_eq_zero.1 (by rw [hb, ← hL])
      simp [hbk]
    · rw [sub_div, div_self hL.ne', AffineMap.lineMap_apply_one_sub]
  intro i j s hs t ht
  rcases (by fin_cases i <;> fin_cases j <;> decide : j = i ∨ j = i + 1 ∨ i = j + 1) with h | h | h
  · obtain rfl := h.symm
    rw [edist_dist, edist_dist, (hγ i).dist_eq hs ht, dist_lineMap_lineMap, hb, Real.dist_eq]
    rcases eq_or_lt_of_le (hγ i).1 with hL | hL
    · obtain rfl : s = 0 := le_antisymm (hL ▸ hs.2) hs.1
      obtain rfl : t = 0 := le_antisymm (hL ▸ ht.2) ht.1
      simp
    · rw [← sub_div, abs_div, abs_of_pos hL, div_mul_cancel₀ _ hL.ne']
  · subst h
    exact hadj i s hs t ht
  · subst h
    rw [edist_comm, edist_comm (AffineMap.lineMap (k := ℝ) (b (j + 1)) _ _)]
    exact hadj j t ht s hs

end EMetric
