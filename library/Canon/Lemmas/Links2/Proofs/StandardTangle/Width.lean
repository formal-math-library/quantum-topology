/-
A rectangle is mapped injectively after it has been made narrow away from its ends.
-/
import Canon.Lemmas.Skein.Relative.IsoNarrow
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Narrow rectangles

A map of a rectangle that is injective on its core and its two ends, and injective near each of
their points, is injective on the rectangle after this has been made narrow away from its ends.

## Main result

* `Published2.Links.StandardTangle.exists_isTaper`
-/

open Set Skein
open scoped ContDiff Topology

namespace Published2.Links.StandardTangle

/-- A map of a rectangle that is injective on its core and its ends, and near their points, is
injective on a narrower rectangle with the same ends. -/
theorem exists_isTaper {Y : Type*} [TopologicalSpace Y] [T2Space Y] {F : ℝ × ℝ → Y}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ Icc (-1) 1)) {K : Set (ℝ × ℝ)}
    (hK : K = {q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 | q.2 = 0 ∨ q.1 = 0 ∨ q.1 = 1})
    (hinj : InjOn F K) (hloc : ∀ q ∈ K, ∃ u ∈ 𝓝[Icc 0 1 ×ˢ Icc (-1) 1] q, InjOn F u) :
    ∃ c w, IsTaper c w ∧ InjOn (fun q => F (q.1, w q.1 * q.2)) (Icc 0 1 ×ˢ Icc (-1) 1) := by
  set R : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1 with hR
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace R := isCompact_iff_compactSpace.1 hRc
  have hKR : K ⊆ R := fun q hq => by
    rw [hK] at hq
    exact hq.1
  have hKc : IsClosed K := by
    rw [hK]
    exact hRc.isClosed.inter ((isClosed_eq continuous_snd continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        (isClosed_eq continuous_fst continuous_const)))
  have hc : Continuous (R.domRestrict F) := continuousOn_iff_continuous_domRestrict.1 hF
  obtain ⟨U, hU, hsU, hUinj⟩ := InjOn.exists_isOpen_superset (f := R.domRestrict F)
    (s := Subtype.val ⁻¹' K) (fun x hx y hy h => Subtype.ext (hinj hx hy h))
    (hKc.preimage continuous_subtype_val).isCompact (fun x _ => hc.continuousAt) fun x hx => by
      obtain ⟨u, hu, hui⟩ := hloc x hx
      exact ⟨_, preimage_coe_mem_nhds_subtype.2 hu, fun y hy z hz h => Subtype.ext (hui hy hz h)⟩
  obtain ⟨δ, hδ, hδU⟩ := (hKc.preimage
    continuous_subtype_val).isCompact.exists_thickening_subset_open hU hsU
  obtain ⟨c, hc0, hc1, hcδ⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c < δ :=
    ⟨min (δ / 2) 1, by positivity, min_le_right _ _, by linarith [min_le_left (δ / 2) 1]⟩
  have hw : IsTaper c (taperFun c c) := isTaper_taperFun hc0 hc1
  have hmem {q : ℝ × ℝ} (hq : q ∈ R) : ∃ h : (q.1, taperFun c c q.1 * q.2) ∈ R, ⟨_, h⟩ ∈ U := by
    have ht : |taperFun c c q.1 * q.2| ≤ 1 := by
      rw [abs_mul, abs_of_pos (hw.width_pos _ hq.1)]
      exact mul_le_one₀ (hw.width_le_one _ hq.1) (abs_nonneg _) (abs_le.2 hq.2)
    have key {x : ℝ × ℝ} (hx : x ∈ K) (hd : dist (q.1, taperFun c c q.1 * q.2) x < δ) :
        ∃ h : (q.1, taperFun c c q.1 * q.2) ∈ R, ⟨_, h⟩ ∈ U :=
      ⟨⟨hq.1, abs_le.1 ht⟩, hδU (Metric.mem_thickening_iff.2 ⟨⟨x, hKR hx⟩, hx, hd⟩)⟩
    rw [hK] at key
    by_cases h0 : q.1 ≤ c
    · refine key (x := (0, taperFun c c q.1 * q.2)) ⟨⟨by simp, abs_le.1 ht⟩, .inr (.inl rfl)⟩ ?_
      simpa [Prod.dist_eq, hδ, abs_of_nonneg hq.1.1] using h0.trans_lt hcδ
    by_cases h1 : 1 - c ≤ q.1
    · refine key (x := (1, taperFun c c q.1 * q.2)) ⟨⟨by simp, abs_le.1 ht⟩, .inr (.inr rfl)⟩ ?_
      have h2 : |q.1 - 1| < δ := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hq.1.2])]
        linarith
      simpa [Prod.dist_eq, hδ, Real.dist_eq] using h2
    · refine key (x := (q.1, 0)) ⟨⟨hq.1, by simp⟩, .inl rfl⟩ ?_
      have h2 : |c * q.2| < δ := by
        rw [abs_mul, abs_of_pos hc0]
        exact (mul_le_of_le_one_right hc0.le (abs_le.2 hq.2)).trans_lt hcδ
      simpa [Prod.dist_eq, hδ, taperFun_eq hc0 (not_le.1 h0).le (not_le.1 h1).le] using h2
  refine ⟨c, _, hw, fun q hq q' hq' h => ?_⟩
  obtain ⟨h1, h2⟩ := hmem hq
  obtain ⟨h1', h2'⟩ := hmem hq'
  obtain ⟨h3, h4⟩ := Prod.mk.injEq .. ▸ congrArg Subtype.val (hUinj h2 h2' h)
  rw [h3] at h4
  exact Prod.ext h3 (mul_left_cancel₀ (hw.width_pos _ hq'.1).ne' h4)

end Published2.Links.StandardTangle
