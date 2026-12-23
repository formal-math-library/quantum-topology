/-
Neighbourhoods of the chords of a link.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.PlaneDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.UnitCovectors
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldFamily

/-!
# Neighbourhoods of chords

When no line of the Reeb flow meets the link more than twice, the chords are disjoint, and so are
small neighbourhoods of finitely many of them.  Whether a covector lies in such a neighbourhood is
read at its direction.

## Main results

* `KnotContact.HasSimpleLines.exists_disjoint_cthickening`: disjoint neighbourhoods.
* `KnotContact.IsFoldFamily.mem_region_of_unitCovector`: covectors near a degenerate chord are in
  the range of the coordinates near it.
-/

open Set Filter Topology Metric

noncomputable section

namespace KnotContact

open Compactness (relDist)

variable {K : SpaceKnot} {p : Space}

/-- Different chords are disjoint. -/
theorem HasSimpleLines.disjoint_segment (h : HasSimpleLines (unitConormal K ∪ unitFibre p)) :
    Pairwise fun c d : LinkChord K p => Disjoint c.segment d.segment := by
  intro c d hcd
  rw [Set.disjoint_left]
  rintro _ ⟨s, -, rfl⟩ ⟨t, -, ht⟩
  have h1 : d.start = reebFlow (s - t) c.start := by
    have h2 := congrArg (reebFlow (-t)) ht
    simp only [reebFlow, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at h2
    rw [sub_eq_add_neg]
    exact h2
  have h2 : reebFlow (s - t + d.length) c.start = reebFlow d.length d.start := by
    rw [h1]
    simp [reebFlow, add_assoc, ← add_smul]
  have h3 := h.eq_zero_or_eq c.length_pos c.start_mem c.finish_mem (h1 ▸ d.start_mem)
  have h4 := h.eq_zero_or_eq c.length_pos c.start_mem c.finish_mem (h2 ▸ d.finish_mem)
  have h5 := d.length_pos
  have h6 := c.length_pos
  have h7 : s - t = 0 := by
    rcases h3 with h3 | h3
    · exact h3
    · rcases h4 with h4 | h4 <;> linarith
  refine hcd (LinkChord.ext ?_ ?_)
  · rw [h1, h7]
    simp [reebFlow]
  · rcases h4 with h4 | h4 <;> linarith

/-- Finitely many chords have disjoint neighbourhoods. -/
theorem HasSimpleLines.exists_disjoint_cthickening
    (h : HasSimpleLines (unitConormal K ∪ unitFibre p)) [Finite (LinkChord K p)] :
    ∃ η > 0, Pairwise fun c d : LinkChord K p =>
      Disjoint (cthickening η c.segment) (cthickening η d.segment) := by
  have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ c d : LinkChord K p, c ≠ d →
      Disjoint (cthickening η c.segment) (cthickening η d.segment) := by
    refine eventually_all.2 fun c => eventually_all.2 fun d => ?_
    by_cases hcd : c = d
    · exact .of_forall fun _ h => absurd hcd h
    obtain ⟨δ, hδ, h3⟩ := (h.disjoint_segment hcd).exists_cthickenings c.isCompact_segment
      d.isCompact_segment.isClosed
    filter_upwards [Ioo_mem_nhdsGT hδ] with η hη _
    exact h3.mono (cthickening_mono hη.2.le _) (cthickening_mono hη.2.le _)
  exact (h1.and self_mem_nhdsWithin).exists.imp fun η hη => ⟨hη.2, hη.1⟩

/-- Covectors near multiples of those of a chord have directions near it. -/
theorem LinkChord.unitCovector_mem_cthickening (c : LinkChord K p) {y : Phase} {η : ℝ}
    (h : ∃ t ∈ Icc 0 c.length, ∃ s > 0, relDist y (scaleFibre s (reebFlow t c.start)) < η) :
    unitCovector y ∈ cthickening (2 * η) c.segment := by
  obtain ⟨t, ht, s, hs, h⟩ := h
  have h1 : ‖(reebFlow t c.start).2‖ = 1 := c.norm_start
  have h2 : (scaleFibre s (reebFlow t c.start)).2 ≠ 0 := by
    rw [← norm_ne_zero_iff, scaleFibre, norm_smul, h1, mul_one, norm_ne_zero_iff]
    exact hs.ne'
  have h3 := dist_unitCovector_le_relDist (x := y) h2
  have h4 : unitCovector (reebFlow t c.start) = reebFlow t c.start := by
    simp [unitCovector, h1]
  rw [unitCovector_scaleFibre hs, h4] at h3
  exact mem_cthickening_of_dist_le _ _ _ _ ⟨t, ht, rfl⟩ (h3.trans (by linarith))

namespace IsFoldFamily

variable {L : ℝ → Set Phase} {t₀ : ℝ} {c : LinkChord K p} {G : ℝ → LineFamily} {τ : ℝ → ℝ}
  {h : ℝ → ℝ → ℝ} {σ r ϱ ε δ : ℝ}

/-- Covectors with directions near the chord are in the range of the coordinates. -/
theorem mem_region_of_unitCovector (hG : IsFoldFamily L t₀ c.start c.length G τ h σ r ϱ ε δ) {a : ℝ}
    (ha : a ∈ Icc 0 δ) {y : Phase} (hy : y.2 ≠ 0)
    (h : unitCovector y ∈ cthickening (δ / 2) c.segment) : y ∈ (G a).region r c.length := by
  rw [c.isCompact_segment.cthickening_eq_biUnion_closedBall (half_pos hG.pos).le, mem_iUnion₂] at h
  obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := h
  have h1 : (G 0).point 0 z 1 = reebFlow z c.start := by
    rw [← hG.point_zero]
    simp [LineFamily.point, reebFlow]
  have h2 : relDist (unitCovector y) (reebFlow z c.start) ≤ δ := by
    have h3 : ‖(reebFlow z c.start).2‖ = 1 := c.norm_start
    rw [mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff] at h
    rw [relDist, h3, inv_one, one_mul]
    exact (add_le_add h.1 h.2).trans (add_halves δ).le
  obtain ⟨ζ, hζ, x, hx, s, hs, h3⟩ := hG.mem_region a ha z hz _ (h1 ▸ h2)
  have h4 := norm_pos_iff.2 hy
  refine ⟨ζ, hζ, x, hx, ‖y.2‖ * s, mul_pos h4 hs, ?_⟩
  calc y = scaleFibre ‖y.2‖ (unitCovector y) := by
        simp [unitCovector, scaleFibre, smul_smul, h4.ne']
    _ = _ := by simp [h3, LineFamily.point, scaleFibre, smul_smul]

end IsFoldFamily

end KnotContact

end
