/-
Every component of the binding meets an arc of a basis.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.PageCut
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.TubeTopology
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The ends of the arcs of a page

Arcs that cut a page into a disc have ends on every component of the binding, if there are any.

## Main results

* `FurtherProofs.ContactClass.exists_mem_range_of_isPageCut`: the ends.
-/

open Set Function Metric FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {ρ : M → ℂ} {κ : Type*} [Finite κ]
  [Nonempty κ] {δ : ℝ} {F : κ → ℝ × ℝ → M}

/-- **The ends of the arcs.**  If the middle lines of strips cut a page into a disc, then every
component of the binding meets every line of some strip at one of its ends. -/
theorem exists_mem_range_of_isPageCut (hF : IsStripSystem ρ T δ F) {Q : ℂ → M}
    {a : κ × Bool → ℝ → ℂ} (hQ : IsPageCut (⋃ i, range (L i)) ρ Q a fun i σ => F i ((σ + 1) / 2, 0))
    (j : Fin n) : ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1, F i (s, u) ∈ range (L j) := by
  have hdisj : ∀ {k l : Fin n} {x : M}, x ∈ range (L k) → x ∈ range (L l) → k = l := by
    rintro k l _ ⟨s, rfl⟩ ⟨t, h⟩
    rw [← T.core, ← T.core] at h
    exact (T.injective h).1.symm
  have hδ := hF.pos
  -- it is enough to find one point of a middle line
  suffices h : ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, F i (s, 0) ∈ range (L j) by
    obtain ⟨i, s, hs, hj⟩ := h
    have h01 : s = 0 ∨ s = 1 := by
      by_contra! h
      exact (hF.mem_page i (s, 0) ⟨⟨lt_of_le_of_ne hs.1 h.1.symm, lt_of_le_of_ne hs.2 h.2⟩,
        by norm_num⟩).2 (mem_iUnion.2 ⟨j, hj⟩)
    refine ⟨i, s, hs, fun u hu => ?_⟩
    rcases h01 with rfl | rfl
    · obtain ⟨k, t, c, m, -, -, -, he⟩ := hF.exists_end_zero i
      have h1 : ∀ u ∈ Icc (-1 : ℝ) 1, F i (0, u) ∈ range (L k) := fun u hu =>
        ⟨t - c * u, by rw [he 0 ⟨le_rfl, hδ.le⟩ u hu, ← T.core]; simp⟩
      exact hdisj (h1 0 (by norm_num)) hj ▸ h1 u hu
    · obtain ⟨k, t, c, m, -, -, -, he⟩ := hF.exists_end_one i
      have h1 : ∀ u ∈ Icc (-1 : ℝ) 1, F i (1, u) ∈ range (L k) := fun u hu =>
        ⟨t + c * u, by rw [he 1 ⟨by linarith, le_rfl⟩ u hu, ← T.core]; simp⟩
      exact hdisj (h1 0 (by norm_num)) hj ▸ h1 u hu
  by_contra! hno
  have hcl : ∀ k, IsClosed (range (L k)) := fun k => (L.isCompact_range k).isClosed
  have hside : ∀ p, ∀ σ ∈ Icc (-1 : ℝ) 1, Q (a p σ) ∉ range (L j) := fun p σ hσ => by
    rw [← Prod.mk.eta (p := p), hQ.apply_side _ _ σ hσ]
    exact hno _ _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hA := hQ.continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall (hcl j)
  have hB := ((isCompact_iUnion fun p => isCompact_Icc.image_of_continuousOn
    (hQ.continuousOn_side p)).isClosed).union (hQ.continuousOn.preimage_isClosed_of_isClosed
      isClosed_closedBall (isClosed_biUnion_finset (s := Finset.univ.erase j) fun k _ => hcl k))
  have hsph : IsPreconnected (sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1
  obtain ⟨x, hx, hxj⟩ := hQ.image_eq.ge (Or.inl (mem_iUnion.2 ⟨j, mem_range_self (f := L j) 0⟩))
  have hx1 := ((hQ.mem_iff hx).1 (hxj ▸ mem_iUnion.2 ⟨j, mem_range_self 0⟩)).1
  obtain ⟨i⟩ := ‹Nonempty κ›
  obtain ⟨y, -, h1, h2⟩ := isPreconnected_closed_iff.1 hsph _ _ hA hB (fun y hy => by
    have hyb : y ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hy
    by_cases h : y ∈ ⋃ p, a p '' Icc (-1) 1
    · exact Or.inr (Or.inl h)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 ((hQ.mem_iff hyb).2 ⟨mem_sphere_zero_iff_norm.1 hy,
        fun p hp => h (mem_iUnion.2 ⟨p, image_mono Ioo_subset_Icc_self hp⟩)⟩)
      by_cases hkj : k = j
      · exact Or.inl ⟨hyb, hkj ▸ hk⟩
      · exact Or.inr (Or.inr ⟨hyb, mem_iUnion₂.2 ⟨k, by simpa using hkj, hk⟩⟩))
    ⟨x, mem_sphere_zero_iff_norm.2 hx1, hx, 0, hxj.symm⟩
    ⟨a (i, true) 0, mem_sphere_zero_iff_norm.2 (hQ.norm_side _ 0 (by norm_num)),
      Or.inl (mem_iUnion.2 ⟨_, 0, by norm_num, rfl⟩)⟩
  rcases h2 with h2 | h2
  · obtain ⟨p, σ, hσ, rfl⟩ := mem_iUnion.1 h2
    exact hside p σ hσ h1.2
  · obtain ⟨k, hk, h3⟩ := mem_iUnion₂.1 h2.2
    exact Finset.ne_of_mem_erase hk (hdisj h3 h1.2)

end FurtherProofs.ContactClass

end
