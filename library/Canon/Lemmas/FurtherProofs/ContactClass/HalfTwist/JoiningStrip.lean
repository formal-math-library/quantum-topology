/-
An arc of a page that joins two components of the binding.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.PageCut
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Arcs between different components of the binding

If the binding of an open book has several components, then every system of arcs that cuts a page
into a disc contains an arc between two different components.

## Main results

* `HalfTwist.exists_ne_of_isPageCut`: the arc.
-/

open Set Function FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- **An arc between different components.** -/
theorem exists_ne_of_isPageCut {κ : Type*} [Finite κ] {F : κ → ℝ × ℝ → M} {δ : ℝ}
    (h : IsStripSystem π T δ F) {Q : ℂ → M} {a : κ × Bool → ℝ → ℂ}
    (hQ : IsPageCut (⋃ i, range (L i)) π Q a fun i σ => F i ((σ + 1) / 2, 0)) (hn : 2 ≤ n) :
    ∃ i j₁ j₀ t₁ t₀, j₁ ≠ j₀ ∧ F i (1, 0) = L j₁ t₁ ∧ F i (0, 0) = L j₀ t₀ := by
  have h1 : ∀ i, ∃ j t, F i (1, 0) = L j t := fun i => by
    obtain ⟨j, t, c, k, -, -, -, he⟩ := h.exists_end_one i
    exact ⟨j, t, by rw [he 1 (by simp [h.pos.le]) 0 (by simp), ← T.core]; simp⟩
  have h0 : ∀ i, ∃ j t, F i (0, 0) = L j t := fun i => by
    obtain ⟨j, t, c, k, -, -, -, he⟩ := h.exists_end_zero i
    exact ⟨j, t, by rw [he 0 (by simp [h.pos.le]) 0 (by simp), ← T.core]; simp⟩
  choose j₁ t₁ h1 using h1
  choose j₀ t₀ h0 using h0
  by_contra! hne
  have hj : ∀ i, j₁ i = j₀ i := fun i => by
    by_contra hi
    exact hne i _ _ _ _ hi (h1 i) (h0 i)
  -- the binding and the arcs make a connected set
  let arc : κ → Set M := fun i => (fun s => F i (s, 0)) '' Icc 0 1
  have harc : ∀ i, IsCompact (arc i) := fun i => isCompact_Icc.image_of_continuousOn
    ((h.continuousOn i).comp (by fun_prop) fun s hs => ⟨hs, by simp⟩)
  have hcomp : ∀ i, IsCompact (range (L i)) := fun i => by
    rw [← (L.periodic i).image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image (L.contMDiff i).continuous
  have hS : IsPreconnected (Q '' Metric.sphere 0 1) :=
    (isPreconnected_sphere (by simp) _ _).image _
      (hQ.continuousOn.mono Metric.sphere_subset_closedBall)
  have hL : ∀ j t, L j t ∈ Q '' Metric.sphere 0 1 := fun j t => by
    have hm : L j t ∈ ⋃ i, range (L i) := mem_iUnion.2 ⟨j, t, rfl⟩
    obtain ⟨x, hx, hxe⟩ := hQ.image_eq.symm.subset (Or.inl hm)
    rw [← hxe] at hm ⊢
    exact ⟨x, mem_sphere_zero_iff_norm.2 ((hQ.mem_iff hx).1 hm).1, rfl⟩
  -- an arc meets the binding in its own component only
  have hmeet : ∀ i j x, x ∈ arc i → x ∈ range (L j) → j₁ i = j := by
    rintro i j _ ⟨s, hs, rfl⟩ ⟨t, ht⟩
    rcases hs.1.eq_or_lt with hs0 | hs0
    · rw [hj]
      exact (L.injective (((h0 i).symm.trans (by rw [hs0])).trans ht.symm)).1
    · rcases hs.2.eq_or_lt with hs1 | hs1
      · exact (L.injective (((h1 i).symm.trans (by rw [hs1])).trans ht.symm)).1
      · refine absurd (mem_iUnion.2 ⟨j, t, ht⟩ : F i (s, 0) ∈ ⋃ j, range (L j)) ?_
        exact (h.mem_page i (s, 0) (mk_mem_prod ⟨hs0, hs1⟩ (by simp))).2
  let l : Fin n := ⟨0, by omega⟩
  let l' : Fin n := ⟨1, by omega⟩
  have hll : l' ≠ l := fun h => by simp [l, l', Fin.ext_iff] at h
  let X : Fin n → Set M := fun j => range (L j) ∪ ⋃ i ∈ {i | j₁ i = j}, arc i
  have hXc : ∀ j, IsClosed (X j) := fun j =>
    ((hcomp j).union ((toFinite _).isCompact_biUnion fun i _ => harc i)).isClosed
  have hcov : Q '' Metric.sphere 0 1 ⊆ X l ∪ ⋃ j ∈ {j | j ≠ l}, X j := by
    have hX : ∀ j x, x ∈ X j → x ∈ X l ∪ ⋃ j ∈ {j | j ≠ l}, X j := fun j x hx => by
      by_cases hjl : j = l
      · exact Or.inl (hjl ▸ hx)
      · exact Or.inr (mem_iUnion₂.2 ⟨j, hjl, hx⟩)
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxa : ∀ p, x ∉ a p '' Ioo (-1) 1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 ((hQ.mem_iff (Metric.sphere_subset_closedBall hx)).2
        ⟨mem_sphere_zero_iff_norm.1 hx, hxa⟩)
      exact hX j _ (Or.inl hj)
    · push Not at hxa
      obtain ⟨⟨i, b⟩, s, hs, rfl⟩ := hxa
      refine hX (j₁ i) _ (Or.inr (mem_iUnion₂.2 ⟨i, rfl, (s + 1) / 2, ?_, ?_⟩))
      · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · exact (hQ.apply_side i b s (Ioo_subset_Icc_self hs)).symm
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 hS (X l) (⋃ j ∈ {j | j ≠ l}, X j) (hXc l)
    ((toFinite _).isClosed_biUnion fun j _ => hXc j) hcov ⟨L l 0, hL l 0, Or.inl ⟨0, rfl⟩⟩
    ⟨L l' 0, hL l' 0, mem_iUnion₂.2 ⟨l', hll, Or.inl ⟨0, rfl⟩⟩⟩
  obtain ⟨j, hjl, hx'⟩ := mem_iUnion₂.1 hx'
  refine hjl ?_
  rcases hx with hx | hx <;> rcases hx' with hx' | hx'
  · obtain ⟨t, rfl⟩ := hx
    obtain ⟨t', ht'⟩ := hx'
    exact (L.injective ht').1
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx'
    exact hi.symm.trans (hmeet i l x hxi hx)
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
    exact (hmeet i j x hxi hx').symm.trans hi
  · obtain ⟨i, hi, s, hs, rfl⟩ := mem_iUnion₂.1 hx
    obtain ⟨i', hi', s', hs', he⟩ := mem_iUnion₂.1 hx'
    have := (h.eq_of_apply_eq (mk_mem_prod hs' (by simp)) (mk_mem_prod hs (by simp)) he).1
    exact hi'.symm.trans ((congrArg j₁ this).trans hi)

end FurtherProofs.ContactClass.HalfTwist
