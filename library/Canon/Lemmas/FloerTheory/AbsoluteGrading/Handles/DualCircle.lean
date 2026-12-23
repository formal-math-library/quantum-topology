/-
The dual circle of a one-handle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.BandDualCircle
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.HandleBand

/-!
# The dual circle of a one-handle

Over a connected open set about the feet and off the circles, the band of the new circles of a
one-handle is thinned into the handle, which the core does not separate.  So an embedded circle of
the handle meets the middle of the thin band in one fibre: it crosses each of the new circles once
and misses all others and the basepoint.

## Main results

* `FloerTheory.AbsoluteGrading.IsPointedHandle.exists_dualCircle`: the band and the circle.
-/

open scoped Manifold ContDiff Real
open Set Function FloerAnalysis HeegaardFloer
open FloerAnalysis.Isotopy (IsBand wave)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {E E' : PointedDiagram} {f : OpenPartialHomeomorph E.Surface E'.Surface}
  {P : Set E.Surface} {K : Set E'.Surface} {a b : Fin E'.d}

/-- The other circles stay out of a handle over a set off the circles. -/
theorem IsPointedHandle.otherCircles_subset (h : IsPointedHandle E E' f P K a b)
    {B : Set E.Surface}
    (hBC : Disjoint B (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper)) :
    otherCircles E'.lower ∅ a ∪ otherCircles E'.upper ∅ b ⊆ f '' Bᶜ := by
  intro y hy
  rcases hy with hy | hy <;> rcases hy with hy | hy
  on_goal 1 => exact hy.elim
  on_goal 2 => exact hy.elim
  · obtain ⟨j, hja, hj⟩ := mem_iUnion₂.1 hy
    rcases h.range_lower ▸ mem_range_self (f := range ∘ E'.lower) j with e | ⟨i, e⟩
    · refine absurd hj (disjoint_right.1 (E'.lower_disjoint hja) ?_)
      exact (show range (E'.lower j) = range (E'.lower a) from e) ▸ hj
    · obtain ⟨u, hu⟩ := (e.symm.subst (motive := fun s : Set E'.Surface => y ∈ s) hj :)
      exact ⟨_, disjoint_right.1 hBC (Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩)), hu⟩
  · obtain ⟨j, hjb, hj⟩ := mem_iUnion₂.1 hy
    rcases h.range_upper ▸ mem_range_self (f := range ∘ E'.upper) j with e | ⟨i, e⟩
    · refine absurd hj (disjoint_right.1 (E'.upper_disjoint hjb) ?_)
      exact (show range (E'.upper j) = range (E'.upper b) from e) ▸ hj
    · obtain ⟨u, hu⟩ := (e.symm.subst (motive := fun s : Set E'.Surface => y ∈ s) hj :)
      exact ⟨_, disjoint_right.1 hBC (Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩)), hu⟩

/-- **The dual circle of a one-handle**, along a fibre of a thinned band. -/
theorem IsPointedHandle.exists_dualCircle (h : IsPointedHandle E E' f P K a b)
    {G : ℝ × ℝ → E'.Surface} (hG : IsTranslateBand E' a b G) {B : Set E.Surface} (hB : IsOpen B)
    (hBc : IsPreconnected B) (hPB : P ⊆ B)
    (hBC : Disjoint B (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper)) :
    ∃ (G' : ℝ × ℝ → E'.Surface) (c : Circle → E'.Surface), IsTranslateBand E' a b G' ∧
      (∀ p, |p.2| ≤ 1 / 2 → G' p ∈ (f '' Bᶜ)ᶜ) ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧ range c ⊆ (f '' Bᶜ)ᶜ ∧
      Disjoint (range c) (range E'.w ∪ (otherCircles E'.lower ∅ a ∪ otherCircles E'.upper ∅ b)) ∧
      range c ∩ G' '' {p | |p.2| ≤ 1 / 2} = G' '' ({π / 2} ×ˢ Icc (-(1 / 2)) (1 / 2)) := by
  obtain ⟨hNo, hKN, hNc⟩ := h.isPreconnected_diff_lower hB hBc hPB
  obtain ⟨G', hG', hval, hmem, hcore, hwave⟩ := exists_thinBand hG.isBand hNo
    fun p hp => hKN (h.band_mem_piece hG hp)
  have hT : IsTranslateBand E' a b G' :=
    { isBand := hG'
      notMem := fun p _ => by
        obtain ⟨q, hq, e⟩ := hval p
        exact e ▸ hG.notMem q hq
      range_core := hG.range_core.trans (congrArg range (funext fun s => (hcore s).symm))
      range_wave := hG.range_wave.trans (congrArg range (funext fun s => (hwave s).symm)) }
  set N := (f '' Bᶜ)ᶜ
  have hwc : IsClosed (range E'.w) := (finite_range E'.w).isClosed
  have hcon : IsPreconnected ((N \ range E'.w) \ range fun s => G' (s, (0 : ℝ))) := by
    rw [← hT.range_core, sdiff_sdiff_comm]
    obtain ⟨z, hz⟩ : ∃ z, range E'.w = {z} :=
      ⟨E'.w ⟨0, by rw [h.k_eq']; exact one_pos⟩, eq_singleton_iff_unique_mem.2
        ⟨mem_range_self _, by rintro _ ⟨m, rfl⟩; congr 1; have := m.2; have := h.k_eq'; omega⟩⟩
    rw [hz]
    exact RiemannSurface.Trap.isPreconnected_sdiff_singleton
      (hNo.sdiff (isCompact_range (E'.lower_isSmoothEmbedding a).isEmbedding.continuous).isClosed)
      hNc z
  obtain ⟨c, hc, hcN, hcG⟩ := exists_circle_through_band hG' (hNo.sdiff hwc)
    (fun p hp => ⟨hmem p, fun hw => hT.notMem p hp (Or.inl hw)⟩) hcon
  refine ⟨G', c, hT, fun p _ => hmem p, hc, fun y hy => (hcN hy).1, ?_, hcG⟩
  exact disjoint_left.2 fun y hy hy' =>
    hy'.elim (hcN hy).2 fun ho => (hcN hy).1 (h.otherCircles_subset hBC ho)

end FloerTheory.AbsoluteGrading

end
