/-
Free pages of the diagrams of an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.StripPage

/-!
# Free pages of the diagrams of an open book

An inner page of an open book with strips is a free page of its diagrams.

## Main results

* `FurtherProofs.ContactClass.IsBookDiagram.hasFreePage`.
-/

open Set Function FarFloer.Contact FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n d d' : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L} {δ c : ℝ} {κ : Type*}
  {σ : κ → ℝ → ℝ} {Q : Set M}

/-- The strips may be numbered in another way. -/
theorem IsInnerPage.comp_equiv {F : Fin d → ℝ × ℝ → M} {j : κ → Fin d}
    (h : IsInnerPage L ρ F j σ Q) (e : Fin d' ≃ Fin d) :
    IsInnerPage L ρ (F ∘ e) (e.symm ∘ j) σ Q := by
  have he : ∀ k, (F ∘ e) ((e.symm ∘ j) k) = F (j k) := fun k => by simp
  constructor
  · exact h.exists_isOpen
  · exact h.closure_subset
  · exact e.symm.injective.comp h.injective
  · exact h.isStripChange
  · simpa only [he] using h.mem_iff
  · simpa only [he] using h.mem_of_mem_closure
  · exact fun i hi => h.notMem_closure (e i) fun ⟨k, hk⟩ => hi ⟨k, by simp [hk]⟩
  · simpa only [he] using h.isPreconnected
  · exact h.exists_isPreconnected

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Inner pages are free pages of the diagrams of the open book.** -/
theorem IsBookDiagram.hasFreePage {D : AnalyticDiagram (-o)} {H : ℝ → M ≃ₜ M}
    {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M} {j : κ → Fin (D.genus + 1 - 1)}
    (h : IsBookDiagram ρ T δ (H π) c F D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint))
    (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L ρ) (hH : IsPageTurn L ρ H)
    (hQ : IsInnerPage L ρ (fun i => contactStrip c (F i)) j σ Q)
    (hw : D.inclusion D.basepoint ∈ Q) :
    HasFreePage D Q fun k => innerStrip (contactStrip c (F (j k))) (σ k) := by
  have hc := h.abs_lt
  refine hQ.hasFreePage hB h.upperBody_eq h.lowerBody_eq hH
    (isArcBasis_contactStrip hc h.isStripSystem h.nonempty_disc) (fun i => ?_) (fun i => ?_)
    ⟨h.basepoint_mem.1, fun hw => h.basepoint_mem.2 ?_⟩ hw
  · rw [arc_contactStrip hc]
    exact h.range_upper i
  · rw [push_contactStrip hc]
    exact h.range_lower i
  · obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hw
    exact mem_iUnion.2 ⟨i, _, contactStrip_coord_mem hc hq, he⟩

end FurtherProofs.ContactClass
