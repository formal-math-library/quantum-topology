/-
Vertices with the diagrams of an open book.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticAdmissible
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.BookDiagramExists
import Canon.Lemmas.FurtherProofs.ContactClass.PageAdmissible
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook

/-!
# Vertices with the diagrams of an open book

The diagrams of an open book with strips are admissible.  So at almost every height the based
manifold with the opposite orientation has a vertex with such a diagram.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.ae_exists_isBookGenerator`: the diagrams.
* `FurtherProofs.ContactClass.IsStripBook.ae_exists_vertex`: the vertices.
-/

open Set Function Filter FarFloer.Contact FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {ρ : M → ℂ}
  {δ c : ℝ} {F : Fin d → ℝ × ℝ → M} {o : Manifold.Orientation (𝓡 3) M}

/-- The diagrams of an open book are admissible. -/
theorem IsBookGenerator.isAdmissible {H : ℝ → M ≃ₜ M} {D : AnalyticDiagram (-o)} {x : D.Generator}
    (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L ρ) (hH : IsPageTurn L ρ H)
    (h : IsBookGenerator T ρ δ F H c D x) : D.IsAdmissible := by
  obtain ⟨e, p, hD, -, -⟩ := h
  have hc := hD.abs_lt
  refine isAdmissible_of_isPage (isPage_of_isPageTurn hB hD.upperBody_eq hD.lowerBody_eq hH
    (isArcBasis_contactStrip hc hD.isStripSystem hD.nonempty_disc) (fun i => ?_) (fun i => ?_)
    ⟨hD.basepoint_mem.1, fun hw => hD.basepoint_mem.2 ?_⟩).1
  · rw [arc_contactStrip hc]
    exact hD.range_upper i
  · rw [push_contactStrip hc]
    exact hD.range_lower i
  · obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hw
    exact mem_iUnion.2 ⟨i, _, contactStrip_coord_mem hc hq, he⟩

variable [CompactSpace M] [ConnectedSpace M] {w : M}

/-- **Diagrams of open books have vertices** for every structure. -/
theorem IsBookGenerator.exists_vertex {H : ℝ → M ≃ₜ M} {D : AnalyticDiagram (-o)} {x : D.Generator}
    (h : IsBookGenerator T ρ δ F H c D x) (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L ρ)
    (hH : IsPageTurn L ρ H) (hw : D.inclusion D.basepoint = w)
    (s : Manifold.VectorFieldClass (𝓡 3) M) :
    ∃ v : FloerVertex (reversedBased o w) Flavour.hat s, v.diagram = D := by
  obtain ⟨J, hJ⟩ := FloerTheory.GenericPaths.nonempty_genericPaths (D := D)
  exact ⟨⟨D, J, hw, ⟨fun h => absurd h (by simp [Flavour.hat]), fun _ =>
    AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible (h.isAdmissible hB hH) s⟩, hJ⟩, rfl⟩

/-- **Open books with strips have diagrams** at almost every height. -/
theorem IsStripBook.ae_exists_isBookGenerator (hB : IsStripBook o T ρ δ F)
    {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hadd : ∀ s t x, H (s + t) x = H s (H t x))
    (hH : IsPageTurn L ρ fun t => (H t).toHomeomorph)
    (hT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ, H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2))
    (hw : w ∈ ({q | ρ q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2))) :
    ∀ᵐ c : ℝ, |c| < 1 / 4 → ∃ (D : AnalyticDiagram (-o)) (x : D.Generator),
      D.inclusion D.basepoint = w ∧
        IsBookGenerator T ρ δ F (fun t => (H t).toHomeomorph) c D x := by
  obtain ⟨Q, a, hQ⟩ := hB.exists_isPageCut
  obtain ⟨g, hd, hg⟩ := hB.exists_isOfType
  filter_upwards [ae_exists_isBookDiagram o hB.pos hB.isOpenBook.1 hB.apply_tube hadd hH hT
    hB.isStripSystem hQ hd hg hw] with c hc hc4
  obtain ⟨D, e, -, hDw, hD⟩ := hc hc4
  obtain ⟨x, p, hx, hp⟩ := hD.exists_generator
  exact ⟨D, x, hDw, e, p, hD, hx, hp⟩

/-- **Open books with strips have vertices** at almost every height. -/
theorem IsStripBook.ae_exists_vertex (hB : IsStripBook o T ρ δ F) {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hadd : ∀ s t x, H (s + t) x = H s (H t x))
    (hH : IsPageTurn L ρ fun t => (H t).toHomeomorph)
    (hT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ, H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2))
    (hw : w ∈ ({q | ρ q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2))) :
    ∀ᵐ c : ℝ, |c| < 1 / 4 → ∀ s, ∃ (v : FloerVertex (reversedBased o w) Flavour.hat s)
      (x : v.diagram.Generator),
        IsBookGenerator T ρ δ F (fun t => (H t).toHomeomorph) c v.diagram x := by
  filter_upwards [hB.ae_exists_isBookGenerator hadd hH hT hw] with c hc hc4 s
  obtain ⟨D, x, hDw, h⟩ := hc hc4
  obtain ⟨v, rfl⟩ := h.exists_vertex hB.isOpenBook hH hDw s
  exact ⟨v, x, h⟩

end FurtherProofs.ContactClass
