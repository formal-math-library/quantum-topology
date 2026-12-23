/-
Every contact structure has a contact diagram.
-/
import Canon.Lemmas.ContactOpenBook.Supporting
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.ArcBasis
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.BookDiagramExists
import Canon.Lemmas.FurtherProofs.ContactClass.PageAdmissible

/-!
# Contact diagrams exist

Every open book that supports a positive contact structure has a smooth page turn, a basis of arcs
with straight strips and a diagram of them.  Its distinguished generator is that of the structure.

## Main results

* `FurtherProofs.ContactClass.exists_bookDiagram`: the diagram of a supporting open book, with
  all data it is made of.
* `FurtherProofs.ContactClass.exists_isContactDiagram`: every positive contact form has an
  admissible contact diagram.
-/

open Set Function Filter Topology FarFloer.Contact HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ}

/-- The page has points off the middle halves of the strips. -/
theorem exists_basepoint {T : Knot.Tube L} {δ : ℝ} {d : ℕ} {F : Fin d → ℝ × ℝ → M}
    (hF : IsStripSystem ρ T δ F) {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ}
    (hQ : IsPageCut (⋃ i, range (L i)) ρ Q a fun i σ => F i ((σ + 1) / 2, 0)) :
    ((({q | ρ q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2)))).Nonempty := by
  rcases isEmpty_or_nonempty (Fin d) with hd | ⟨⟨i⟩⟩
  · have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have hB : Q 0 ∉ ⋃ i, range (L i) := fun h => by simpa using ((hQ.mem_iff h0).1 h).1
    exact ⟨Q 0, ⟨(hQ.image_eq.le (mem_image_of_mem Q h0)).resolve_left hB, hB⟩, by simp⟩
  · have hp : ((1 / 2 : ℝ), (3 / 4 : ℝ)) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
      constructor <;> constructor <;> norm_num
    refine ⟨F i (1 / 2, 3 / 4), hF.mem_page i _ hp, fun h => ?_⟩
    obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 h
    have h1 := (hF.eq_of_apply_eq (prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num)) hq)
      ⟨Ioo_subset_Icc_self hp.1, hp.2⟩ he).2
    have h2 := hq.2.2
    rw [h1] at h2
    norm_num at h2

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M]

/-- **The diagram of a supporting open book.**  An open book that supports a contact structure has
positive tubes, a smooth page turn that rotates them, and strips about a basis of arcs whose
diagram is a contact diagram of the structure. -/
theorem exists_bookDiagram {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold3.IsSupportingOpenBook o α L ρ) :
    ∃ (T : Knot.Tube L) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (δ c : ℝ) (D : AnalyticDiagram (-o))
      (F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M) (x : D.Generator)
      (p : Fin (D.genus + 1 - 1) → D.Surface),
      T.PreservesOrientation o ∧ (∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => H p.1 p.2) ∧
      (∀ s t x, H (s + t) x = H s (H t x)) ∧
      IsContactDiagram.IsPageTurn L ρ (fun t => (H t).toHomeomorph) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ, H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2)) ∧
      IsBookDiagram ρ T δ (H π) c F D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) ∧
      IsContactDiagram o α D x ∧ SymmetricProductSpace.mk p = x.1 ∧
      ∀ i, D.inclusion (p i) = F i (crossTime c, stripHeight c) := by
  obtain ⟨hn, ⟨hsm, -, T, hT, hρ⟩, -⟩ := id hα
  obtain ⟨H, hHs, hHa, hH, hHT⟩ := exists_pageTurn hsm hρ
  obtain ⟨d, F, δ, Q, a, hF, hQ, g, hd, hg⟩ := exists_arcBasis hn hT hsm hρ
  obtain ⟨w, hw⟩ := exists_basepoint hF hQ
  obtain ⟨c, D, F', -, -, hD⟩ := exists_isBookDiagram o hn hsm hρ hHa hH hHT hF hQ hd hg hw
  obtain ⟨x, p, hx, hp, hpF⟩ := hD.exists_isContactDiagram hα hH
  exact ⟨T, H, δ, c, D, F', x, p, hT, hρ, hHs, hHa, hH, hHT, hD, hx, hp, hpF⟩

/-- **Every positive contact structure has an admissible contact diagram.** -/
theorem exists_isContactDiagram {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : Manifold3.IsContactForm o α) :
    ∃ (D : AnalyticDiagram (-o)) (x : D.Generator), D.IsAdmissible ∧ IsContactDiagram o α D x := by
  obtain ⟨B, hB⟩ := ContactOpenBook.exists_supportingOpenBook hα
  obtain ⟨-, -, -, -, D, -, x, -, -, -, -, -, -, -, -, hx, -⟩ := exists_bookDiagram hB
  exact ⟨D, x, isAdmissible_of_isContactDiagram hx, hx⟩

end FurtherProofs.ContactClass
