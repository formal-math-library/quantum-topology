/-
The genus of the pages of an open book with strips whose binding is a knot.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.PageSurface
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.Surface.InteriorType

/-!
# The genus of the pages and the number of strips

The strips of an open book cut a page into a disc.  If the binding is a knot, there are twice as
many of them as the genus of the pages.

## Main result

* `FurtherProofs.ContactClass.IsStripBook.exists_isOfType_page`
-/

open Set FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- **The genus of the pages** of an open book with strips whose binding is a knot is half the
number of strips. -/
theorem IsStripBook.exists_isOfType_page {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M 1}
    {T : Knot.Tube L} {ρ : M → ℂ} {δ : ℝ} {d : ℕ} {F : Fin d → ℝ × ℝ → M}
    (hF : IsStripBook o T ρ δ F) :
    ∃ g, d = 2 * g ∧ Surface.IsOfType ↥({q | ρ q = 1} \ range (L 0)) g 0 1 := by
  obtain ⟨g, hd, hg⟩ := hF.exists_isOfType
  -- half a turn of the pages
  obtain ⟨e, heL, heρ⟩ : ∃ e : M ≃ₜ M, (∀ q ∈ ⋃ i, range (L i), e q = q) ∧
      ∀ q ∉ ⋃ i, range (L i), ρ (e q) = -ρ q := by
    obtain ⟨H, -, -, ⟨-, -, hHL, hH⟩, -⟩ := exists_pageTurn hF.isOpenBook.1 hF.apply_tube
    exact ⟨(H Real.pi).toHomeomorph, hHL _,
      fun q hq => by simpa [Circle.coe_exp] using hH Real.pi q hq⟩
  obtain ⟨P, _, _, _, _, _, _, -, j, hj, -, -, hr, hb, -, -⟩ :=
    exists_pageSurface o hF.pos hF.isOpenBook.1 hF.apply_tube
  have hL : ⋃ i, range (L i) = range (L 0) := ciSup_unique
  have h := (hg.of_homeomorph (hj.toHomeomorph.trans (Homeomorph.setCongr hr)).symm).interior
    (𝓡∂ 2) finrank_euclideanSpace_fin
  have hint : e '' range (j ∘ Subtype.val : (𝓡∂ 2).interior P → M) =
      {q | ρ q = 1} \ range (L 0) := by
    have hm : ∀ q, e q ∈ ⋃ i, range (L i) ↔ q ∈ ⋃ i, range (L i) := fun q =>
      ⟨fun h => e.injective (heL _ h) ▸ h, fun h => (heL _ h).symm ▸ h⟩
    rw [range_comp, Subtype.range_coe, ← (𝓡∂ 2).compl_boundary, hb, ← preimage_compl,
      image_preimage_eq_inter_range, hr, ← hL]
    ext q
    obtain ⟨p, rfl⟩ := e.surjective q
    rw [e.injective.mem_set_image, mem_sdiff, hm, mem_ofPred_eq]
    by_cases hp : p ∈ ⋃ i, range (L i)
    · exact iff_of_false (fun h => h.1 hp) fun h => h.2 hp
    · simp only [mem_inter_iff, mem_compl_iff, mem_union, mem_ofPred_eq, hp, heρ p hp,
        neg_eq_iff_eq_neg, not_false_eq_true, true_and, false_or, and_true]
  exact ⟨g, by omega, h.of_homeomorph (((hj.comp Topology.IsEmbedding.subtypeVal).toHomeomorph.trans
    (e.image _)).trans (Homeomorph.setCongr hint))⟩

end FurtherProofs.ContactClass

end
