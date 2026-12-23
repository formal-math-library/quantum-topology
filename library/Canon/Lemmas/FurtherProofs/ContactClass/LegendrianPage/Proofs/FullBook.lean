/-
Loops in a page belong to the dual loops of strips.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.Proofs.DualStrips
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.Proofs.FullLoops
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.Proofs.PageSurface
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.ArcCut

/-!
# Bouquets of loops and strips

Loops through a point of a page off which the page is joined to the binding are some of the loops
dual to strips that cut the page into a disc.

## Main results

* `FurtherProofs.ContactClass.IsPageBouquet.exists_isStripBook`: the strips.

Route: there are as many further loops as the Euler characteristic of the page allows, and the
strips that cross all of them do not separate the page.
-/

open Set Function ContactClass Manifold3 FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {w : M} {κ : Type} [Finite κ] [Nonempty κ]
  {K : κ → ℝ → M}

/-- **Loops in a page belong to the dual loops of strips.** -/
theorem IsPageBouquet.exists_isStripBook (hK : IsPageBouquet π L w K)
    (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hr : ReachesBinding π L (⋃ i, K i '' Icc 0 1)) :
    ∃ (d : ℕ) (T : Knot.Tube L) (δ : ℝ) (F : Fin d → ℝ × ℝ → M) (g : Fin d → ℝ → M) (i : κ → Fin d),
      IsStripBook o T π δ F ∧ (∀ j, w ∉ F j '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧ IsDualLoops π L F w g ∧
        Injective i ∧ ∀ k, g (i k) = K k := by
  by_contra hgoal
  obtain ⟨hsm, -, T, hT, hπ⟩ := id hB
  obtain ⟨k₀⟩ := id ‹Nonempty κ›
  have hw : w ∈ openPage L π := hK.apply_zero k₀ ▸ hK.mem_page k₀ 0
  have hn : 0 < n := by
    obtain ⟨E, η, -, hE, -, hEN⟩ := hK.exists_isPageSquare hsm k₀ isOpen_univ (mem_univ _)
    have h0 := half_pos hE.pos
    have hp : (η / 2, (0 : ℝ)) ∈ Ioo (-η) η ×ˢ Ioo (-η) η :=
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    obtain ⟨C, -, -, -, b, -, hb⟩ :=
      hr (E (η / 2, 0)) ⟨hE.mapsTo hp, fun h => h0.ne' ((hEN _ hp).2.1 h)⟩
    exact (mem_iUnion.1 hb).choose.pos
  obtain ⟨-, -, -, -, -, -, -, G, -, hG⟩ := exists_arcBasis hn hT hsm hπ
  have hc : IsPreconnected (openPage L π) := by
    simpa [openPage] using (isPathConnected_page hn hsm hπ (-1)).isConnected.isPreconnected
  obtain ⟨X, _, _, _, _, _, oX, ι, h, r, hX, hh, hreg, hneg⟩ := exists_isPagePart hB ⟨w, hw⟩
  obtain ⟨χ, a, S, hg⟩ := hX.exists_isPositiveSystem hK hr
  -- the opposite page has the same type
  obtain ⟨H, -, -, ⟨-, -, hfix, hang⟩, -⟩ := exists_pageTurn hsm hπ
  have hH : H Real.pi '' ((⋃ i, range (L i)) ∪ {q | π q = -1}) =
      (⋃ i, range (L i)) ∪ {q | π q = 1} := by
    have hfix : ∀ q ∈ ⋃ i, range (L i), H Real.pi q = q := hfix Real.pi
    have hang : ∀ q ∉ ⋃ i, range (L i), π (H Real.pi q) = -π q := fun q hq =>
      (hang Real.pi q hq).trans (by simp)
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨q, hq, rfl⟩
      by_cases hqL : q ∈ ⋃ i, range (L i)
      · exact Or.inl ((hfix q hqL).symm ▸ hqL)
      · exact Or.inr ((hang q hqL).trans (by rw [hq.resolve_left hqL, neg_neg]))
    · obtain ⟨q, rfl⟩ := (H Real.pi).surjective y
      refine ⟨q, ?_, rfl⟩
      by_cases hqL : q ∈ ⋃ i, range (L i)
      · exact Or.inl hqL
      · refine Or.inr (neg_eq_iff_eq_neg.1 ((hang q hqL).symm.trans (hy.resolve_left fun h => ?_)))
        exact hqL ((H Real.pi).injective (hfix _ h) ▸ h)
  have hT₁ : Surface.IsOfType {y | 0 ≤ h y} G n 0 := hG.of_homeomorph
    ((hX.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hX.image_eq)).symm
  have hT₂ : Surface.IsOfType {y | h y ≤ 0} G n 0 := hG.of_homeomorph
    ((((H Real.pi).toHomeomorph.image _).trans (Homeomorph.setCongr hH)).trans
      ((hX.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hneg)).symm)
  obtain ⟨d, g', a', S', i, hg', hi, hig, hd⟩ := hg.exists_card_add_one_eq oX hh hreg hT₁ hT₂
  have : Nonempty (Fin d) := ⟨i k₀⟩
  obtain ⟨hP, hPr⟩ := hX.isPageBouquet hh.continuous hg'
  rw [hX.apply_retraction hw] at hP
  obtain ⟨δ, F, hF, hFg, hwF, hFc⟩ := hP.exists_isStripSystem hB hT hπ hPr hc
  obtain ⟨Q, b, hQ⟩ := exists_isPageCut_of_isPreconnected o hsm hπ hF hG hd hFc
  exact hgoal ⟨d, T, δ, F, _, i, ⟨hn, hB, hT, hπ, hF, ⟨Q, b, hQ⟩, G, hd, hG⟩, hwF, hFg, hi, fun k =>
    (congrArg (ι ∘ ·) (hig k)).trans (funext fun u => hX.apply_retraction (hK.mem_page k u))⟩

end FurtherProofs.ContactClass
