/-
Open books with strips that have a common inner page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.GraphCut
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.Proofs.DiscCut
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.TubeSlit
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.StripPage
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.TwistedBook
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.TurnedBook

/-!
# Open books with a common inner page

The page of an open book with strips without a thin tube about the binding is an inner page.  If it
is an inner page of a second open book too, such as the book after a half twist, the diagrams of the
two books are related by every relation that follows this page.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.exists_isInnerPage`: the inner page.
* `FurtherProofs.ContactClass.IsStripBook.related_of_isInnerPage`: the diagrams are related.
-/

open Set Function Filter Topology FarFloer.Contact FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open HalfTwist

open IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M}

/-- The arcs of every height do not disconnect the page. -/
theorem IsStripBook.isPreconnected_diff_levelArc (h : IsStripBook o T ρ δ F) {c : ℝ}
    (hc : |c| < 1 / 4) :
    IsPreconnected (({q | ρ q = -1} \ ⋃ i, range (L i)) \ ⋃ i, levelArc (F i) c) := by
  obtain ⟨Q, a, hQ⟩ := h.exists_isPageCut
  obtain ⟨Q', hQ'⟩ := exists_graphCut h.isStripSystem hQ
    (exists_isOpen_strip_of_isStripSystem o h.isOpenBook.1 h.apply_tube h.isStripSystem)
    (g := fun _ _ => stripHeight c) (fun _ => continuous_const)
    fun _ _ => abs_stripHeight_lt_half (hc.trans (by norm_num))
  obtain ⟨e⟩ := nonempty_homeomorph_ball hQ'
  have := Subtype.preconnectedSpace (convex_ball (0 : ℂ) 1).isPreconnected
  have h1 := isPreconnected_iff_preconnectedSpace.2
    (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)
  convert h1 using 4 with i
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨2 * s - 1, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by simp⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩

omit [T2Space M] [CompactSpace M] in
/-- Off the box the angle does not change. -/
theorem HalfTwist.IsTwistBox.angle_eq {s : M → ℂ} {Φ : ℝ × ℂ → M} {ε θ : ℝ} {χ a : ℝ → ℝ} {m : ℕ}
    (hΦ : IsTwistBox o s Φ ε) (h : IsTwist m ε χ a)
    (hs : IsBookFunction L (fun x => -(Complex.exp (θ * Complex.I) * ρ x)) s) {x : M}
    (hx : x ∉ Φ '' twistCore ε) (hxL : x ∉ ⋃ i, range (L i)) :
    pageFunction θ (fun x => twist χ a s Φ ε x / (‖twist χ a s Φ ε x‖ : ℂ)) x = ρ x := by
  have h0 : (‖s x‖ : ℂ) ≠ 0 := by simpa using mt (hs.eq_zero_iff x).1 hxL
  have h1 := hs.pageFunction_eq hxL
  rw [pageFunction, hΦ.twist_of_notMem h hx, ← mul_div_assoc, ← neg_div, ← pageFunction, h1,
    mul_div_cancel_left₀ _ h0]

/-- **The page off thin tubes** is an inner page for the strips of every height, with common bounds
for the ends of the strips in it. -/
theorem IsStripBook.exists_isInnerPage (hB : IsStripBook o T ρ δ F) {w : M}
    (hw : w ∈ openPage L ρ) :
    ∃ r ∈ Ioo (0 : ℝ) (1 / 2), w ∈ tubePage T ρ r ∧ ∃ β ∈ Ioc (0 : ℝ) (1 / 4),
      ∀ r' ∈ ({r, r / 2} : Set ℝ), ∀ c : ℝ, |c| < 1 / 4 → ∃ σ : Fin d → ℝ → ℝ,
        IsInnerPage L ρ (fun i => contactStrip c (F i)) id σ (tubePage T ρ r') ∧
        ∀ i, β ≤ crossShift c (σ i 0) ∧ crossShift c (σ i 1) ≤ 1 - β := by
  obtain ⟨r₀, hr₀, hinner⟩ := ContactClass.exists_isInnerPage
    (fun x hx => (hB.isOpenBook.1 x hx).1.continuousAt) hB.apply_tube hB.isStripSystem
  obtain ⟨r₁, hr₁, hwr⟩ := exists_disjoint_thickLink (T := T) (isCompact_singleton (x := w))
    (disjoint_singleton_left.2 hw.2)
  obtain ⟨r, ⟨h0, h1⟩, h2, h3⟩ : ∃ r ∈ Ioo (0 : ℝ) (1 / 2), r < r₀ ∧ r < r₁ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (nhdsWithin_le_nhds
      ((gt_mem_nhds one_half_pos).and ((gt_mem_nhds hr₀).and (gt_mem_nhds hr₁))))).exists.imp
        fun r hr => ⟨⟨hr.1, hr.2.1⟩, hr.2.2⟩
  obtain ⟨β, hβ, hQ⟩ := hinner r ⟨h0, h2⟩
  obtain ⟨β₁, hβ₁, hQ₁⟩ := hinner (r / 2) ⟨by linarith, by linarith⟩
  refine ⟨r, ⟨h0, h1⟩, ⟨hw.1, fun h => disjoint_left.1 hwr rfl (monotone_thickLink h3.le h)⟩,
    min (min β β₁) (1 / 4), ⟨by positivity, min_le_right _ _⟩, ?_⟩
  have key : ∀ {r' b : ℝ}, min (min β β₁) (1 / 4) ≤ b → (∀ c : ℝ, |c| < 1 / 4 → IsPreconnected
      (({q | ρ q = -1} \ ⋃ i, range (L i)) \ ⋃ i, levelArc (F i) c) → ∃ σ : Fin d → ℝ → ℝ,
        IsInnerPage L ρ (fun i => contactStrip c (F i)) id σ (tubePage T ρ r') ∧
        ∀ i, b ≤ crossShift c (σ i 0) ∧ crossShift c (σ i 1) ≤ 1 - b) → ∀ c : ℝ, |c| < 1 / 4 →
      ∃ σ : Fin d → ℝ → ℝ, IsInnerPage L ρ (fun i => contactStrip c (F i)) id σ (tubePage T ρ r') ∧
        ∀ i, min (min β β₁) (1 / 4) ≤ crossShift c (σ i 0) ∧
          crossShift c (σ i 1) ≤ 1 - min (min β β₁) (1 / 4) := fun hb h c hc => by
    obtain ⟨σ, hσ, hσb⟩ := h c hc (hB.isPreconnected_diff_levelArc hc)
    exact ⟨σ, hσ, fun i => ⟨hb.trans (hσb i).1, (hσb i).2.trans (sub_le_sub_left hb 1)⟩⟩
  rintro r' (rfl | rfl)
  · exact key ((min_le_left _ _).trans (min_le_left _ _)) hQ
  · exact key ((min_le_left _ _).trans (min_le_right _ _)) hQ₁

variable [ConnectedSpace M] {w : M} {c r : ℝ} {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- **Diagrams of two open books with common inner pages are related** by every relation that
follows the smaller page. -/
theorem IsStripBook.related_of_isInnerPage (hB : IsStripBook o T ρ δ F) {n' d' : ℕ}
    {L' : Knot.Link (𝓡 3) M n'} {T' : Knot.Tube L'} {ρ' : M → ℂ} {δ' : ℝ} {F' : Fin d' → ℝ × ℝ → M}
    (hB' : IsStripBook o T' ρ' δ' F') (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) (hw : w ∈ tubePage T ρ r)
    {κ : Type*} [Nonempty κ] {j : κ → Fin d} {j' : κ → Fin d'} {σ σ₁ : κ → ℝ → ℝ}
    (hQ : IsInnerPage L ρ (fun i => contactStrip c (F i)) j σ (tubePage T ρ r))
    (hQ' : IsInnerPage L' ρ' (fun i => contactStrip c (F' i)) j' σ (tubePage T ρ r))
    (hG : ∀ k, EqOn (innerStrip (contactStrip c (F' (j' k))) (σ k))
      (innerStrip (contactStrip c (F (j k))) (σ k)) Contact.closedStrip)
    (hA : IsInnerPage L ρ (fun i => contactStrip c (F i)) j σ₁ (tubePage T ρ (r / 2)))
    (hA' : IsInnerPage L' ρ' (fun i => contactStrip c (F' i)) j' σ₁ (tubePage T ρ (r / 2)))
    (hρ : ∀ᶠ x in 𝓝ˢ (closure (tubePage T ρ (r / 2))), ρ' x = ρ x)
    {R : FloerVertex (reversedBased o w) Flavour.hat s →
      FloerVertex (reversedBased o w) Flavour.hat s → Prop}
    (hR : FollowsPage (tubePage T ρ r) (fun k => innerStrip (contactStrip c (F (j k))) (σ k)) R)
    {v v' : FloerVertex (reversedBased o w) Flavour.hat s} {x : v.diagram.Generator}
    {x' : v'.diagram.Generator} {H H' : ℝ → M ≃ₜ M} (hH : IsPageTurn L ρ H)
    (hH' : IsPageTurn L' ρ' H') (hx : IsBookGenerator T ρ δ F H c v.diagram x)
    (hx' : IsBookGenerator T' ρ' δ' F' H' c v'.diagram x') : R v v' := by
  obtain ⟨H₀, h1, h2, h3, h4⟩ := exists_pageTurn hB.isOpenBook.1 hB.apply_tube
  have hH₀ : IsSmoothTurn ρ T H₀ := ⟨hB.isOpenBook.1, hB.apply_tube, h1, h2, h3, h4⟩
  have hpiece := hH₀.isCommonPiece (half_pos hr.1) (by linarith [hr.1, hr.2]) hA hA' hρ
  have hv := hx.hasFreePage hB.isOpenBook hH hQ (v.inclusion_basepoint.symm ▸ hw)
  have hv' := (hx'.hasFreePage hB'.isOpenBook hH' hQ'
    (v'.inclusion_basepoint.symm ▸ hw)).congr fun i => (hG i).symm
  obtain ⟨e, p, hD, -⟩ := hx
  obtain ⟨e', p', hD', -⟩ := hx'
  exact hR.of_isCommonPiece hv hv' hB.isOpenBook.1 hB.apply_tube hB'.isOpenBook.1 hB'.apply_tube
    hD.upperBody_eq hD'.upperBody_eq hpiece
    (closure_mono (sdiff_subset_sdiff_right (monotone_thickLink (by linarith [hr.1]))))

end FurtherProofs.ContactClass
