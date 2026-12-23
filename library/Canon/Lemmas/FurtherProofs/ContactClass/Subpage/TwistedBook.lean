/-
The common inner pages of an open book with strips and the book after a half twist.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.ClosedPage
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.ScrewStrip
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.SingleMiddle
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.TwistPage

/-!
# The common page of an open book before and after a half twist

## Main results

* `FurtherProofs.ContactClass.IsBookGenerator.hasFreePage`: inner pages are free pages.
* `FurtherProofs.ContactClass.IsBookGenerator.middles_eq`: the generator through the middles.
* `FurtherProofs.ContactClass.IsInnerPage.of_halfTwist`: the common inner page.
-/

open Set Function Filter Topology FarFloer.Contact FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open HalfTwist FloerAnalysis.Contact

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n n' d d' : ℕ}
  {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'} {ρ s : M → ℂ} {Φ : ℝ × ℂ → M}
  {ε θ β c : ℝ} {χ a : ℝ → ℝ} {F : Fin d → ℝ × ℝ → M} {F' : Fin d' → ℝ × ℝ → M}
  {j : Fin d → Fin d'} {q : Fin d → ℝ → ℝ} {σ : Fin d → ℝ → ℝ} {Q : Set M}

/-- **Inner pages are free** pages of the diagrams of an open book with strips. -/
theorem IsBookGenerator.hasFreePage {κ : Type*} {T : Knot.Tube L} {δ : ℝ} {H : ℝ → M ≃ₜ M}
    {D : AnalyticDiagram (-o)} {x : D.Generator} (h : IsBookGenerator T ρ δ F H c D x)
    (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L ρ)
    (hH : IsContactDiagram.IsPageTurn L ρ H) {j : κ → Fin d} {σ : κ → ℝ → ℝ}
    (hQ : IsInnerPage L ρ (fun i => contactStrip c (F i)) j σ Q)
    (hw : D.inclusion D.basepoint ∈ Q) :
    HasFreePage D Q fun k => innerStrip (contactStrip c (F (j k))) (σ k) := by
  obtain ⟨e, p, hD, -, -⟩ := h
  simpa using hD.hasFreePage hB hH (hQ.comp_equiv e) hw

/-- **The only generator through the middles** of all strips, or of all but one whose circles cross
only once, is the distinguished one. -/
theorem IsBookGenerator.middles_eq {κ : Type*} {T : Knot.Tube L} {δ : ℝ} {H : ℝ → M ≃ₜ M}
    {D : AnalyticDiagram (-o)} {x : D.Generator} (h : IsBookGenerator T ρ δ F H c D x)
    (hH : IsContactDiagram.IsPageTurn L ρ H) {j : κ → Fin d} (hj : (range j)ᶜ.Subsingleton)
    (hadd : ∀ i ∉ range j, ∀ x, H (2 * π) x = H π (H π x))
    (hone : ∀ i ∉ range j, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      H (2 * π) (F i (s, climb s)) ≠ F i (t, stripHeight c))
    {σ : κ → ℝ → ℝ} (hσ : ∀ k, σ k (1 / 2) = 1 / 2) :
    middles D (fun k => innerStrip (contactStrip c (F (j k))) (σ k)) = {x} := by
  obtain ⟨e, p, hD, hx, hp⟩ := h
  have hj' : (range (e.symm ∘ j))ᶜ.Subsingleton := by
    rw [range_comp, ← image_compl_eq e.symm.bijective]
    exact hj.image _
  have hi' : ∀ i ∉ range (e.symm ∘ j), e i ∉ range j := fun i hi ⟨k, hk⟩ => hi ⟨k, by simp [hk]⟩
  simpa using hD.middles_eq hx hp hj' (fun i hi => (hD.range_inter_range hH (hadd _ (hi' i hi))
    (hone _ (hi' i hi))).le) hσ

/-- **The common inner page.**  After a half twist in a box off the closure of an inner page, this
is an inner page of the new book, for old strips with other parameters near their ends and new
strips in the box. -/
theorem IsInnerPage.of_halfTwist (hQ : IsInnerPage L ρ (fun i => contactStrip c (F i)) id σ Q)
    (hc : |c| < 1 / 4) (hβ : ∀ i, β ≤ crossShift c (σ i 0) ∧ crossShift c (σ i 1) ≤ 1 - β)
    (hs : IsBookFunction L (fun x => -(Complex.exp (θ * Complex.I) * ρ x)) s)
    (hΦ : IsTwistBox o s Φ ε) (h : IsTwist 1 ε χ a) (hθ : |θ| + ε < Real.pi)
    (hd : Disjoint (closure Q) (Φ '' box ε)) (hL' : L'.carrier = {x | twist χ a s Φ ε x = 0})
    (hj : Injective j) (hq : ∀ i, StrictMono (q i) ∧ q i 0 = 0 ∧ q i 1 = 1 ∧
      ∀ s ∈ Icc β (1 - β), q i s = s)
    (hF : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F' (j i) p = F i (q i p.1, p.2))
    (hF' : ∀ i ∉ range j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F' i p ∈ Φ '' box ε) :
    IsInnerPage L' (pageFunction θ fun x => twist χ a s Φ ε x / (‖twist χ a s Φ ε x‖ : ℂ))
      (fun i => contactStrip c (F' i)) j σ Q ∧
    ∀ i, EqOn (innerStrip (contactStrip c (F' (j i))) (σ i))
      (innerStrip (contactStrip c (F i)) (σ i)) closedStrip := by
  have hσ : ∀ i, σ i 0 ∈ Icc (0 : ℝ) 1 ∧ σ i 1 ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨(hQ.isStripChange i).mapsTo (by simp), (hQ.isStripChange i).mapsTo (by simp)⟩
  have hτ := fun i => exists_contactStrip_eq (M := M) hc ((hq i).1.strictMonoOn (Icc 0 1))
    (fun s hs => ⟨(hq i).2.1.symm.le.trans ((hq i).1.monotone hs.1),
      ((hq i).1.monotone hs.2).trans (hq i).2.2.1.le⟩) (hσ i).1 (hσ i).2
    fun s hs => (hq i).2.2.2 s ⟨(hβ i).1.trans hs.1, hs.2.trans (hβ i).2⟩
  choose τ hτ1 hτ2 hτ3 hτ4 using hτ
  have hτF := fun i => hτ4 i (F i) (F' (j i)) (hF i)
  have hz : ∀ x, twist χ a s Φ ε x = 0 ↔ x ∈ ⋃ i, range (L' i) := fun x => by
    rw [show (⋃ i, range (L' i)) = L'.carrier from rfl, hL']
    rfl
  refine ⟨hQ.of_twist hΦ h hθ hd hs.eq_zero_iff hz hs.closedPage_eq ?_ hj
    (fun i => ⟨τ i, hτ1 i, hτ2 i, hτ3 i, hτF i⟩) fun i hi p hp hx => ?_, fun i => ?_⟩
  · rw [closedPage_eq_pageFunction, ← hL']
    rfl
  · have h1 := contactStrip_coord_mem hc hp
    exact disjoint_left.1 hd hx
      (hF' i hi _ ⟨h1.1, Icc_subset_Icc (by norm_num) (by norm_num) h1.2⟩)
  · exact innerStrip_eqOn (hQ.isStripChange i) (hτ3 i) (hτF i)

end FurtherProofs.ContactClass
