/-
Diagrams of two open books with a common ribbon are related.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.DualLoops
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.RibbonExists
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RibbonPage
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.RelatedBooks
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.MarkedRelation

/-!
# Open books with a common ribbon

Let the pages of two open books have a common ribbon that crosses all strips of the second book, and
strips of the first book that agree with them near the ribbon.  Then diagrams of the two books with
the middles of these strips marked are related by every relation that follows the marks.

## Main results

* `FurtherProofs.ContactClass.exists_related_of_isRibbon`: books with a common ribbon.
* `FurtherProofs.ContactClass.IsStripBook.exists_related`: books with common loops.
-/

open Set Function Filter Topology ContactClass FarFloer.Contact FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **Open books with a common ribbon** have related diagrams. -/
theorem exists_related_of_isRibbon {n n' d d' : ℕ} (hd' : 0 < d') {L : Knot.Link (𝓡 3) M n}
    {L' : Knot.Link (𝓡 3) M n'} {T : Knot.Tube L} {T' : Knot.Tube L'} {ρ ρ' : M → ℂ} {δ δ' : ℝ}
    {F : Fin d → ℝ × ℝ → M} {F' : Fin d' → ℝ × ℝ → M} (hB : IsStripBook o T ρ δ F)
    (hB' : IsStripBook o T' ρ' δ' F') {r τ : ℝ} (hτ : 0 < τ) (hτr : τ < r / 8) (hr : r ≤ 1 / 4)
    {j : Fin d' → Fin d} (hj : Injective j)
    (hFF' : ∀ i, ∀ p ∈ Icc (1 / 2 - r) (1 / 2 + r) ×ˢ Icc (-r) r, F (j i) p = F' i p) {Q A : Set M}
    (hQ : IsRibbon L ρ F j r τ Q) (hQ' : IsRibbon L' ρ' F' id r τ Q)
    (hA : IsCommonPiece L ρ L' ρ' A) (hQA : closure Q ⊆ A) {w : M} (hw : w ∈ Q)
    {s : Manifold.VectorFieldClass (𝓡 3) M} :
    ∃ η > 0, ∀ c : ℝ, |c| < η → ∀ {R : FloerVertex (reversedBased o w) Flavour.hat s →
        (Fin d' → M) → FloerVertex (reversedBased o w) Flavour.hat s → (Fin d' → M) → Prop}
      (_ : FollowsMarks R) {v v' : FloerVertex (reversedBased o w) Flavour.hat s}
      {H H' : ℝ → M ≃ₜ M} {x : v.diagram.Generator} {x' : v'.diagram.Generator},
      IsPageTurn L ρ H → IsPageTurn L' ρ' H' → IsBookGenerator T ρ δ F H c v.diagram x →
        IsBookGenerator T' ρ' δ' F' H' c v'.diagram x' →
          R v (fun k => F (j k) (crossTime c, stripHeight c)) v'
            fun k => F' k (crossTime c, stripHeight c) := by
  have : Nonempty (Fin d') := Fin.pos_iff_nonempty.1 hd'
  obtain ⟨η, hη, h⟩ := exists_hasFreePage_of_isRibbon o (κ := Fin d') hτ hτr hr
  refine ⟨η, hη, fun c hc => ?_⟩
  obtain ⟨ν, hν, hν', hfree⟩ := h c hc
  intro R hR v v' H H' x x' hH hH' hx hx'
  have hbase : ∀ v : FloerVertex (reversedBased o w) Flavour.hat s,
      v.diagram.inclusion v.diagram.basepoint ∈ Q := fun v => v.inclusion_basepoint ▸ hw
  have h1 := hfree hj hB.isOpenBook hH hx hQ (hbase v)
  have h2 := hfree injective_id hB'.isOpenBook hH' hx' hQ' (hbase v')
  have h3 := hR.followsPage.of_isCommonPiece
    (h1.congr (G' := fun k w => F' k (ν w)) fun k w hw => (hFF' k _ (hν hw)).symm) h2
    hB.isOpenBook.1 hB.apply_tube hB'.isOpenBook.1 hB'.apply_tube
  obtain ⟨_, _, hD, -⟩ := hx
  obtain ⟨_, _, hD', -⟩ := hx'
  have h4 := h3 hD.upperBody_eq hD'.upperBody_eq hA hQA
  rw [hν'] at h4
  rwa [funext fun k => hFF' k _ (hν' ▸ hν (by norm_num [Contact.closedStrip]))]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A component of the rest of a page that comes to the binding is joined to it. -/
theorem exists_joined_of_closure {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {A : Set M}
    (hA : A ⊆ openPage L π) {x : M} (hx : x ∈ openPage L π \ A)
    (h : (closure (connectedComponentIn (openPage L π \ A) x) ∩ ⋃ i, range (L i)).Nonempty) :
    ∃ S ⊆ ((⋃ i, range (L i)) ∪ {q | π q = -1}) \ A, IsPreconnected S ∧ x ∈ S ∧
      (S ∩ ⋃ i, range (L i)).Nonempty := by
  obtain ⟨b, hb, hbL⟩ := h
  have hC := connectedComponentIn_subset (openPage L π \ A) x
  refine ⟨insert b (connectedComponentIn (openPage L π \ A) x), insert_subset ⟨.inl hbL, fun h =>
    (hA h).2 hbL⟩ fun y hy => ⟨.inr (hC hy).1.1, (hC hy).2⟩, ?_, .inr (mem_connectedComponentIn hx),
    b, mem_insert _ _, hbL⟩
  exact isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
    (insert_subset hb subset_closure)

/-- **Two open books with common loops.**  Loops at the basepoint are dual to the strips `F'` of the
second book.  They lie on the page of the first book too, with the same angle near them, and cross
some of its strips, which near the crossings are the strips `F'`, and no others.  Then at small
heights the diagrams of the two books with the middles of these strips are related. -/
theorem IsStripBook.exists_related {n n' d d' : ℕ} (hd' : 0 < d') {L : Knot.Link (𝓡 3) M n}
    {L' : Knot.Link (𝓡 3) M n'} {T : Knot.Tube L} {T' : Knot.Tube L'} {ρ ρ' : M → ℂ} {δ δ' : ℝ}
    {F : Fin d → ℝ × ℝ → M} {F' : Fin d' → ℝ × ℝ → M} (hB : IsStripBook o T ρ δ F)
    (hB' : IsStripBook o T' ρ' δ' F') {w : M} {g : Fin d' → ℝ → M} (hg : IsDualLoops ρ' L' F' w g)
    (hρ : ∀ᶠ x in 𝓝ˢ (⋃ i, g i '' Icc 0 1), x ∉ (⋃ i, range (L i)) ∧ ρ x = ρ' x)
    {j : Fin d' → Fin d} (hj : Injective j)
    (hgF : ∀ i k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      g i u = F k p → k = j i ∧ p.1 = 1 / 2)
    (hFF' : ∀ i, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), F (j i) p = F' i p)
    (hreach : ∀ x, ρ x = -1 → x ∉ ⋃ i, range (L i) → x ∉ ⋃ i, g i '' Icc 0 1 →
      ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (C ∩ ⋃ i, range (L i)).Nonempty ∧
        C ⊆ ((⋃ i, range (L i)) ∪ {q | ρ q = -1}) \ ⋃ i, g i '' Icc 0 1)
    {s : Manifold.VectorFieldClass (𝓡 3) M} :
    ∃ η > 0, ∀ c : ℝ, |c| < η → ∀ {R : FloerVertex (reversedBased o w) Flavour.hat s →
        (Fin d' → M) → FloerVertex (reversedBased o w) Flavour.hat s → (Fin d' → M) → Prop}
      (_ : FollowsMarks R) {v v' : FloerVertex (reversedBased o w) Flavour.hat s}
      {H H' : ℝ → M ≃ₜ M} {x : v.diagram.Generator} {x' : v'.diagram.Generator},
      IsPageTurn L ρ H → IsPageTurn L' ρ' H' → IsBookGenerator T ρ δ F H c v.diagram x →
        IsBookGenerator T' ρ' δ' F' H' c v'.diagram x' →
          R v (fun k => F (j k) (crossTime c, stripHeight c)) v'
            fun k => F' k (crossTime c, stripHeight c) := by
  have : Nonempty (Fin d') := Fin.pos_iff_nonempty.1 hd'
  have hP : IsPreconnected (openPage L ρ) := by
    simpa [openPage] using (FarFloer.Contact.isPathConnected_page hB.pos hB.isOpenBook.1
      hB.apply_tube (-1)).isConnected.isPreconnected
  have hP' : IsPreconnected (openPage L' ρ') := by
    simpa [openPage] using (FarFloer.Contact.isPathConnected_page hB'.pos hB'.isOpenBook.1
      hB'.apply_tube (-1)).isConnected.isPreconnected
  obtain ⟨r₀, hr₀, h0⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hFF')
  obtain ⟨r, τ, Q, A, U, m, hr, hτ, hτr, hQ', hQ, hgQ, hQA, hA, hAP, hU, hAU, hUL, hm, hmA, hm1,
    h1', h1⟩ := exists_isRibbon hB'.isOpenBook hB.isOpenBook hP' hP hB'.isStripSystem
      hB.isStripSystem hg hg.eq_of_mem_strip hρ hj hgF hFF' hreach
      (lt_min hr₀ (by norm_num : (0 : ℝ) < 1 / 4))
  rw [lt_min_iff] at hr
  have hAP' : A ⊆ openPage L ρ := fun x hx =>
    ⟨(hUL x (hAU hx)).2.trans (hAP hx).1, (hUL x (hAU hx)).1⟩
  have hL' : IsClosed (⋃ i, range (L' i)) := L'.isClosed_carrier
  refine exists_related_of_isRibbon hd' hB hB' hτ hτr hr.2.le hj (fun i p hp => ?_) hQ hQ'
    ⟨hA, hAP', hAP, ?_, ⟨U \ ⋃ i, range (L' i), m, hU.sdiff hL', fun x hx => ⟨hAU hx, (hAP hx).2⟩,
      hm.mono sdiff_subset, fun x hx => hmA x ⟨hx.1.1, ?_, hx.1.2⟩, fun x hx hx1 => ?_⟩,
      fun x hx => exists_joined_of_closure hAP' hx (h1 x hx).1,
      fun x hx => exists_joined_of_closure hAP hx (h1' x hx).1⟩ hQA
    (hgQ (mem_iUnion.2 ⟨⟨0, hd'⟩, 0, by simp, hg.apply_zero _⟩))
  · refine h0 p ?_ i
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    exact ⟨(abs_sub_le_iff.2 ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩).trans_lt hr.1,
      (abs_le.2 hp.2).trans_lt hr.1⟩
  · filter_upwards [hU.mem_nhdsSet.2 hAU] with x hx
    rw [(hUL x hx).2]
  · exact (hUL x hx.1.1).2.symm.trans hx.2.1
  · obtain ⟨v, hv, hv'⟩ := hm1 x hx hx1
    refine ⟨v, ?_, hv'⟩
    have h2 : ρ =ᶠ[𝓝 x] ρ' := by
      filter_upwards [hU.mem_nhds (hAU hx)] with y hy using (hUL y hy).2
    rw [h2.mfderiv_eq]
    exact hv

end FurtherProofs.ContactClass

end
