/-
The first stage of a slide of a β-circle.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Represents
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.ThreeCrossings
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.CappedPants
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidePants

/-!
# The first stage of a slide

Fingers lead from the β-circles of a diagram to a full stage, and they are isotopies on the side of
the diagram in the capped surface.  The pants of a slide of a β-circle lie on this side.  Their
inside is open and connected and misses the β-circles and the outer rim, and both circles are limits
of it.

## Main results

* `FurtherProofs.BorderedNice.IsFreeSystem.exists_isIsotopicToIdIn`: fingers are isotopies.
* `FurtherProofs.BorderedSlides.exists_isFull_betaFamily`: the full stage.
* `FurtherProofs.BorderedSlides.IsSlidePants.disjoint_capped`: the pants off the two circles.
* `FurtherProofs.BorderedSlides.IsSlidePants.range_subset_closure`: the two circles are limits of
  the inside.
-/

open scoped Manifold ContDiff
open Set Metric BorderedFloer BorderedFloer.Gluing FloerAnalysis
open Manifold3 (circleSet)
open FloerAnalysis.HS (PantsShape roundCircle)
open FurtherProofs.BorderedGlue (mem_source_of_notMem_closure)

noncomputable section

namespace FurtherProofs.BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H}
  {b₀ b : Fin H.genus → Circle → Capped C H}

/-- **Fingers are isotopies** on the side of the diagram. -/
theorem IsFreeSystem.exists_isIsotopicToIdIn (hb : IsFreeSystem γ b₀ b) :
    ∃ φ : Capped C H → Capped C H, Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ ∧
      b = fun l => φ ∘ b₀ l := by
  refine hb.reached.rec ⟨id, .id, rfl⟩ ?_
  rintro b₁ b₂ - ⟨c, Φ, K, -, -, hco, -, hK, hKc, hΦ, hΦ0, hout, hb₂⟩ ⟨φ, hφ, rfl⟩
  exact ⟨Φ 1 ∘ φ, Canon.IsIsotopicToIdIn.comp ⟨Φ, hΦ, Canon.contMDiff_symm_family Φ hΦ, hΦ0, rfl,
    K, hK, hKc.trans hco, hout⟩ hφ, funext hb₂⟩

end FurtherProofs.BorderedNice

namespace FurtherProofs.BorderedSlides

open FurtherProofs.BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} (C : AnalyticBorderedDiagram Z.reverse)
  (H : AnalyticBorderedDiagram Z)

/-- **A full stage** that an isotopy reaches from the β-circles, with three crossings of the circle
`i`. -/
theorem exists_isFull_betaFamily (hk : 0 < k) (i : Fin H.genus) :
    ∃ (γ : Fin C.genus → Circle → Capped C H) (n : ℕ) (w : Fin n → Capped C H)
      (φ : Capped C H → Capped C H), Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ ∧
        IsFull γ w (betaFamily C H) (fun l => φ ∘ betaFamily C H l) ∧
        2 < (range (φ ∘ betaFamily C H i) ∩ circleSet (lowerCircle C H)).encard := by
  obtain ⟨γ, hγ⟩ := exists_isCapSystem C H hk
  obtain ⟨b₁, hb₁, hc⟩ := (isFreeSystem_betaFamily hγ).exists_isCrossed
  obtain ⟨n, w, hw⟩ := hb₁.exists_isCapBase hc
  obtain ⟨b, hb⟩ := exists_isFull hb₁ hc hw
  obtain ⟨φ, hφ, rfl⟩ := hb.isFreeSystem.exists_isIsotopicToIdIn
  exact ⟨γ, n, w, hb.exists_three_crossings hφ i⟩

namespace IsSlidePants

variable {H} {i j : Fin H.genus} {p : PantsShape} {ψ : ℂ → H.Surface} {O X : Set ℂ}
  (hp : IsSlidePants H i j p ψ O)
include hp

omit hp in
/-- The pants with a smaller outer circle. -/
theorem shrink (hp : IsSlidePants H i j p ψ O) {q : PantsShape} (hq : q.pants ⊆ p.pants)
    (h₁ : q.oldLeft = p.oldLeft) (h₂ : q.oldRight = p.oldRight) (h₃ : q.keptLeft = p.keptLeft)
    (h₄ : q.keptRight = p.keptRight) : IsSlidePants H i j q ψ O where
  ne := hp.ne
  isDisc := hp.isDisc
  subset := hq.trans hp.subset
  old := h₁ ▸ h₂ ▸ hp.old
  kept := h₃ ▸ h₄ ▸ hp.kept
  disjoint l hi hj := (hp.disjoint l hi hj).mono_left (image_mono hq)
  disjoint_chart := hp.disjoint_chart.mono_left (image_mono hq)

/-- The pants are on the side of the diagram. -/
theorem capped_subset_outer : right C H '' (ψ '' p.pants) ⊆ outer C H := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact right_mem_outer C fun h => disjoint_left.1 hp.disjoint_chart (mem_image_of_mem ψ hz) h

/-- Closed parts of the pants are compact. -/
theorem isCompact_capped (hX : IsClosed X) (hXp : X ⊆ p.pants) :
    IsCompact (right C H '' (ψ '' X)) := by
  obtain ⟨O', hf, hpO', -, -⟩ := exists_isDisc_right C hp.isDisc hp.subset hp.disjoint_chart
  rw [← image_comp]
  exact (p.isCompact_pants.of_isClosed_subset hX hXp).image_of_continuousOn
    (hf.contMDiffOn.continuousOn.mono (hXp.trans hpO'))

/-- The inside of the pants is open. -/
theorem isOpen_capped : IsOpen (right C H '' (ψ '' openPants p)) := by
  obtain ⟨O', hf, hpO', -, -⟩ := exists_isDisc_right C hp.isDisc hp.subset hp.disjoint_chart
  rw [← image_comp]
  exact hf.isOpen_image (isOpen_openPants p) ((openPants_subset p).trans hpO')

/-- The inside of the pants is connected. -/
theorem isPreconnected_capped : IsPreconnected (right C H '' (ψ '' openPants p)) := by
  obtain ⟨O', hf, hpO', -, -⟩ := exists_isDisc_right C hp.isDisc hp.subset hp.disjoint_chart
  rw [← image_comp]
  exact (isPreconnected_openPants p).image _
    (hf.contMDiffOn.continuousOn.mono ((openPants_subset p).trans hpO'))

/-- The parts of the pants off the two circles miss all β-circles. -/
theorem disjoint_capped (hXp : X ⊆ p.pants) (hi : Disjoint X (roundCircle p.oldLeft p.oldRight))
    (hj : Disjoint X (roundCircle p.keptLeft p.keptRight)) (l : Fin H.genus) :
    Disjoint (right C H '' (ψ '' X)) (range (betaFamily C H l)) := by
  obtain ⟨O', hf, hpO', hO', hav⟩ := exists_isDisc_right C hp.isDisc hp.subset hp.disjoint_chart
  rw [disjoint_left]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨t, ht⟩
  have hβ : H.beta l t = ψ x := (right C H).injOn (outside_subset_source C H (beta_mem_compl l t))
    (mem_source_of_notMem_closure C H (hav x (hpO' (hXp hx)))) ht
  have hrim : ∀ {a b : ℝ} {m : Fin H.genus}, ψ '' roundCircle a b = range (H.beta m) →
      roundCircle a b ⊆ p.pants → Disjoint X (roundCircle a b) → l ≠ m := by
    rintro a b m h hab hX rfl
    obtain ⟨z, hz, he⟩ := h.symm.subset (mem_range_self t)
    exact disjoint_left.1 hX hx
      (hp.isDisc.injOn (hp.subset (hab hz)) (hp.subset (hXp hx)) (he.trans hβ) ▸ hz)
  exact disjoint_left.1 (hp.disjoint l (hrim hp.old (fun _ hz => (mem_pants_of_mem_old hz).1) hi)
    (hrim hp.kept (fun _ hz => (mem_pants_of_mem_kept hz).1) hj)) (mem_image_of_mem ψ (hXp hx))
      ⟨t, hβ⟩

/-- **The two circles are limits of the inside of the pants.** -/
theorem range_subset_closure :
    range (betaFamily C H i) ∪ range (betaFamily C H j) ⊆
      closure (right C H '' (ψ '' openPants p)) := by
  obtain ⟨O', hf, hpO', -, -⟩ := exists_isDisc_right C hp.isDisc hp.subset hp.disjoint_chart
  have hrim : ∀ {a b : ℝ} {m : Fin H.genus}, ψ '' roundCircle a b = range (H.beta m) →
      roundCircle a b ⊆ p.pants → roundCircle a b ⊆ closure (openPants p) →
        range (betaFamily C H m) ⊆ closure (right C H '' (ψ '' openPants p)) := by
    intro a b m h hab hcl
    rw [betaFamily, range_comp, ← h, ← image_comp, ← image_comp]
    rintro _ ⟨z, hz, rfl⟩
    exact (hf.contMDiffOn.continuousOn.continuousAt
      (hf.isOpen.mem_nhds (hpO' (hab hz)))).continuousWithinAt.mem_closure_image (hcl hz)
  have hcl := subset_closure_openPants p
  exact union_subset
    (hrim hp.old (fun _ hz => (mem_pants_of_mem_old hz).1) (subset_union_left.trans hcl))
    (hrim hp.kept (fun _ hz => (mem_pants_of_mem_kept hz).1) (subset_union_right.trans hcl))

end IsSlidePants

end FurtherProofs.BorderedSlides

end
