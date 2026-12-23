/-
Comparisons of two pairs of drawings that differ alike outside a disc.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FurtherProofs.OuterPassing.Proofs.Crossings

/-!
# Renumberings of crossings inside and outside a disc

Two drawings of a link with one tangle in a disc, whose transition keeps the crossing points
there, are compared by a renumbering that shifts the crossings in the disc.  If two more drawings,
of another link, are placed alike outside the disc, the two transitions are one.

## Main definitions

* `FloerLinks.OuterPassing.IsPassing`: two pairs of drawings redrawn alike outside a disc.

## Main results

* `FloerLinks.OuterPassing.renumbering_inner`: crossings inside are shifted.
* `FloerLinks.OuterPassing.IsPassing.transition_eq`: **the transitions are one.**
-/

open Set GlFoam FoamCat
open FloerLinks.SameLink FloerLinks.TraceMatching FloerLinks.LocalMaps

noncomputable section

namespace FloerLinks.OuterPassing

/-- Two pairs of drawings of two links are redrawn alike outside a disc: each pair agrees outside
it, the drawings of one link are one tangle in it, placed by one chart, and the charts of a pair
agree off its interior. -/
structure IsPassing {L L' : Canon.Link} (A A₁ : Drawn L) (A' A₁' : Drawn L') (U : Set (ℝ × ℝ))
    (m m₁ : ℕ) : Prop where
  agree : AgreeOutside A.diagram A'.diagram U m
  agree₁ : AgreeOutside A₁.diagram A₁'.diagram U m₁
  inside : SameInside A.diagram A₁.diagram U m m₁
  inside' : SameInside A'.diagram A₁'.diagram U m m₁
  chart : EqOn A.chart A₁.chart U
  chart' : EqOn A'.chart A₁'.chart U
  outer : EqOn A.chart A'.chart (interior U)ᶜ
  outer₁ : EqOn A₁.chart A₁'.chart (interior U)ᶜ

namespace IsPassing

variable {L L' : Canon.Link} {A A₁ : Drawn L} {A' A₁' : Drawn L'} {U : Set (ℝ × ℝ)} {m m₁ : ℕ}

theorem strictConvex (h : IsPassing A A₁ A' A₁' U m m₁) : StrictConvex ℝ U := h.agree.1

theorem fits (h : IsPassing A A₁ A' A₁' U m m₁) : FitsDisc A.diagram U m :=
  h.agree.2.2.2.2.2.1

theorem fits' (h : IsPassing A A₁ A' A₁' U m m₁) : FitsDisc A'.diagram U m :=
  h.agree.2.2.2.2.2.2.1

end IsPassing

variable {N : ℕ} {L : Canon.Link} {A B : Drawn L} {U : Set (ℝ × ℝ)}

/-- Where the charts agree the transition is the identity. -/
theorem transition_apply (hch : EqOn A.chart B.chart U) {x : ℝ × ℝ} (hx : x ∈ U) :
    A.chart.trans B.chart.symm x = x :=
  (B.chart.symm_apply_eq).2 (hch hx)

/-- The crossing point of a crossing in the disc is in the disc. -/
theorem mem_of_isCrossPoint {D : DrawnDiagram} {m : ℕ} (hU : Convex ℝ U) (hD : FitsDisc D U m)
    {c : Fin D.numCrossings} (hc : m ≤ (c : ℕ)) {p : ℝ × ℝ}
    (hp : Placement.IsCrossPoint D c p) : p ∈ U :=
  hU.segment_subset (hD.2.2.2 c hc).1.1 (hD.2.2.2 c hc).1.2 hp.1

/-- Crossings with the same corners have the same crossing points. -/
theorem isCrossPoint_congr {D E : DrawnDiagram} {c : Fin D.numCrossings}
    {c' : Fin E.numCrossings}
    (h : D.tail (D.overEdge c) = E.tail (E.overEdge c') ∧
      D.head (D.overEdge c) = E.head (E.overEdge c') ∧
      D.tail (D.underEdge c) = E.tail (E.underEdge c') ∧
      D.head (D.underEdge c) = E.head (E.underEdge c')) {p : ℝ × ℝ}
    (hp : Placement.IsCrossPoint D c p) : Placement.IsCrossPoint E c' p := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  unfold Placement.IsCrossPoint at hp ⊢
  rwa [← h₁, ← h₂, ← h₃, ← h₄]

variable {m m₁ : ℕ} {ω : PlaneIsotopy}
  {σ : Fin A.diagram.numCrossings ≃ Fin B.diagram.numCrossings}
  {F : GradedChainMap N A.diagram B.diagram 0}

/-- **Crossings inside are shifted.** -/
theorem renumbering_inner (hs : SameInside A.diagram B.diagram U m m₁)
    (hstay : ∀ c : Fin A.diagram.numCrossings, m ≤ (c : ℕ) → ∀ p,
      Placement.IsCrossPoint A.diagram c p → A.chart.trans B.chart.symm p = p)
    (hF : IsTraceMap ω σ F) (hω : Follows A B ω) {c : Fin A.diagram.numCrossings}
    (hc : m ≤ (c : ℕ)) : (σ c : ℕ) + m = c + m₁ := by
  obtain ⟨-, hn, hcorner⟩ := hs
  let c' : Fin B.diagram.numCrossings := ⟨c + m₁ - m, by have := c.2; omega⟩
  have hc' : (c : ℕ) + m₁ = c' + m := by simp only [c']; omega
  obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint c
  have h := isCrossPoint_of_follows hF hω hp
  rw [hstay c hc p hp] at h
  rw [Placement.crossPoint_injective h (isCrossPoint_congr (hcorner c c' hc hc') hp)]
  omega

namespace IsPassing

variable {L L' : Canon.Link} {A A₁ : Drawn L} {A' A₁' : Drawn L'}

/-- The two transitions are one. -/
theorem transition_eq (h : IsPassing A A₁ A' A₁' U m m₁) (x : ℝ × ℝ) :
    A'.chart.trans A₁'.chart.symm x = A.chart.trans A₁.chart.symm x := by
  by_cases hx : x ∈ interior U
  · rw [transition_apply h.chart (interior_subset hx),
      transition_apply h.chart' (interior_subset hx)]
  set y := A.chart.trans A₁.chart.symm x with hy
  have hyU : y ∉ interior U := fun hyU => hx <| by
    have e := transition_apply h.chart (interior_subset hyU)
    rw [hy] at e hyU
    exact ((A.chart.trans A₁.chart.symm).injective e).symm ▸ hyU
  refine (A₁'.chart.symm_apply_eq).2 ?_
  show A'.chart x = A₁'.chart y
  rw [← h.outer hx, ← h.outer₁ hyU, hy]
  exact (A₁.chart.apply_symm_apply _).symm

end IsPassing

end FloerLinks.OuterPassing
