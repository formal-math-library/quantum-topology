/-
Two pairs of drawings that are changed alike outside a disc, along free arcs inside it.
-/
import Canon.FoamCategories.Ball.Proofs.DiscTransition
import Canon.Lemmas.FurtherProofs.OuterPassing.Proofs.Renumbering

/-!
# Changes alike outside a disc

Two pairs of drawings agree outside a disc and have the same tangles in it, but the charts of a
tangle before and after the change need not agree on the disc: the passage from the one to the
other only keeps the crossing points there and moves the other points along their free arcs.
Outside, the passages of the two pairs are one, and every free point off the disc after the change
is on a free arc, common to both, that comes from a point off the disc before it.

Redrawings with one chart on the disc are of this kind.

## Main definitions

* `FloerLinks.OuterPassing.IsAlike`: the changes.

## Main results

* `FloerLinks.OuterPassing.IsPassing.isAlike`: redrawings with one chart on the disc are alike.
-/

open Set GlFoam FoamCat
open FloerLinks.SameLink FloerLinks.TraceMatching FloerLinks.LocalMaps

noncomputable section

namespace FloerLinks.OuterPassing

/-- Two pairs of drawings of two links are changed alike outside a disc, the passages between the
charts keeping crossing points and free arcs inside it. -/
structure IsAlike {L L' : Canon.Link} (A A₁ : Drawn L) (A' A₁' : Drawn L') (U : Set (ℝ × ℝ))
    (m m₁ : ℕ) : Prop where
  /-- The first pair agrees outside. -/
  agree : AgreeOutside A.diagram A'.diagram U m
  /-- So does the second. -/
  agree₁ : AgreeOutside A₁.diagram A₁'.diagram U m₁
  /-- The first link has one tangle in the disc. -/
  inside : SameInside A.diagram A₁.diagram U m m₁
  /-- So has the second. -/
  inside' : SameInside A'.diagram A₁'.diagram U m m₁
  /-- The crossing points in the disc stay. -/
  crossPoint : ∀ c : Fin A.diagram.numCrossings, m ≤ (c : ℕ) → ∀ p,
    Placement.IsCrossPoint A.diagram c p → A.chart.trans A₁.chart.symm p = p
  /-- Also for the second link. -/
  crossPoint' : ∀ c : Fin A'.diagram.numCrossings, m ≤ (c : ℕ) → ∀ p,
    Placement.IsCrossPoint A'.diagram c p → A'.chart.trans A₁'.chart.symm p = p
  /-- The free points in the disc stay on their free arcs. -/
  joined : ∀ x ∈ freeSupport A.diagram, x ∈ U →
    JoinedIn (freeSupport A₁.diagram) (A.chart.trans A₁.chart.symm x) x
  /-- Also for the second link. -/
  joined' : ∀ x ∈ freeSupport A'.diagram, x ∈ U →
    JoinedIn (freeSupport A₁'.diagram) (A'.chart.trans A₁'.chart.symm x) x
  /-- Off the interior the two passages are one. -/
  outer : EqOn (A.chart.trans A₁.chart.symm) (A'.chart.trans A₁'.chart.symm) (interior U)ᶜ
  /-- A free point off the disc afterwards comes from one off the disc, along common free arcs. -/
  cover : ∀ y ∈ freeSupport A₁.diagram, y ∉ U → ∃ z ∈ freeSupport A.diagram, z ∉ U ∧
    JoinedIn (freeSupport A₁.diagram) (A.chart.trans A₁.chart.symm z) y ∧
    JoinedIn (freeSupport A₁'.diagram) (A.chart.trans A₁.chart.symm z) y

variable {L L' : Canon.Link} {A A₁ : Drawn L} {A' A₁' : Drawn L'} {U : Set (ℝ × ℝ)} {m m₁ : ℕ}

/-- Redrawings with one chart on the disc are alike. -/
theorem IsPassing.isAlike (h : IsPassing A A₁ A' A₁' U m m₁) : IsAlike A A₁ A' A₁' U m m₁ where
  agree := h.agree
  agree₁ := h.agree₁
  inside := h.inside
  inside' := h.inside'
  crossPoint c hc p hp :=
    transition_apply h.chart (mem_of_isCrossPoint h.strictConvex.convex h.fits hc hp)
  crossPoint' c hc p hp :=
    transition_apply h.chart' (mem_of_isCrossPoint h.strictConvex.convex h.fits' hc hp)
  joined x hx hxU := by
    have hmem : A.chart.trans A₁.chart.symm x ∈ freeSupport A₁.diagram :=
      (image_freeSupport A A₁).subset ⟨x, hx, rfl⟩
    rw [transition_apply h.chart hxU] at hmem ⊢
    exact .refl hmem
  joined' x hx hxU := by
    have hmem : A'.chart.trans A₁'.chart.symm x ∈ freeSupport A₁'.diagram :=
      (image_freeSupport A' A₁').subset ⟨x, hx, rfl⟩
    rw [transition_apply h.chart' hxU] at hmem ⊢
    exact .refl hmem
  outer x _ := (h.transition_eq x).symm
  cover y hy hyU := by
    obtain ⟨z, hz, e⟩ := (image_freeSupport A A₁).superset hy
    refine ⟨z, hz, fun hzU => hyU ?_, ?_, ?_⟩
    · rwa [← e, transition_apply h.chart hzU]
    · rw [e]
      exact .refl hy
    · rw [e]
      exact .refl (mem_freeSupport_of_agreeOutside h.agree₁ hy hyU)

end FloerLinks.OuterPassing

end
