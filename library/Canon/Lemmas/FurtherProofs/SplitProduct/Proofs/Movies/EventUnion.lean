/-
The drawings of an event beside a far still link.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.JointStates
import Canon.Lemmas.FurtherProofs.SplitProduct.JoinMap
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.FarUnion
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.UnionDrawing

/-!
# The two unions of an event with a far still link

Two drawings whose placements differ inside a disc alone, with everything right of the axis, have
beside every link far to the left drawings of the unions whose placements differ inside the disc
alone and agree there with the given ones.

## Main definitions

* `FurtherProofs.SplitProduct.Beside.ActsOnRight`: a chain map that is one map on the right
  factor and the identity on the left one.

## Main results

* `FurtherProofs.SplitProduct.exists_eventUnion`: **the unions of an event.**
-/

open Set GlFoam FoamCat Knot FloerLinks Lasagna.GlTwo
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The chain map `G` keeps the states of the still diagram and is `F` on the right factor of
joins. -/
def Beside.ActsOnRight {N : ℕ} {D D₁ D₂ E₁ E₂ : DrawnDiagram} (B : Beside D D₁ D₂)
    (B' : Beside D E₁ E₂) {d : ℤ} (F : GradedChainMap N D₁ E₁ d)
    (G : GradedChainMap N D₂ E₂ d) : Prop :=
  (∀ (r u : D.State) r' u', u ≠ r → G.component (B.joint (r, r')) (B'.joint (u, u')) = 0) ∧
    ∀ (r : D.State) r' u x y,
      G.component (B.joint (r, r')) (B'.joint (r, u))
          (joinMap (B.webUnion r r') (D.hasIntegralSplitting_resolution N r)
            (D₁.hasIntegralSplitting_resolution N r') x y) =
        joinMap (B'.webUnion r u) (D.hasIntegralSplitting_resolution N r)
          (E₁.hasIntegralSplitting_resolution N u) x (F.component r' u y)

variable {Y Y' : DrawnLink} {U : Set (ℝ × ℝ)}

/-- The drawings of the two ends of an event beside `X`. -/
structure EventUnion (Y Y' : DrawnLink) (U : Set (ℝ × ℝ)) (X : DrawnLink) where
  /-- The two links before are disjoint. -/
  disjointFirst : ∀ i j s t, X.link i s ≠ Y.link j t
  /-- The two links after are disjoint. -/
  disjointLast : ∀ i j s t, X.link i s ≠ Y'.link j t
  /-- The union before. -/
  first : SameLink.Drawing (X.link.append Y.link disjointFirst)
  /-- The union after. -/
  last : SameLink.Drawing (X.link.append Y'.link disjointLast)
  /-- It is drawn side by side. -/
  besideFirst : IsBeside X Y first.toDrawnLink
  /-- It is drawn side by side. -/
  besideLast : IsBeside X Y' last.toDrawnLink
  /-- The placements agree outside the disc. -/
  eqOn_outside : EqOn first.chart last.chart (interior U)ᶜ
  /-- On the disc they are the given ones. -/
  eqOn_first : EqOn first.chart Y.chart U
  /-- On the disc they are the given ones. -/
  eqOn_last : EqOn last.chart Y'.chart U

/-- The disc has the same shadow in the union. -/
theorem EventUnion.image_disc {X : DrawnLink} (Z : EventUnion Y Y' U X) :
    Z.first.chart '' U = Y.chart '' U :=
  Z.eqOn_first.image_eq

/-- The union of the event and the still link. -/
theorem EventUnion.exists_cobordism {X : DrawnLink} (Z : EventUnion Y Y' U X)
    (E : LinkCobordism Y.link Y'.link) {b : ℝ} (hX : ∀ x ∈ X.link.carrier, x 0 < b)
    (hE : ∀ p ∈ E.carrier, b < p.1 0) :
    ∃ T : LinkCobordism Z.first.toDrawnLink.link Z.last.toDrawnLink.link,
      IsUnionOf (L := ⟨_, X.link⟩) (L' := ⟨_, X.link⟩) (K := ⟨_, Y.link⟩) (K' := ⟨_, Y'.link⟩)
        (U := ⟨_, Z.first.toDrawnLink.link⟩) (U' := ⟨_, Z.last.toDrawnLink.link⟩) T
        (LinkCobordism.cylinder X.link) E := by
  obtain ⟨h₀, h₁⟩ := ends_subset (L := ⟨_, Y.link⟩) (L' := ⟨_, Y'.link⟩)
    (P := fun x => b < x 0) hE
  exact exists_isUnionOf (L := ⟨_, X.link⟩) (L' := ⟨_, X.link⟩) (K := ⟨_, Y.link⟩)
    (K' := ⟨_, Y'.link⟩) (LinkCobordism.cylinder X.link) E (c := b)
    (cylinder_lt (L := ⟨_, X.link⟩) hX) hE ⟨b, hX, h₀⟩ ⟨b, hX, h₁⟩

/-- **The unions of an event with far still links.** -/
theorem exists_eventUnion (hU : IsCompact U)
    (hpos : ∀ p ∈ diagramSupport Y.diagram ∪ diagramSupport Y'.diagram ∪ U, 0 < p.1)
    (heq : EqOn Y.chart Y'.chart (interior U)ᶜ) :
    ∃ b : ℝ, (∀ p ∈ U, b < (Y.chart p).1) ∧
      ∀ X : DrawnLink, (∀ x ∈ X.link.carrier, x 0 < b) → (∀ e, (X.diagram.tail e).1 < 0) →
        Nonempty (EventUnion Y Y' U X) := by
  have hsupp : ∀ Z : DrawnLink, IsCompact (diagramSupport Z.diagram) := fun Z =>
    isCompact_iUnion fun e => by
      rw [segment_eq_image_lineMap]; exact isCompact_Icc.image (by fun_prop)
  set K := diagramSupport Y.diagram ∪ diagramSupport Y'.diagram ∪ U with hKdef
  have hK : IsCompact K := ((hsupp Y).union (hsupp Y')).union hU
  obtain ⟨c₁, hc₁⟩ := (hK.image (f := fun p => (Y.chart p).1) (by fun_prop)).bddBelow
  obtain ⟨c₂, hc₂⟩ := (hK.image (f := fun p => (Y'.chart p).1) (by fun_prop)).bddBelow
  set b := min c₁ c₂ - 1
  have hbK : ∀ p ∈ K, b < (Y.chart p).1 := fun p hp => (sub_one_lt _).trans_le
    ((min_le_left c₁ c₂).trans (hc₁ (mem_image_of_mem _ hp)))
  have hbK' : ∀ p ∈ K, b < (Y'.chart p).1 := fun p hp => (sub_one_lt _).trans_le
    ((min_le_right c₁ c₂).trans (hc₂ (mem_image_of_mem _ hp)))
  refine ⟨b, fun p hp => hbK p (.inr hp), fun X hX hXd => ?_⟩
  have hlink : ∀ (Z : DrawnLink), (∀ p ∈ diagramSupport Z.diagram, b < (Z.chart p).1) →
      ∀ x ∈ Z.link.carrier, b < x 0 := fun Z hZ x hx => by
    obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨-, -, comp, u, hu, -, hall, -⟩ := Z.draws
    obtain ⟨e, s, hs, he⟩ := hall i θ
    rw [he]
    refine (hZ _ (mem_iUnion.2 ⟨e, ?_⟩)).trans_eq (congrArg Prod.fst ((hu e).2.2 s hs)).symm
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ hs
  have hYb := hlink Y fun p hp => hbK p (.inl (.inl hp))
  have hY'b := hlink Y' fun p hp => hbK' p (.inl (.inr hp))
  have hneg : ∀ p ∈ diagramSupport X.diagram, p.1 < 0 := fun p hp =>
    support_subset_of_tail (H := {q | q.1 < 0})
      (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0) hXd hp
  obtain ⟨h, hh, hhX, hhK⟩ := exists_far_chart X Y.draws.1 hK (fun p hp => hpos p hp) hneg hX hbK
  -- the placement after is the one before, changed inside the disc alone
  set h' := h.trans (Y.chart.symm.trans Y'.chart) with hh'def
  have hh' : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = h' x := by
    obtain ⟨θ, hθ⟩ := Y.draws.1
    obtain ⟨φ, hφ⟩ := hh
    obtain ⟨χ, hχ⟩ := SameLink.exists_isotopy_trans_symm Y'.draws.1 θ
    refine ⟨PlaneBends.transIsotopy φ χ, fun x => ?_⟩
    rw [PlaneBends.transIsotopy_one, hχ, hφ, show θ.toFun 1 = Y.chart from Homeomorph.ext hθ]
    rfl
  have hout : EqOn h h' (interior U)ᶜ := fun p hp => by
    have hq : Y.chart.symm (h p) ∉ interior U := fun hq => hp <| by
      have e := hhK (show Y.chart.symm (h p) ∈ K from .inr (interior_subset hq))
      rw [Y.chart.apply_symm_apply] at e
      exact h.injective e ▸ hq
    show h p = Y'.chart (Y.chart.symm (h p))
    rw [← heq hq, Y.chart.apply_symm_apply]
  have hK' : EqOn h' Y'.chart K := fun p hp => by
    show Y'.chart (Y.chart.symm (h p)) = Y'.chart p
    rw [hhK hp, Y.chart.symm_apply_apply]
  have hh'X : EqOn h' X.chart (diagramSupport X.diagram) := fun p hp =>
    (hout fun hpU => lt_asymm (hneg p hp) (hpos p (.inr (interior_subset hpU)))).symm.trans (hhX hp)
  have hs : IsSeparated ⟨_, X.link⟩ ⟨_, Y.link⟩ := ⟨b, hX, hYb⟩
  have hs' : IsSeparated ⟨_, X.link⟩ ⟨_, Y'.link⟩ := ⟨b, hX, hY'b⟩
  have hY : ∀ e, 0 < (Y.diagram.tail e).1 := fun e =>
    hpos _ (.inl (.inl (mem_iUnion.2 ⟨e, left_mem_segment ℝ _ _⟩)))
  have hY' : ∀ e, 0 < (Y'.diagram.tail e).1 := fun e =>
    hpos _ (.inl (.inr (mem_iUnion.2 ⟨e, left_mem_segment ℝ _ _⟩)))
  obtain ⟨a, ha, hac⟩ := exists_isBeside_chart hs.disjoint hs hXd hY hh hhX
    (hhK.mono fun p hp => .inl (.inl hp))
  obtain ⟨a', ha', hac'⟩ := exists_isBeside_chart hs'.disjoint hs' hXd hY' hh' hh'X
    (hK'.mono fun p hp => .inl (.inr hp))
  exact ⟨⟨hs.disjoint, hs'.disjoint, a, a', ha, ha',
    by rw [hac, hac']; exact hout,
    by rw [hac]; exact hhK.mono fun p hp => .inr hp,
    by rw [hac']; exact hK'.mono fun p hp => .inr hp⟩⟩

end FurtherProofs.SplitProduct

end
