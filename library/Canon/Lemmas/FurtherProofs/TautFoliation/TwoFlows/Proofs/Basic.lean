/-
Two flows through the same discs.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.SharedSurface
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Branches
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Settles

/-!
# Two flows through the same discs

Two flows are vertical in the same charts and equal on an open set which contains the orbits from
disc to disc over the saddles on the rims.  Changed in the same boxes, they have the same zeros and
the same lower and upper graph.

## Main definitions

* `RimField.FlowDiscs.Partner`: a second flow through the discs of a flow;
* `RimField.FlowBoxes.HasLinesIn`: the orbits over the saddles of index two come to discs and stay
  in a set;
* `RimField.FlowBoxes.HasLineIn`: an orbit goes from one disc to another and stays in a set;
* `RimField.TwoFlows`: two flows with the same boxes;
* `RimField.TwoFlows.first`, `RimField.TwoFlows.second`: the changed flows.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

section Partner

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}

/-- A second flow that is vertical in the charts of a flow with discs. -/
structure FlowDiscs.Partner (D : FlowDiscs M N) where
  /-- The second field. -/
  field : M → Space
  /-- Its flow. -/
  flow : ℝ → M → M
  isFlow : IsFlowOf flow field
  contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, field x⟩ : TangentBundle (𝓡 3) M)
  vertical : ∀ i, ∀ x ∈ (D.chart i).source,
    differential (𝓡 3) (𝓡 3) (D.chart i) x (field x) = EuclideanSpace.single 2 1

/-- The second flow with the discs. -/
def FlowDiscs.Partner.toFlowDiscs {D : FlowDiscs M N} (E : D.Partner) : FlowDiscs M N where
  __ := E
  __ := D

/-- The second flow with the boxes of the first. -/
def FlowBoxes.withPartner (B : FlowBoxes M N) (E : B.toFlowDiscs.Partner) : FlowBoxes M N where
  __ := B
  toFlowDiscs := E.toFlowDiscs

/-- The orbits of the old flow from the top of a box over the saddles of index two come to the
inside of a disc, and stay in a set `U` on the way. -/
def FlowBoxes.HasLinesIn (B : FlowBoxes M N) (U : Set M) : Prop :=
  ∀ i, ∀ w ∈ rimZeros (B.turning i) (-1), ∃ j p, p.2 = -2 ∧ ‖p.1‖ < B.radius ∧ ∃ s, 0 ≤ s ∧
    B.flow s (B.point i (B.radius * w, 2)) = B.point j p ∧
      ∀ σ ∈ Icc 0 s, B.flow σ (B.point i (B.radius * w, 2)) ∈ U \ closure B.core

/-- An orbit of the old flow goes from the top of the `i`-th box to the bottom of the `j`-th one,
within the threshold radius at both ends, and stays in a set `U` on the way. -/
def FlowBoxes.HasLineIn (B : FlowBoxes M N) (U : Set M) (i j : Fin N) : Prop :=
  ∃ v p s, ‖v‖ < B.radius ∧ p.2 = -2 ∧ ‖p.1‖ < B.radius ∧ 0 ≤ s ∧
    B.flow s (B.point i (v, 2)) = B.point j p ∧
      ∀ σ ∈ Icc 0 s, B.flow σ (B.point i (v, 2)) ∈ U \ closure B.core

end Partner

/-- Two flows with the same boxes which settle, equal on an open set that contains the charts and
the orbits from disc to disc over the saddles.  Whenever an orbit in this set goes from one disc to
another, other such orbits lead back. -/
structure TwoFlows (M : ClosedOrientedManifold 3) (N : ℕ) where
  /-- The first flow with its boxes. -/
  boxes : FlowBoxes M.carrier N
  /-- The second flow. -/
  partner : boxes.toFlowDiscs.Partner
  /-- A set on which the flows are equal. -/
  common : Set M.carrier
  isOpen_common : IsOpen common
  source_subset : ∀ i, (boxes.chart i).source ⊆ common
  eqOn : EqOn partner.field boxes.field common
  hasLines : boxes.HasLinesIn common
  hasLines_reverse : boxes.reverse.HasLinesIn common
  reflTransGen : ∀ i j, boxes.HasLineIn common i j →
    Relation.ReflTransGen (boxes.HasLineIn common) j i
  settles : boxes.Settles
  settles_reverse : boxes.reverse.Settles
  settles_partner : (boxes.withPartner partner).Settles
  settles_partner_reverse : (boxes.withPartner partner).reverse.Settles

namespace TwoFlows

variable {M : ClosedOrientedManifold 3} {N : ℕ} (T : TwoFlows M N)

/-- The first flow, changed in the boxes. -/
def first : LinearZeroFlow M := FlowBoxes.toLinearZeroFlow T.settles T.settles_reverse

/-- The second flow, changed in the boxes. -/
def second : LinearZeroFlow M :=
  FlowBoxes.toLinearZeroFlow T.settles_partner T.settles_partner_reverse

/-- The changed flows have the same zeros. -/
theorem zeros_eq : T.second.zeros = T.first.zeros := rfl

end TwoFlows

end FurtherProofs.TautFoliation.RimField

end
