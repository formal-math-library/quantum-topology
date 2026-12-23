/-
Two flows through the same discs, without the thickness of the boxes.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Radii
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.Basic

/-!
# Pairs of flows with discs

Two flows on a closed three-manifold are vertical in the same charts about discs and agree near the
discs and near lines between them.  Over each zero on a rim a line comes to the inside of a disc,
and every common line lies on a closed path of common lines.  Then for every small thickness of the
boxes they are two flows with the same boxes.

## Main definitions

* `RimField.FlowDiscs.IsLineIn`: lines from disc to disc in a given set;
* `RimField.DiscPair`: the pairs of flows.
-/

noncomputable section

open Set Filter Topology
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}

/-- There is a line from the `i`-th disc to the `j`-th one in the set `U`. -/
def FlowDiscs.IsLineIn (D : FlowDiscs M N) (U : Set M) (i j : Fin N) : Prop :=
  ∃ x t, D.IsLine i j x t ∧ ∀ s ∈ Icc 0 t, D.flow s x ∈ U

variable (M N) in
/-- Two flows with the same discs across them, equal on an open set that contains the charts and the
lines from the zeros on the rims to other discs.  Changed in boxes about the discs both settle, for
every thickness of the boxes. -/
structure DiscPair where
  /-- The first flow and its discs. -/
  discs : FlowDiscs M N
  /-- The second flow. -/
  partner : discs.Partner
  /-- The functions by which the model turns. -/
  turning : Fin N → ℂ → ℝ
  /-- A set on which the flows are equal. -/
  common : Set M
  isTurning : ∀ i, IsTurning (turning i)
  isOpen_common : IsOpen common
  source_subset : ∀ i, (discs.chart i).source ⊆ common
  eqOn : EqOn partner.field discs.field common
  settles : ∀ B : FlowBoxes M N, B.toFlowDiscs = discs → B.turning = turning →
    B.Settles ∧ B.reverse.Settles
  settles_partner : ∀ B : FlowBoxes M N, B.toFlowDiscs = partner.toFlowDiscs →
    B.turning = turning → B.Settles ∧ B.reverse.Settles
  hasRimLine : ∀ i, ∀ w ∈ rimZeros (turning i) (-1), ∃ τ, discs.HasRimLine τ i w ∧
    ∀ s ∈ Icc 0 τ, discs.flow s (discs.planePoint i w) ∈ common
  hasRimLine_reverse : ∀ i, ∀ w ∈ rimZeros (turning i) 1, ∃ τ, discs.reverse.HasRimLine τ i w ∧
    ∀ s ∈ Icc 0 τ, discs.reverse.flow s (discs.planePoint i w) ∈ common
  reflTransGen : ∀ i j, discs.IsLineIn common i j →
    Relation.ReflTransGen (discs.IsLineIn common) j i

end FurtherProofs.TautFoliation.RimField

end
