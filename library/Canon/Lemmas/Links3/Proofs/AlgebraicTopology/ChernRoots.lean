/-
The Chern and Segre series of the nodes of a configuration.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Presentation.Relations
import Canon.Published3.AlgebraicTopology.ChernRoots

/-!
# The Chern roots of the nodes of a configuration

The series of a node of a configuration are those of a bundle whose Chern roots are the roots of the
nodes on the chain from the node to the whole block.

## Main results

* `Published3.Links.ChernRoots.segreSeries_eq`: the Segre series of a node is the total Segre class
  for its Chern roots.
* `Published3.Links.ChernRoots.nodeRelation_eq`: the relation of a node is a Chern class of a
  difference of two bundles.
-/

open HodgeRiemann

namespace Published3.Links.ChernRoots

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V)

/-- The Chern roots of the quotient of the block by a node: the roots of the node and of all nodes
that contain it. -/
noncomputable def roots (r : Fin c.numNodes) : Multiset (MvPolynomial c.Gen ℝ) :=
  c.nodeRoot r ::ₘ match _h : c.up r with
    | none => 0
    | some s => roots s
termination_by r.val
decreasing_by exact c.up_lt r s _h

theorem roots_eq (r : Fin c.numNodes) :
    roots c r = c.nodeRoot r ::ₘ (c.up r).elim 0 (roots c) := by
  rw [roots]
  rcases hu : c.up r with _ | s <;> simp

/-- The Chern series of a node is the total Chern class for its Chern roots. -/
theorem chernSeries_eq (r : Fin c.numNodes) :
    c.chernSeries r = Published3.chernSeries (roots c r) := by
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    rw [c.chernSeries_eq, roots_eq, Published3.chernSeries, Multiset.map_cons, Multiset.prod_cons,
      mul_comm]
    rcases hu : c.up r with _ | s
    · simp [Configuration.optChernSeries]
    · rw [Configuration.optChernSeries, Option.elim_some, Option.elim_some, ih s (c.up_lt r s hu),
        Published3.chernSeries]

theorem constantCoeff_chernSeries {R : Type*} [CommRing R] (s : Multiset R) :
    PowerSeries.constantCoeff (Published3.chernSeries s) = 1 := by
  simp [Published3.chernSeries, map_multiset_prod]

/-- The Segre series of a node is the total Segre class for its Chern roots. -/
theorem segreSeries_eq (r : Fin c.numNodes) :
    c.segreSeries r = Published3.segreSeries (roots c r) := by
  have h : Published3.chernSeries (roots c r) * Published3.segreSeries (roots c r) = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_chernSeries _)
  exact left_inv_eq_right_inv (c.segreSeries_mul_chernSeries r) (chernSeries_eq c r ▸ h)

/-- The relation of a node is the Chern class, in the degree given by its rank, of the difference of
the bundles with the Chern roots of the node below it and with its own Chern roots. -/
theorem nodeRelation_eq (r : Fin c.numNodes) :
    c.nodeRelation r =
      chernClassOfDifference ((c.low r).elim 0 (roots c)) (roots c r) (c.nodeRank r) := by
  rw [Configuration.nodeRelation, chernClassOfDifference, segreSeries_eq]
  rcases c.low r with _ | s
  · simp [Configuration.optChernSeries, Published3.chernSeries]
  · simp [Configuration.optChernSeries, chernSeries_eq]

end Published3.Links.ChernRoots
