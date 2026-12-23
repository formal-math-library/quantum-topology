/-
Nets of local algebras of a system with integer charges at its sites.
-/
import Canon.Lemmas.LatticeDynamics.CommutingNet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Nets with integer charges

A net of local algebras whose elements conserve the charge of their support, for charges at the
sites with integer spectrum: the even charge-conserving observables of lattice fermions.

* `LatticeDynamics.IsChargedNet`: the axioms.
* `LatticeDynamics.IsChargedNet.commute_sum`: a local element commutes with the charge of a set
  containing or avoiding its support.
-/

open Finset

namespace LatticeDynamics

variable {V : Type*} {A : Type*} [CStarAlgebra A]

/-- A net of commuting local algebras with self-adjoint charges of integer spectrum at the sites,
whose elements commute with the charge of their support. -/
structure IsChargedNet (P : Finset V → StarSubalgebra ℂ A) (q : V → A) : Prop
    extends IsCommutingNet P where
  isSelfAdjoint_charge : ∀ x, IsSelfAdjoint (q x)
  charge_mem : ∀ x, q x ∈ P {x}
  exp_charge : ∀ x, NormedSpace.exp ((2 * Real.pi * Complex.I) • q x) = 1
  commute_charge : ∀ S, ∀ a ∈ P S, Commute (∑ x ∈ S, q x) a

namespace IsChargedNet

variable {P : Finset V → StarSubalgebra ℂ A} {q : V → A} (h : IsChargedNet P q)

include h

/-- The charge of a set is supported in it. -/
theorem sum_mem (T : Finset V) : ∑ x ∈ T, q x ∈ P T :=
  _root_.sum_mem fun x hx => h.mono (singleton_subset_iff.2 hx) (h.charge_mem x)

/-- An element commutes with the charge of a set that contains or avoids its support. -/
theorem commute_sum [DecidableEq V] {S T : Finset V} {a : A} (ha : a ∈ P S)
    (hT : S ⊆ T ∨ Disjoint S T) : Commute (∑ x ∈ T, q x) a := by
  rcases hT with hT | hT
  · rw [← sum_sdiff hT]
    exact ((h.commute disjoint_sdiff a ha _ (h.sum_mem _)).symm).add_left
      (h.commute_charge S a ha)
  · exact (h.commute hT a ha _ (h.sum_mem _)).symm

end IsChargedNet

end LatticeDynamics
