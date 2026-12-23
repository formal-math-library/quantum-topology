/-
Nodes of a closed curve with a periodic height, and its phases between them.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Nodes

A closed curve of an open book with the periodic height `t` is cut at nodes.  The phase `Θ`, which
is constant between the nodes, replaces its height.  Near the nodes the curve may be pulled along
the page; all this takes place over a set `S` of parameters at which the height is regular.

## Main definitions

* `FurtherProofs.ContactClass.IsNodes`: the nodes, the phase and the depth.
* `FurtherProofs.ContactClass.IsSunkRoot`: the part between the first two nodes is the root.
* `FurtherProofs.ContactClass.IsNear`: two parameters are equal or near one node.
-/

open Set Filter Topology
open scoped ContDiff Real

namespace FurtherProofs.ContactClass

/-- The numbers `b k`, of period `m` modulo `2π`, are *nodes* of a closed curve of height `t`, with
the disjoint zones of radius `5 * r k`, the phase `Θ` and the depth `W`. -/
structure IsNodes (t : ℝ → ℝ) (S : Set ℝ) (m : ℕ) (b r : ℤ → ℝ) (Θ W : ℝ → ℝ) : Prop where
  /-- There are nodes. -/
  pos : 0 < m
  /-- The nodes are periodic. -/
  node_add : ∀ k, b (k + m) = b k + 2 * π
  /-- The radii are periodic. -/
  radius_add : ∀ k, r (k + m) = r k
  /-- The radii are positive. -/
  radius_pos : ∀ k, 0 < r k
  /-- The zones are disjoint. -/
  lt : ∀ k, b k + 5 * r k < b (k + 1) - 5 * r (k + 1)
  /-- The zones belong to the set. -/
  mem : ∀ k u, |u - b k| ≤ 5 * r k → u ∈ S
  /-- The phase is smooth. -/
  contDiff_phase : ContDiff ℝ ∞ Θ
  /-- The phase is periodic. -/
  phase_add : ∀ u, Θ (u + 2 * π) = Θ u
  /-- The phase rises and falls with the height. -/
  deriv_mul_nonneg : ∀ u, 0 ≤ deriv Θ u * deriv t u
  /-- The phase is small. -/
  abs_phase_lt : ∀ u, |Θ u| < 1 / 4
  /-- Off the nodes the phase is constant. -/
  phase_eq : ∀ u, (∀ k, r k / 4 ≤ |u - b k|) → ∀ᶠ x in 𝓝 u, Θ x = Θ u
  /-- At the nodes the phase changes. -/
  phase_ne : ∀ k, Θ (b k - r k) ≠ Θ (b k + r k)
  /-- The depth is smooth. -/
  contDiff_depth : ContDiff ℝ ∞ W
  /-- The depth is periodic. -/
  depth_add : ∀ u, W (u + 2 * π) = W u
  /-- The depth lies between zero and one. -/
  depth_mem : ∀ u, W u ∈ Icc (0 : ℝ) 1
  /-- Off the set the depth is zero. -/
  depth_eq_zero : ∀ u ∉ S, ∀ᶠ u' in 𝓝 u, W u' = 0
  /-- Near the nodes the depth is constant. -/
  depth_eq : ∀ k u, |u - b k| ≤ 5 * r k → ∀ᶠ u' in 𝓝 u, W u' = W u

/-- Between the first two of the nodes `b k`, and only there, the phase `Θ` is zero.  This part of
the curve lies over the set `S` and has the depth one. -/
structure IsSunkRoot (S : Set ℝ) (m : ℕ) (b r : ℤ → ℝ) (Θ W : ℝ → ℝ) : Prop where
  /-- Between the first two nodes the phase is zero. -/
  phase_root : Θ (b 0 + r 0) = 0
  /-- Elsewhere it is not. -/
  dvd_of_phase_eq : ∀ k, Θ (b k + r k) = 0 → (m : ℤ) ∣ k
  /-- Between the first two nodes the depth is one. -/
  depth_root : ∀ u ∈ Icc (b 0 - 5 * r 0) (b 1 + 5 * r 1), u ∈ S ∧ W u = 1

/-- The parameters `u` and `x` are equal or lie in the zone of one node. -/
def IsNear (b r : ℤ → ℝ) (u x : ℝ) : Prop :=
  u = x ∨ ∃ k, |u - b k| ≤ 4 * r k ∧ |x - b k| ≤ 4 * r k

end FurtherProofs.ContactClass
