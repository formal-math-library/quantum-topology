/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.PingPong

/-!
# The vertices of a symmetric polygon model

The translates of a fixed point of the hyperbolic element by the rotations are carried to one
another by the side pairings: the two ends of a side go to the two ends of the opposite side, and
every other vertex goes into the side, off its first end.

## Main statements

* `CircleModel.gen_smul_turn_smul_succ`, `CircleModel.gen_smul_turn_smul`: the ends of a side.
* `CircleModel.gen_smul_turn_smul_mem`: the other vertices.
-/

namespace GarsideBaxter.HigherTeichmuller.CircleModel

variable {G X : Type*} [Group G] [MulAction G X] {n : ℕ} (M : CircleModel G X n) {x : X}

/-- The side pairing `i` moves the translate `i + n + 1` of a fixed point to the translate `i`. -/
theorem gen_smul_turn_smul_succ (hx : M.hyp • x = x) (i : ZMod (2 * n)) :
    M.gen i • M.turn (i + n + 1) • x = M.turn i • x := by
  rw [gen, smul_smul, mul_assoc, ← turn_add, neg_add_cancel, turn_zero, mul_one, mul_smul, hx]

/-- The side pairing `i` moves the translate `i + n` of a fixed point to the translate `i + 1`. -/
theorem gen_smul_turn_smul (hx : M.hyp • x = x) (i : ZMod (2 * n)) :
    M.gen i • M.turn (i + n) • x = M.turn (i + 1) • x := by
  have h := M.gen_smul_turn_smul_succ hx (i + n)
  rw [half_add_half] at h
  rw [← h, smul_smul, gen_mul_gen_add_half, one_smul]

/-- A translate of a fixed point on the first side that is not an end of the opposite side is
moved into the side `i`, to a point other than the translate `i`. -/
theorem gen_smul_turn_smul_mem (hx : M.hyp • x = x) (hmem : x ∈ M.side) {i j : ZMod (2 * n)}
    (h₀ : j ≠ i + n) (h₁ : j ≠ i + n + 1) :
    M.gen i • M.turn j • x ∈ M.sideAt i ∧ M.gen i • M.turn j • x ≠ M.turn i • x := by
  have hj : ∀ k, M.turn k • x ∈ M.sideAt k := fun k => Set.smul_mem_smul_set hmem
  refine ⟨M.gen_smul_mem ((M.disjoint_sideAt h₀).notMem_of_mem_left (hj j)), ?_⟩
  rw [← M.gen_smul_turn_smul_succ hx i, Ne, smul_left_cancel_iff]
  intro e
  exact (M.disjoint_sideAt h₁).notMem_of_mem_left (hj j) (e ▸ hj (i + n + 1))

end GarsideBaxter.HigherTeichmuller.CircleModel
