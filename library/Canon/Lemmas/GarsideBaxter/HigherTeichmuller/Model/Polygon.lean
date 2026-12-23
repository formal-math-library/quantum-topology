/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Circle
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Vertices

/-!
# The polygon of the symmetric model on the circle

In a symmetric model on the projective line the vertices of the polygon are the points `4 k + 3`
steps from the origin.  The side pairings move the ends of the sides to ends and every other
vertex strictly inside the side.

## Main statements

* `CircleModel.gen_smul_quarterPoint_succ`, `CircleModel.gen_smul_quarterPoint`: the ends.
* `CircleModel.gen_smul_quarterPoint_mem`: the other vertices.
-/

open FockGoncharov Set
open scoped MatrixGroups Pointwise LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller.CircleModel

variable {n : ℕ} {G : Type*} [Group G] [MulAction G (ℙ ℝ (Fin 2 → ℝ))]
  (M : CircleModel G (ℙ ℝ (Fin 2 → ℝ)) n)

/-- A turn moves a step by four steps times its index. -/
theorem turn_natCast_smul (hrot : ∀ t, M.rot • quarterPoint n t = quarterPoint n (t + 4)) (k : ℕ)
    (t : ℝ) : M.turn (k : ZMod (2 * n)) • quarterPoint n t = quarterPoint n (t + 4 * k) := by
  rw [turn_natCast]
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_smul, hrot, ih]
    congr 1
    push_cast
    ring

variable (hrot : ∀ t, M.rot • quarterPoint n t = quarterPoint n (t + 4)) {a : ℝ}
  (ha : M.hyp • quarterPoint n a = quarterPoint n a)

include hrot ha

/-- The pairing of the side `i` moves the step `a + 4 (i + n + 1)` to the step `a + 4 i`. -/
theorem gen_smul_quarterPoint_succ (i : ℕ) :
    M.gen i • quarterPoint n (a + 4 * (i + n + 1 : ℕ)) = quarterPoint n (a + 4 * i) := by
  have h := M.gen_smul_turn_smul_succ ha (i : ZMod (2 * n))
  rwa [show (i : ZMod (2 * n)) + n + 1 = ((i + n + 1 : ℕ) : ZMod (2 * n)) by push_cast; rfl,
    M.turn_natCast_smul hrot, M.turn_natCast_smul hrot] at h

/-- The pairing of the side `i` moves the step `a + 4 (i + n)` to the step `a + 4 (i + 1)`. -/
theorem gen_smul_quarterPoint (i : ℕ) :
    M.gen i • quarterPoint n (a + 4 * (i + n : ℕ)) = quarterPoint n (a + 4 * (i + 1 : ℕ)) := by
  have h := M.gen_smul_turn_smul ha (i : ZMod (2 * n))
  rwa [← Nat.cast_add, ← Nat.cast_add_one, M.turn_natCast_smul hrot,
    M.turn_natCast_smul hrot] at h

/-- A vertex off the opposite side is moved strictly inside the side. -/
theorem gen_smul_quarterPoint_mem (hside : M.side = quarterPoint n '' Ico a (a + 4)) (i j : ℕ)
    (h₀ : (j : ZMod (2 * n)) ≠ i + n) (h₁ : (j : ZMod (2 * n)) ≠ i + n + 1) :
    M.gen i • quarterPoint n (a + 4 * j) ∈ openArc n (a + 4 * i) (a + 4 * (i + 1 : ℕ)) := by
  have hmem : quarterPoint n a ∈ M.side := hside ▸ mem_image_of_mem _ ⟨le_rfl, by linarith⟩
  obtain ⟨h, hne⟩ := M.gen_smul_turn_smul_mem ha hmem h₀ h₁
  rw [M.turn_natCast_smul hrot] at h hne
  rw [sideAt, hside] at h
  obtain ⟨_, ⟨t, ht, rfl⟩, hxt⟩ := h
  simp only [M.turn_natCast_smul hrot] at hxt
  rw [M.turn_natCast_smul hrot] at hne
  rw [← hxt] at hne ⊢
  refine ⟨t + 4 * i, ⟨?_, ?_⟩, rfl⟩
  · rcases ht.1.lt_or_eq with hlt | rfl
    · linarith
    · exact absurd rfl hne
  · push_cast
    linarith [ht.2]

end GarsideBaxter.HigherTeichmuller.CircleModel
