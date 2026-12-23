/-
Telescoping decompositions adapted to a decreasing sequence of projections.
-/
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.BigOperators.Intervals

/-!
# From global to local annihilation of a ground space

An element `∑ r, x r` that almost kills the ground space has, for a decreasing sequence of local
ground projections `p j`, the telescoping decomposition by the compressions of its partial sums to
`1 - p j`: each difference kills a local ground projection and has small norm.

* `LatticeDynamics.norm_compression_sub_le`: the norm of one difference.
* `LatticeDynamics.exists_local_annihilating_terms`: the decomposition.
-/

open Finset

namespace LatticeDynamics

variable {A : Type*} [CStarAlgebra A]

/-- A star projection has norm at most one. -/
theorem norm_projection_le_one {p : A} (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  rcases eq_or_ne ‖p‖ 0 with h | h
  · rw [h]; exact zero_le_one
  · exact (mul_right_cancel₀ h (by rw [← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq,
      hp.isIdempotentElem.eq, one_mul])).le

/-- Multiplying by projections on both sides does not increase the norm. -/
theorem norm_projection_mul_mul_le {p p' : A} (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (a : A) : ‖p * a * p'‖ ≤ ‖a‖ := by
  calc ‖p * a * p'‖ ≤ ‖p‖ * ‖a‖ * ‖p'‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖a‖ * 1 := by gcongr <;> exact norm_projection_le_one ‹_›
    _ = ‖a‖ := by ring

/-- The change of the compression to the complement when the projection shrinks from `p` to `p'`
and the element grows by `r`. -/
theorem norm_compression_sub_le {p p' a r : A} (hp : IsStarProjection p)
    (hp' : IsStarProjection p') (h : p * p' = p') :
    ‖(1 - p') * (a + r) * (1 - p') - (1 - p) * a * (1 - p)‖ ≤ ‖r‖ + ‖p * a‖ + ‖a * p‖ := by
  have h' : p' * p = p' := by
    simpa [star_mul, hp.isSelfAdjoint.star_eq, hp'.isSelfAdjoint.star_eq] using congr(star $h)
  have hd : IsStarProjection (p - p') := hp'.sub_of_mul_eq_left hp h'
  have e : (1 - p') * (a + r) * (1 - p') - (1 - p) * a * (1 - p)
      = (1 - p') * r * (1 - p') + (p - p') * (p * a) * (1 - p')
        + (1 - p) * (a * p) * (p - p') := by
    have h1 : (p - p') * (p * a) = (p - p') * a := by
      rw [← mul_assoc, sub_mul p p' p, hp.isIdempotentElem.eq, h']
    have h2 : a * p * (p - p') = a * (p - p') := by
      rw [mul_assoc, mul_sub, hp.isIdempotentElem.eq, h]
    rw [h1, mul_assoc (1 - p) (a * p), h2, ← mul_assoc]
    noncomm_ring
  rw [e]
  refine (norm_add₃_le).trans (add_le_add_three ?_ ?_ ?_)
  · exact norm_projection_mul_mul_le hp'.one_sub hp'.one_sub r
  · exact norm_projection_mul_mul_le hd hp'.one_sub _
  · exact norm_projection_mul_mul_le hp.one_sub hd _

/-- A sum is the last compressed partial sum plus the defect, and the compressions telescope into
terms killed by the projections. -/
theorem exists_local_annihilating_terms (x : ℕ → A) (p : ℕ → A)
    (hp : ∀ j, IsStarProjection (p j)) (hmono : ∀ j, p j * p (j + 1) = p (j + 1))
    (f : ℕ → ℝ) (hf : ∀ j, ‖p j * ∑ r ∈ range j, x r‖ ≤ f j)
    (hf' : ∀ j, ‖(∑ r ∈ range j, x r) * p j‖ ≤ f j) (M : ℕ) :
    ∃ y : ℕ → A,
      (∀ j, y j = (1 - p (j + 1)) * (∑ r ∈ range (j + 1), x r) * (1 - p (j + 1))
        - (1 - p j) * (∑ r ∈ range j, x r) * (1 - p j)) ∧
      (∀ j, y j * p (j + 1) = 0 ∧ p (j + 1) * y j = 0 ∧ ‖y j‖ ≤ ‖x j‖ + 2 * f j) ∧
      ∑ j ∈ range M, y j = (1 - p M) * (∑ r ∈ range M, x r) * (1 - p M) := by
  refine ⟨_, fun j => rfl, fun j => ⟨?_, ?_, ?_⟩, ?_⟩
  · have h0 : (1 - p j) * p (j + 1) = 0 := by rw [sub_mul, one_mul, hmono, sub_self]
    rw [sub_mul, mul_assoc, mul_assoc _ _ (p (j + 1)), (hp (j + 1)).one_sub_mul_self, h0]
    simp
  · have h0 : p (j + 1) * (1 - p j) = 0 := by
      have h := congr(star $(hmono j))
      rw [star_mul, (hp j).isSelfAdjoint.star_eq, (hp (j + 1)).isSelfAdjoint.star_eq] at h
      rw [mul_sub, mul_one, h, sub_self]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      (hp (j + 1)).mul_one_sub_self, h0]
    simp
  · rw [Finset.sum_range_succ]
    refine (norm_compression_sub_le (hp j) (hp (j + 1)) (hmono j)).trans ?_
    linarith [hf j, hf' j]
  · rw [Finset.sum_range_sub fun j => (1 - p j) * (∑ r ∈ range j, x r) * (1 - p j)]
    simp

end LatticeDynamics
