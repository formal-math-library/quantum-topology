/-
Commuting projections and relatively bounded perturbations.
-/
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.Finset.NoncommProd

/-!
# Sums of commuting projections and relative form bounds

For commuting projections `q i` the ground projection of a set `s` is `∏ i ∈ s, (1 - q i)`. Its
complement is dominated by `∑ i ∈ s, q i`, so a perturbation whose terms annihilate local ground
projections is bounded, as a form, by the unperturbed sum with a constant counting the coverings.

* `LatticeDynamics.one_sub_noncommProd_le_sum`: the complement of the ground projection.
* `LatticeDynamics.sum_relBound`: the relative bound.
-/

open Finset

namespace LatticeDynamics

variable {ι A : Type*}

section StarRing

variable [Ring A] [StarRing A] {q : ι → A}

omit [StarRing A] in
/-- The complements of commuting projections commute. -/
theorem commute_one_sub (hc : ∀ i j, Commute (q i) (q j)) (i j : ι) :
    Commute (1 - q i) (1 - q j) :=
  ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc i j)))

omit [StarRing A] in
/-- The factors of a ground projection commute pairwise. -/
theorem pairwise_commute_one_sub (hc : ∀ i j, Commute (q i) (q j)) (s : Set ι) :
    s.Pairwise (Function.onFun Commute fun i => 1 - q i) :=
  fun i _ j _ _ => commute_one_sub hc i j

/-- The ground projection of a finite family of commuting projections is a projection. -/
theorem isStarProjection_noncommProd (hq : ∀ i, IsStarProjection (q i))
    (hc : ∀ i j, Commute (q i) (q j)) (s : Finset ι) :
    IsStarProjection (s.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
    exact (hq i).one_sub.mul ih
      (Finset.noncommProd_commute _ _ _ _ fun j _ => commute_one_sub hc i j)

/-- A ground projection is killed by each of its projections. -/
theorem mul_noncommProd_eq_zero (hq : ∀ i, IsStarProjection (q i))
    (hc : ∀ i j, Commute (q i) (q j)) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    q i * s.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hi
  | insert j s hj ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj]
    rcases Finset.mem_insert.1 hi with rfl | hi'
    · rw [← mul_assoc, (hq i).mul_one_sub_self, zero_mul]
    · rw [← mul_assoc, ((Commute.one_right _).sub_right (hc i j)).eq, mul_assoc, ih hi', mul_zero]

variable [PartialOrder A] [StarOrderedRing A]

/-- The complement of a ground projection is at most the sum of its projections. -/
theorem one_sub_noncommProd_le_sum (hq : ∀ i, IsStarProjection (q i))
    (hc : ∀ i j, Commute (q i) (q j)) (s : Finset ι) :
    1 - s.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _)
      ≤ ∑ i ∈ s, q i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, Finset.sum_insert hi]
    set p := s.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _)
    have hp : IsStarProjection p := isStarProjection_noncommProd hq hc s
    have hip : Commute (q i) p := Finset.noncommProd_commute _ _ _ _ fun j _ =>
      (Commute.one_right _).sub_right (hc i j)
    have hle : q i * p ≤ q i := by
      have h : IsStarProjection (q i * (1 - p)) :=
        (hq i).mul hp.one_sub ((Commute.one_right _).sub_right hip)
      have := h.nonneg
      rwa [mul_sub, mul_one, sub_nonneg] at this
    calc 1 - (1 - q i) * p = q i * p + (1 - p) := by rw [sub_mul, one_mul]; abel
      _ ≤ q i + ∑ j ∈ s, q j := add_le_add hle ih

end StarRing

section CStar

variable [CStarAlgebra A]

/-- A self-adjoint element killed by a projection is its compression to the complement. -/
theorem compression_one_sub_of_mul_eq_zero {a p : A} (ha : IsSelfAdjoint a)
    (hp : IsStarProjection p) (h : a * p = 0) : (1 - p) * a * (1 - p) = a := by
  have h' : p * a = 0 := by
    simpa [star_mul, ha.star_eq, hp.isSelfAdjoint.star_eq] using congr(star $h)
  simp [sub_mul, mul_sub, h, h']

variable [PartialOrder A] [StarOrderedRing A]

/-- A self-adjoint element fixed by compression to a projection is bounded by it. -/
theorem le_norm_smul_of_compression {a r : A} (ha : IsSelfAdjoint a) (hr : IsStarProjection r)
    (h : r * a * r = a) : a ≤ ‖a‖ • r := by
  have h1 := hr.isSelfAdjoint.conjugate_le_conjugate ha.le_algebraMap_norm_self
  rwa [h, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
    hr.isIdempotentElem.eq] at h1

/-- A perturbation whose terms kill the local ground projections of their regions is bounded by
the sum of the projections, with the largest total norm of the regions at one projection. -/
theorem sum_relBound [Fintype ι] [DecidableEq ι] {κ : Type*} (t : Finset κ) {q : ι → A}
    (hq : ∀ i, IsStarProjection (q i)) (hc : ∀ i j, Commute (q i) (q j)) (a : κ → A)
    (R : κ → Finset ι) (hsa : ∀ k ∈ t, IsSelfAdjoint (a k))
    (hkill : ∀ k ∈ t, a k * (R k).noncommProd (fun i => 1 - q i)
      (pairwise_commute_one_sub hc _) = 0)
    (w : κ → ℝ) (hw : ∀ k ∈ t, ‖a k‖ ≤ w k) (b : ℝ)
    (hb : ∀ i, ∑ k ∈ t with i ∈ R k, w k ≤ b) :
    -(b • ∑ i, q i) ≤ ∑ k ∈ t, a k ∧ ∑ k ∈ t, a k ≤ b • ∑ i, q i := by
  classical
  have key : ∀ k ∈ t, a k ≤ w k • ∑ i ∈ R k, q i ∧ -(w k • ∑ i ∈ R k, q i) ≤ a k := by
    intro k hk
    have hp := isStarProjection_noncommProd hq hc (R k)
    have hcomp := compression_one_sub_of_mul_eq_zero (hsa k hk) hp (hkill k hk)
    have h1 := le_norm_smul_of_compression (hsa k hk) hp.one_sub hcomp
    have h2 := le_norm_smul_of_compression (hsa k hk).neg hp.one_sub
      (by rw [mul_neg, neg_mul, hcomp])
    rw [norm_neg] at h2
    have hsum := one_sub_noncommProd_le_sum hq hc (R k)
    have hmono : ‖a k‖ • (1 - (R k).noncommProd (fun i => 1 - q i)
        (pairwise_commute_one_sub hc _)) ≤ w k • ∑ i ∈ R k, q i :=
      (smul_le_smul_of_nonneg_right (hw k hk) hp.one_sub.nonneg).trans
        (smul_le_smul_of_nonneg_left hsum ((norm_nonneg _).trans (hw k hk)))
    exact ⟨h1.trans hmono, neg_le.1 (h2.trans hmono)⟩
  have hswap : ∑ k ∈ t, w k • ∑ i ∈ R k, q i ≤ b • ∑ i, q i := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm' (s' := fun i => t.filter (fun k => i ∈ R k)) (t' := Finset.univ)
      (by intro k i; simp)]
    simp only [← Finset.sum_smul]
    exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right (hb i) (hq i).nonneg
  refine ⟨?_, (Finset.sum_le_sum fun k hk => (key k hk).1).trans hswap⟩
  calc -(b • ∑ i, q i) ≤ ∑ k ∈ t, -(w k • ∑ i ∈ R k, q i) := by
        rw [Finset.sum_neg_distrib]; exact neg_le_neg hswap
    _ ≤ ∑ k ∈ t, a k := Finset.sum_le_sum fun k hk => (key k hk).2

end CStar

end LatticeDynamics
