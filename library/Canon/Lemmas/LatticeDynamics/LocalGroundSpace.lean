/-
Consequences of topological order for local ground projections.
-/
import Canon.Lemmas.LatticeDynamics.CommutingProjection
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Local ground projections of a topologically ordered sum of commuting projections

If compressions of a local element to the ground space are scalar, and local elements killing the
ground space kill a local ground space, then compressions of local elements to local ground spaces
are scalar, with the same scalar, and the norms on local and global ground spaces agree.

* `LatticeDynamics.local_compression_eq`: the local compression is the global scalar.
* `LatticeDynamics.norm_mul_local_eq`: the norm on a local ground space.
-/

open Finset

namespace LatticeDynamics

variable {ι A : Type*}

section Ring

variable [Ring A] [StarRing A] {q : ι → A}

/-- The ground projection of a smaller family absorbs that of a larger one. -/
theorem noncommProd_mul_of_subset (hq : ∀ i, IsStarProjection (q i))
    (hc : ∀ i j, Commute (q i) (q j)) {s t : Finset ι} (h : s ⊆ t) :
    s.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _)
      * t.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _)
      = t.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, mul_assoc,
      ih (fun j hj => h (Finset.mem_insert_of_mem hj)), sub_mul, one_mul,
      mul_noncommProd_eq_zero hq hc (h (Finset.mem_insert_self i s)), sub_zero]

/-- The larger ground projection is absorbed on the right too. -/
theorem mul_noncommProd_of_subset (hq : ∀ i, IsStarProjection (q i))
    (hc : ∀ i j, Commute (q i) (q j)) {s t : Finset ι} (h : s ⊆ t) :
    t.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _)
      * s.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _)
      = t.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _) := by
  have hs := (isStarProjection_noncommProd hq hc s).isSelfAdjoint.star_eq
  have ht := (isStarProjection_noncommProd hq hc t).isSelfAdjoint.star_eq
  simpa [star_mul, hs, ht] using congr(star $(noncommProd_mul_of_subset hq hc h))

/-- The compression to a ground projection of an element commuting with the projections outside
commutes with all the projections. -/
theorem commute_compression (hq : ∀ i, IsStarProjection (q i))
    (hc : ∀ i j, Commute (q i) (q j)) {s : Finset ι} {a : A}
    (ha : ∀ i ∉ s, Commute (q i) a) (i : ι) :
    Commute (q i) (s.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _) * a
      * s.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _)) := by
  have hp : Commute (q i) (s.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _)) :=
    Finset.noncommProd_commute _ _ _ _ fun j _ => (Commute.one_right _).sub_right (hc i j)
  by_cases hi : i ∈ s
  · have h0 := mul_noncommProd_eq_zero hq hc hi
    have h1 := hp.eq.symm.trans h0
    change _ = _
    rw [← mul_assoc, ← mul_assoc, h0, mul_assoc (_ * a), h1]
    simp
  · exact (hp.mul_right (ha i hi)).mul_right hp

end Ring

section CStar

variable [CStarAlgebra A] [Fintype ι] {q : ι → A}

/-- If the compression of `a` to the ground space is the scalar `c` and the local compression of
`a - c` kills the ground projection of a larger region once it kills the ground space, then `c` is
the compression of `a` to that region. -/
theorem local_compression_eq (hq : ∀ i, IsStarProjection (q i))
    (hc : ∀ i j, Commute (q i) (q j)) {s t : Finset ι} (hst : s ⊆ t) {a : A} {c : ℂ}
    (ha : ∀ i ∉ s, Commute (q i) a)
    (h1 : Finset.univ.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _) * a
        * Finset.univ.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _)
      = c • Finset.univ.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _))
    (h2 : ∀ x : A, x = s.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _)
          * (a - c • 1) * s.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _) →
        x * Finset.univ.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _) = 0 →
        x * t.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _) = 0) :
    t.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _) * a
        * t.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _)
      = c • t.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _) := by
  set p := Finset.univ.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _)
  set ps := s.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _)
  set pt := t.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _)
  have hp : IsStarProjection p := isStarProjection_noncommProd hq hc _
  set x := ps * (a - c • 1) * ps with hx
  have hxp : Commute x p := Finset.noncommProd_commute _ _ _ _ fun i _ =>
    (Commute.one_right _).sub_right (commute_compression hq hc (a := a - c • 1)
      (fun j hj => (ha j hj).sub_right ((Commute.one_right _).smul_right c)) i).symm
  have hx0 : x * p = 0 := by
    have e1 : p * ps = p := mul_noncommProd_of_subset hq hc (Finset.subset_univ s)
    have e2 : ps * p = p := noncommProd_mul_of_subset hq hc (Finset.subset_univ s)
    calc x * p = p * x * p := by
          rw [mul_assoc p x p, hxp.eq, ← mul_assoc p p x, hp.isIdempotentElem.eq]
      _ = (p * ps) * (a - c • 1) * (ps * p) := by simp only [hx, mul_assoc]
      _ = 0 := by
        rw [e1, e2, mul_sub, sub_mul, h1, mul_smul_comm, mul_one, smul_mul_assoc,
          hp.isIdempotentElem.eq, sub_self]
  have e1 : pt * ps = pt := mul_noncommProd_of_subset hq hc hst
  have e2 : ps * pt = pt := noncommProd_mul_of_subset hq hc hst
  have h : pt * (a - c • 1) * pt = 0 := by
    calc pt * (a - c • 1) * pt = (pt * ps) * (a - c • 1) * (ps * pt) := by rw [e1, e2]
      _ = pt * (x * pt) := by simp only [hx, mul_assoc]
      _ = 0 := by rw [h2 x rfl hx0, mul_zero]
  rwa [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc,
    (isStarProjection_noncommProd hq hc t).isIdempotentElem.eq, sub_eq_zero] at h

/-- The norm of a product with a projection, squared, is the norm of the compression. -/
theorem norm_mul_projection_sq {p : A} (hp : IsStarProjection p) (x : A) :
    ‖x * p‖ ^ 2 = ‖p * (star x * x) * p‖ := by
  rw [sq, ← CStarRing.norm_star_mul_self, star_mul, hp.isSelfAdjoint.star_eq]
  simp only [mul_assoc]

/-- Two nonzero projections to which `star x * x` compresses as the same scalar see the same
norm of `x`. -/
theorem norm_mul_local_eq {p p' x : A} {c : ℂ} (hp : IsStarProjection p)
    (hp' : IsStarProjection p') (hne : p ≠ 0) (hne' : p' ≠ 0)
    (h : p * (star x * x) * p = c • p) (h' : p' * (star x * x) * p' = c • p') :
    ‖x * p‖ = ‖x * p'‖ := by
  have hn : ∀ r : A, IsStarProjection r → r ≠ 0 → ‖r‖ = 1 := fun r hr hr0 => by
    have h0 : ‖r‖ * ‖r‖ = ‖r‖ := by
      rw [← CStarRing.norm_star_mul_self, hr.isSelfAdjoint.star_eq, hr.isIdempotentElem.eq]
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hr0) (by rw [h0, one_mul])
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_mul_projection_sq hp, norm_mul_projection_sq hp', h, h', norm_smul, norm_smul,
    hn p hp hne, hn p' hp' hne']

end CStar

end LatticeDynamics
