import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.Module.GradedModule
import Canon.Lemmas.GradedModule.Internal

/-!
# The exterior algebra on one generator, graded by the integers

The dual numbers `R[ε]` form the exterior algebra on one generator.  For every integer `d`
they are graded by the integers with the scalars in degree `0` and the multiples of `ε` in
degree `d`; for odd `d` the generator has odd degree and squares to zero, so this is a
graded-commutative algebra that is not zero in the odd degrees.
-/

open scoped DualNumber

namespace FoundationalLemmas.OddGenerator

variable (R : Type*) [CommRing R]

/-- The homogeneous parts of `R[ε]`: the scalars in degree `0`, the multiples of `ε` in degree
`d`, and `0` in every other degree. -/
def epsGrading (d : ℤ) (i : ℤ) : AddSubgroup R[ε] where
  carrier := {x | (i ≠ 0 → TrivSqZeroExt.fst x = 0) ∧ (i ≠ d → TrivSqZeroExt.snd x = 0)}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨fun h => by rw [TrivSqZeroExt.fst_add, hx h, hy h, add_zero],
      fun h => by rw [TrivSqZeroExt.snd_add, hx' h, hy' h, add_zero]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨fun h => by rw [TrivSqZeroExt.fst_neg, hx h, neg_zero],
      fun h => by rw [TrivSqZeroExt.snd_neg, hx' h, neg_zero]⟩

variable {R}

/-- The scalars have degree `0`. -/
theorem inl_mem_epsGrading (d : ℤ) (r : R) :
    (TrivSqZeroExt.inl r : R[ε]) ∈ epsGrading R d 0 :=
  ⟨fun h => absurd rfl h, fun _ => rfl⟩

/-- The multiples of `ε` have degree `d`. -/
theorem inr_mem_epsGrading (d : ℤ) (r : R) :
    (TrivSqZeroExt.inr r : R[ε]) ∈ epsGrading R d d :=
  ⟨fun _ => rfl, fun h => absurd rfl h⟩

/-- The generator has degree `d`. -/
theorem eps_mem_epsGrading (d : ℤ) : (ε : R[ε]) ∈ epsGrading R d d :=
  inr_mem_epsGrading d 1

/-- Outside the degrees `0` and `d` only zero is homogeneous. -/
theorem eq_zero_of_mem_epsGrading {d i : ℤ} (h0 : i ≠ 0) (hd : i ≠ d) {x : R[ε]}
    (hx : x ∈ epsGrading R d i) : x = 0 :=
  TrivSqZeroExt.ext (hx.1 h0) (hx.2 hd)

/-- A product of homogeneous elements of odd degrees is zero: the generator squares to zero. -/
theorem mul_eq_zero_of_odd {d i j : ℤ} (hi : Odd i) (hj : Odd j) {x y : R[ε]}
    (hx : x ∈ epsGrading R d i) (hy : y ∈ epsGrading R d j) : x * y = 0 := by
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi
  have hj0 : j ≠ 0 := by rintro rfl; simp at hj
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [hx.1 hi0]
  · simp [hx.1 hi0, hy.1 hj0]

variable (R)

/-- The homogeneous parts are multiplicative. -/
theorem gradedMonoid_epsGrading (d : ℤ) : SetLike.GradedMonoid (epsGrading R d) where
  one_mem := inl_mem_epsGrading d 1
  mul_mem := by
    rintro i j x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [TrivSqZeroExt.fst_mul]
      by_cases hi : i = 0
      · rw [hy (fun hj => h (by rw [hi, hj, add_zero])), mul_zero]
      · rw [hx hi, zero_mul]
    · rw [DualNumber.snd_mul]
      by_cases hi : i = 0
      · subst hi
        rw [zero_add] at h
        rw [hy' h, mul_zero, zero_add]
        by_cases hj : j = 0
        · rw [hx' (hj ▸ h), zero_mul]
        · rw [hy hj, mul_zero]
      · rw [hx hi, zero_mul, zero_add]
        by_cases hj : j = 0
        · subst hj
          rw [add_zero] at h
          rw [hx' h, zero_mul]
        · rw [hy hj, mul_zero]

/-- The homogeneous parts decompose `R[ε]`. -/
theorem isInternal_epsGrading (d : ℤ) :
    DirectSum.IsInternal (epsGrading R d) := by
  rw [GradedModule.isInternal_addSubgroup_iff]
  refine ⟨fun i => ?_, eq_top_iff.2 fun x _ => ?_⟩
  · rw [disjoint_iff_inf_le]
    rintro x ⟨hx, hx'⟩
    have h : (⨆ j, ⨆ (_ : j ≠ i), epsGrading R d j) ≤
        ({ carrier := {y | (i = 0 → TrivSqZeroExt.fst y = 0) ∧ (i = d → TrivSqZeroExt.snd y = 0)}
           add_mem' := fun ha hb => ⟨fun h => by simp [ha.1 h, hb.1 h],
             fun h => by simp [ha.2 h, hb.2 h]⟩
           zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
           neg_mem' := fun ha => ⟨fun h => by simp [ha.1 h], fun h => by simp [ha.2 h]⟩ } :
          AddSubgroup R[ε]) :=
      iSup₂_le fun j hj y hy =>
        ⟨fun h => hy.1 (fun e => hj (e.trans h.symm)), fun h => hy.2 (fun e => hj (e.trans h.symm))⟩
    refine TrivSqZeroExt.ext ?_ ?_
    · by_cases h0 : i = 0
      · exact (h hx').1 h0
      · exact hx.1 h0
    · by_cases h0 : i = d
      · exact (h hx').2 h0
      · exact hx.2 h0
  · rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x]
    exact add_mem (le_iSup (epsGrading R d) 0 (inl_mem_epsGrading d _))
      (le_iSup (epsGrading R d) d (inr_mem_epsGrading d _))

/-- `R[ε]` as a ring graded by the integers, with `ε` in degree `d`; to be used as a local
instance. -/
@[instance_reducible]
noncomputable def gradedRing (d : ℤ) : GradedRing (epsGrading R d) :=
  { gradedMonoid_epsGrading R d with
    toDecomposition := (isInternal_epsGrading R d).chooseDecomposition }

end FoundationalLemmas.OddGenerator
