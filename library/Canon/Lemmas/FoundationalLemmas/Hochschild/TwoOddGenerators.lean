import Canon.Lemmas.FoundationalLemmas.Hochschild.KoszulValues
import Canon.Lemmas.GradedModule.Internal
import Mathlib.Algebra.Quaternion

/-!
# The exterior algebra on two generators of degree one

The quaternion algebra `ℍ[ℤ, 0, 0, 0]` is the exterior algebra over the integers on `i` and `j`:
`i² = 0`, `j² = 0` and `k = i j = -j i`.  It is graded by the integers with `i` and `j` in degree
one and `k` in degree two.  With Koszul signs the class of `k` in `HH_{0,2}` has infinite order:
`i j` is the graded commutative product, and no boundary.
-/

open Algebra Algebra.GradedHochschildHomology FoundationalLemmas.HochschildKoszul
open scoped Quaternion

namespace FoundationalLemmas.TwoOddGenerators

/-- The exterior algebra over the integers on two generators. -/
abbrev Ext2 : Type := ℍ[ℤ,0,0,0]

/-- The elements of degree `n`: the scalars in degree `0`, the combinations of `i` and `j` in
degree `1`, the multiples of `k` in degree `2`. -/
def extGrading (n : ℤ) : AddSubgroup Ext2 where
  carrier := {x | (n ≠ 0 → x.re = 0) ∧ (n ≠ 1 → x.imI = 0 ∧ x.imJ = 0) ∧ (n ≠ 2 → x.imK = 0)}
  add_mem' := by
    rintro x y ⟨a, b, c⟩ ⟨a', b', c'⟩
    exact ⟨fun h => by simp [a h, a' h], fun h => by simp [b h, b' h],
      fun h => by simp [c h, c' h]⟩
  zero_mem' := by simp
  neg_mem' := by
    rintro x ⟨a, b, c⟩
    exact ⟨fun h => by simp [a h], fun h => by simp [b h], fun h => by simp [c h]⟩

/-- Outside the degrees `0`, `1` and `2` only zero is homogeneous. -/
theorem eq_zero_of_mem_extGrading {n : ℤ} (h₀ : n ≠ 0) (h₁ : n ≠ 1) (h₂ : n ≠ 2) {x : Ext2}
    (hx : x ∈ extGrading n) : x = 0 :=
  QuaternionAlgebra.ext (hx.1 h₀) (hx.2.1 h₁).1 (hx.2.1 h₁).2 (hx.2.2 h₂)

/-- The products of homogeneous elements have the sum of the degrees. -/
theorem gradedMonoid_extGrading : SetLike.GradedMonoid extGrading where
  one_mem := ⟨fun h => absurd rfl h, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  mul_mem := by
    rintro m n ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ ha hb
    by_cases hm : m = 0 ∨ m = 1 ∨ m = 2
    · by_cases hn : n = 0 ∨ n = 1 ∨ n = 2
      · obtain ⟨p, q, r⟩ := ha
        obtain ⟨p', q', r'⟩ := hb
        rcases hm with rfl | rfl | rfl <;> rcases hn with rfl | rfl | rfl <;>
          simp at p q r p' q' r' <;>
          simp [extGrading, *]
      · push Not at hn
        rw [eq_zero_of_mem_extGrading hn.1 hn.2.1 hn.2.2 hb, mul_zero]
        exact zero_mem _
    · push Not at hm
      rw [eq_zero_of_mem_extGrading hm.1 hm.2.1 hm.2.2 ha, zero_mul]
      exact zero_mem _

/-- The homogeneous parts decompose the algebra. -/
theorem isInternal_extGrading : DirectSum.IsInternal extGrading := by
  rw [GradedModule.isInternal_addSubgroup_iff]
  refine ⟨fun n => ?_, eq_top_iff.2 fun x _ => ?_⟩
  · rw [disjoint_iff_inf_le]
    rintro x ⟨hx, hx'⟩
    have h : (⨆ m, ⨆ (_ : m ≠ n), extGrading m) ≤
        ({ carrier := {y | (n = 0 → y.re = 0) ∧ (n = 1 → y.imI = 0 ∧ y.imJ = 0) ∧
            (n = 2 → y.imK = 0)}
           add_mem' := fun {a b} ha hb => ⟨fun h => by simp [ha.1 h, hb.1 h],
             fun h => by simp [ha.2.1 h, hb.2.1 h], fun h => by simp [ha.2.2 h, hb.2.2 h]⟩
           zero_mem' := by simp
           neg_mem' := fun ha => ⟨fun h => by simp [ha.1 h], fun h => by simp [ha.2.1 h],
             fun h => by simp [ha.2.2 h]⟩ } : AddSubgroup Ext2) :=
      iSup₂_le fun m hm y hy => ⟨fun h => hy.1 (fun e => hm (e.trans h.symm)),
        fun h => hy.2.1 (fun e => hm (e.trans h.symm)),
        fun h => hy.2.2 (fun e => hm (e.trans h.symm))⟩
    obtain ⟨q0, q1, q2⟩ := h hx'
    obtain ⟨p0, p1, p2⟩ := hx
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · by_cases e : n = 0
      exacts [q0 e, p0 e]
    · by_cases e : n = 1
      exacts [(q1 e).1, (p1 e).1]
    · by_cases e : n = 1
      exacts [(q1 e).2, (p1 e).2]
    · by_cases e : n = 2
      exacts [q2 e, p2 e]
  · have h0 : (⟨x.re, 0, 0, 0⟩ : Ext2) ∈ extGrading 0 := by simp [extGrading]
    have h1 : (⟨0, x.imI, x.imJ, 0⟩ : Ext2) ∈ extGrading 1 := by simp [extGrading]
    have h2 : (⟨0, 0, 0, x.imK⟩ : Ext2) ∈ extGrading 2 := by simp [extGrading]
    have e : x = ⟨x.re, 0, 0, 0⟩ + ⟨0, x.imI, x.imJ, 0⟩ + ⟨0, 0, 0, x.imK⟩ := by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
    rw [e]
    exact add_mem (add_mem (le_iSup extGrading 0 h0) (le_iSup extGrading 1 h1))
      (le_iSup extGrading 2 h2)

/-- The exterior algebra on two generators as a ring graded by the integers. -/
@[instance_reducible]
noncomputable def gradedRing : GradedRing extGrading :=
  { gradedMonoid_extGrading with
    toDecomposition := isInternal_extGrading.chooseDecomposition }

/-- The exterior algebra is graded-commutative. -/
theorem extGrading_comm ⦃m n : ℤ⦄ ⦃a b : Ext2⦄ (ha : a ∈ extGrading m) (hb : b ∈ extGrading n) :
    a * b = Int.negOnePow (m * n) • (b * a) := by
  by_cases hm : m = 0 ∨ m = 1 ∨ m = 2
  · by_cases hn : n = 0 ∨ n = 1 ∨ n = 2
    · obtain ⟨a1, a2, a3, a4⟩ := a
      obtain ⟨b1, b2, b3, b4⟩ := b
      obtain ⟨p, q, r⟩ := ha
      obtain ⟨p', q', r'⟩ := hb
      rcases hm with rfl | rfl | rfl <;> rcases hn with rfl | rfl | rfl <;>
        simp at p q r p' q' r' <;>
        simp [Int.negOnePow_even, Units.smul_def, *] <;>
        first
          | exact ⟨by ring, by ring⟩
          | ring
    · push Not at hn
      simp [eq_zero_of_mem_extGrading hn.1 hn.2.1 hn.2.2 hb]
  · push Not at hm
    simp [eq_zero_of_mem_extGrading hm.1 hm.2.1 hm.2.2 ha]

/-- The generators have degree one and their product has degree two. -/
theorem i_mul_j_mem_extGrading :
    (⟨0, 1, 0, 0⟩ : Ext2) ∈ extGrading 1 ∧ (⟨0, 0, 1, 0⟩ : Ext2) ∈ extGrading 1 ∧
      (⟨0, 1, 0, 0⟩ : Ext2) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ ∧
      (⟨0, 0, 0, 1⟩ : Ext2) ∈ extGrading 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [extGrading]

attribute [local instance] gradedRing
attribute [local instance 2000] AddCommGroup.toIntModule Ring.toIntAlgebra

/-- In `HH_{0,2}` of the exterior algebra on two generators of degree one the class of their
product has infinite order. -/
theorem zsmul_classOf_i_j_ne_zero [SetLike.GradedSMul (GradedModule.trivialGrading ℤ) extGrading]
    [SetLike.GradedSMul (opGrading extGrading) extGrading]
    (hR : ∀ ⦃m n : ℤ⦄ ⦃r s : ℤ⦄, r ∈ GradedModule.trivialGrading ℤ m →
      s ∈ GradedModule.trivialGrading ℤ n → r * s = Int.negOnePow (m * n) • (s * r))
    (hA : ∀ ⦃m n : ℤ⦄ ⦃r : ℤ⦄ ⦃a : Ext2⦄, r ∈ GradedModule.trivialGrading ℤ m →
      a ∈ extGrading n → a * (r • 1) = Int.negOnePow (m * n) • (r • a))
    (hM : ∀ ⦃m n : ℤ⦄ ⦃r : ℤ⦄ ⦃x : Ext2⦄, r ∈ GradedModule.trivialGrading ℤ m →
      x ∈ extGrading n →
      (r • (1 : Ext2)) • x = Int.negOnePow (m * n) • (MulOpposite.op (r • (1 : Ext2)) • x))
    (hflat : IsFlatByEquations ℤ Ext2) {c : ℤ} (hc : c ≠ 0) :
    c • classOf (GradedModule.trivialGrading ℤ) extGrading extGrading hR hA hM hflat 0 2
      ⟨(⟨0, 0, 0, 1⟩ : Ext2), i_mul_j_mem_extGrading.2.2.2⟩ ≠ 0 := by
  intro h
  rw [← map_zsmul] at h
  have h1 := (classOf_zero_bijective hR hA hM hflat extGrading_comm 2).1 (h.trans (map_zero _).symm)
  have h2 : c • (⟨0, 0, 0, 1⟩ : Ext2) = 0 := congrArg Subtype.val h1
  have h3 := congrArg QuaternionAlgebra.imK h2
  simp at h3
  exact hc h3

end FoundationalLemmas.TwoOddGenerators
