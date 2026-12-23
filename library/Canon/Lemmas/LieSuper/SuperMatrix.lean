import Canon.LieSuper.SuperMatrix
import Canon.Lemmas.LieSuper.SuperBracket
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Lemmas on matrices over a super vector space

The parts `Matrix.parityPart ε 0` and `Matrix.parityPart ε 1` are complementary, the matrix
product adds degrees, and the supertrace satisfies `sTr (M * N) = (-1)^(i j) sTr (N * M)` for
`M` of degree `i` and `N` of degree `j`.
-/

open scoped BigOperators

namespace Matrix

variable {R : Type*} {ι : Type*} [CommRing R] (ε : ι → ZMod 2)

/-- Membership in the part of degree `i`. -/
theorem mem_parityPart {i : ZMod 2} {M : Matrix ι ι R} :
    M ∈ parityPart ε i ↔ ∀ a b : ι, ε a + ε b ≠ i → M a b = 0 :=
  Iff.rfl

/-- In `ZMod 2` an element different from `1` is `0`. -/
theorem _root_.ZMod.two_ne_one_iff (i : ZMod 2) : i ≠ 1 ↔ i = 0 := by
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;> decide

/-- The even and the odd matrices are complementary submodules. -/
theorem isCompl_parityPart :
    IsCompl (parityPart (R := R) ε 0) (parityPart (R := R) ε 1) := by
  classical
  refine IsCompl.of_eq ?_ ?_
  · refine (Submodule.eq_bot_iff _).2 fun M hM => ?_
    obtain ⟨h0, h1⟩ := Submodule.mem_inf.1 hM
    ext a b
    by_cases hab : ε a + ε b = 0
    · exact h1 a b (by rw [hab]; decide)
    · exact h0 a b hab
  · refine eq_top_iff.2 fun M _ => ?_
    have hM : M = (Matrix.of fun a b => if ε a + ε b = 0 then M a b else 0) +
        (Matrix.of fun a b => if ε a + ε b = 0 then 0 else M a b) := by
      ext a b
      by_cases hab : ε a + ε b = 0 <;> simp [hab]
    rw [hM]
    refine Submodule.add_mem_sup ?_ ?_
    · intro a b hab
      simp [hab]
    · intro a b hab
      have : ε a + ε b = 0 := (ZMod.two_ne_one_iff _).1 hab
      simp [this]

/-- The matrix product adds degrees. -/
theorem mul_mem_parityPart [Fintype ι] (i j : ZMod 2) (M N : Matrix ι ι R)
    (hM : M ∈ parityPart ε i) (hN : N ∈ parityPart ε j) : M * N ∈ parityPart ε (i + j) := by
  intro a c hac
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : ε a + ε b = i
  · have hbc : ε b + ε c ≠ j := by
      intro hbc
      apply hac
      have h2 : ε b + ε b = 0 := by
        rcases ZMod.two_eq_zero_or_one (ε b) with hb | hb <;> rw [hb] <;> decide
      calc ε a + ε c = (ε a + ε b) + (ε b + ε c) - (ε b + ε b) := by ring
        _ = i + j := by rw [hab, hbc, h2, sub_zero]
    rw [hN b c hbc, mul_zero]
  · rw [hM a b hab, zero_mul]

/-- The identity matrix is even. -/
theorem one_mem_parityPart [DecidableEq ι] : (1 : Matrix ι ι R) ∈ parityPart ε 0 := by
  intro a b hab
  have hne : a ≠ b := by
    rintro rfl
    apply hab
    rcases ZMod.two_eq_zero_or_one (ε a) with h | h <;> rw [h] <;> decide
  exact Matrix.one_apply_ne hne

/-- The matrix product is compatible with the degrees of matrices. -/
instance parityPart.gradedMonoid [Fintype ι] [DecidableEq ι] :
    SetLike.GradedMonoid (parityPart (R := R) ε) where
  one_mem := one_mem_parityPart ε
  mul_mem := fun i j M N hM hN => mul_mem_parityPart ε i j M N hM hN

/-- The matrices over a super vector space form a superalgebra: a `ZMod 2`-graded algebra whose
homogeneous parts are `parityPart ε 0` and `parityPart ε 1`. -/
noncomputable instance parityPart.gradedAlgebra [Fintype ι] [DecidableEq ι] :
    GradedAlgebra (parityPart (R := R) ε) where
  toDecomposition :=
    ((DirectSum.isInternal_submodule_iff_isCompl (parityPart (R := R) ε) (i := 0) (j := 1)
      (by decide) (by ext k; rcases ZMod.two_eq_zero_or_one k with rfl | rfl <;> simp)).2
      (isCompl_parityPart ε)).chooseDecomposition

/-- The supertrace is the signed sum of the diagonal entries. -/
theorem supertrace_apply [Fintype ι] (M : Matrix ι ι R) :
    supertrace ε M = ∑ a : ι, (-1 : R) ^ (ε a).val * M a a := by
  simp [supertrace, LinearMap.sum_apply]

/-- The supertrace of a product of homogeneous matrices: `sTr (M N) = (-1)^(i j) sTr (N M)`. -/
theorem supertrace_mul_comm [Fintype ι] {i j : ZMod 2} {M N : Matrix ι ι R}
    (hM : M ∈ parityPart ε i) (hN : N ∈ parityPart ε j) :
    supertrace ε (M * N) = (-1 : R) ^ (i.val * j.val) * supertrace ε (N * M) := by
  simp only [supertrace_apply, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases hab : ε a + ε b = i
  · by_cases hba : ε b + ε a = j
    · have hij : i = j := by rw [← hab, ← hba, add_comm]
      subst hij
      rcases ZMod.two_eq_zero_or_one (ε a) with ha | ha <;>
        rcases ZMod.two_eq_zero_or_one (ε b) with hb | hb
      · have hi : i = 0 := by rw [← hab, ha, hb]; decide
        subst hi
        simp [ha, hb, mul_comm]
      · have hi : i = 1 := by rw [← hab, ha, hb]; decide
        subst hi
        simp [ha, hb, ZMod.val_one, mul_comm]
      · have hi : i = 1 := by rw [← hab, ha, hb]; decide
        subst hi
        simp [ha, hb, ZMod.val_one, mul_comm]
      · have hi : i = 0 := by rw [← hab, ha, hb]; decide
        subst hi
        simp [ha, hb, ZMod.val_one, mul_comm]
    · rw [hN b a hba]; simp
  · rw [hM a b hab]; simp

end Matrix
