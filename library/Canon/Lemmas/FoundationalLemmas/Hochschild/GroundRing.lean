import Canon.Lemmas.FoundationalLemmas.Hochschild.ScalarRelations

/-!
# Hochschild homology of a graded-commutative ring over itself

For a graded-commutative ring `R`, with non-zero elements of odd degree allowed, and a graded
bimodule `M` on whose two sides `R` acts up to the Koszul sign, `HH_{p+1,q}(R; M)` is zero.
Modulo the scalar relations a chain is `y ⊗ 1` for the chain `y` obtained by multiplying its last
two factors, and `z = ∂((-1)ᵖ z ⊗ 1)` for a cycle `z` of degree `p + 1`.
-/

universe u

open Algebra Algebra.GradedHochschildHomology

namespace FoundationalLemmas.HochschildKoszul

variable {R M : Type u} [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  {σR σM : Type*} [SetLike σR R] [AddSubgroupClass σR R] [SetLike σM M] [AddSubgroupClass σM M]
  {𝓡 : ℤ → σR} [GradedRing 𝓡] {ℳ : ℤ → σM}

omit [Module R M] [GradedRing 𝓡] [AddSubgroupClass σR R] in
/-- Over `R` itself a chain equals, modulo the scalar relations, the product of its last two
factors tensored with `1`. -/
theorem sub_rightMul_tmul_one_mem (p : ℕ) {q : ℤ} (h1 : (1 : R) ∈ 𝓡 0)
    {z : chains ℤ R M (p + 1)} (hz : z ∈ degree ℤ 𝓡 ℳ (p + 1) q) :
    z - tmul ℤ R M p (rightMul ℤ R M p z) 1 ∈ scalarRelations 𝓡 ℳ 𝓡 (p + 1) := by
  induction hz using AddSubgroup.closure_induction with
  | zero => simp
  | add z w _ _ hz hw =>
    simp only [map_add, LinearMap.add_apply]
    rw [add_sub_add_comm]
    exact add_mem hz hw
  | neg z _ hz =>
    simp only [map_neg, LinearMap.neg_apply]
    convert neg_mem hz using 1
    abel
  | mem z hz =>
    obtain ⟨i, j, rfl, x, hx, a, ha, rfl⟩ := hz
    have h := neg_mem (balance_mem_scalarRelations p hx ha h1)
    simp only [smul_eq_mul, mul_one, neg_sub] at h
    exact h

variable [SetLike.GradedSMul 𝓡 ℳ] [SetLike.GradedSMul (opGrading 𝓡) ℳ]
  [SMulCommClass R Rᵐᵒᵖ M] [DirectSum.Decomposition ℳ]
  (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r))
  (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
    (r • (1 : R)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : R)) • m))

include hR in
omit [AddSubgroupClass σR R] [GradedRing 𝓡] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [SetLike σM M] [AddSubgroupClass σM M]
  [SetLike.GradedSMul 𝓡 ℳ] [SetLike.GradedSMul (opGrading 𝓡) ℳ] [SMulCommClass R Rᵐᵒᵖ M]
  [DirectSum.Decomposition ℳ] in
/-- A graded-commutative ring is a graded algebra over itself. -/
theorem mul_smul_one_of_gradedComm ⦃i j : ℤ⦄ ⦃r a : R⦄ (hr : r ∈ 𝓡 i) (ha : a ∈ 𝓡 j) :
    a * (r • 1) = Int.negOnePow (i * j) • (r • a) := by
  rw [smul_eq_mul, smul_eq_mul, mul_one, hR ha hr, mul_comm j i]

omit [SetLike.GradedSMul 𝓡 ℳ] [SetLike.GradedSMul (opGrading 𝓡) ℳ] [SMulCommClass R Rᵐᵒᵖ M] in
include hR hM in
/-- Over `R` itself the last face with its Koszul sign equals, modulo the scalar relations, the
product of the last two factors. -/
theorem lastFace_sub_rightMul_mem (p : ℕ) {q : ℤ} {z : chains ℤ R M (p + 1)}
    (hz : z ∈ degree ℤ 𝓡 ℳ (p + 1) q) :
    lastFace ℤ R M p (koszulTwist 𝓡 ℳ p z) - rightMul ℤ R M p z ∈
      scalarRelations 𝓡 ℳ 𝓡 p := by
  induction hz using AddSubgroup.closure_induction with
  | zero => simp
  | add z w _ _ hz hw =>
    simp only [map_add]
    rw [add_sub_add_comm]
    exact add_mem hz hw
  | neg z _ hz =>
    simp only [map_neg]
    convert neg_mem hz using 1
    abel
  | mem z hz =>
    obtain ⟨i, j, rfl, x, hx, a, ha, rfl⟩ := hz
    have h := AddSubgroup.zsmul_mem _ (leftAction_sub_rightMul_mem_scalarRelations
      (mul_smul_one_of_gradedComm hR) hM p hx ha) ((Int.negOnePow (i * j) : ℤˣ) : ℤ)
    rw [zsmul_sub, ← mul_zsmul, negOnePow_coe_mul_self, one_zsmul, smul_eq_mul, mul_one] at h
    rw [koszulTwist_tmul p hx ha, map_zsmul, lastFace_tmul]
    exact h

omit [SetLike.GradedSMul (opGrading 𝓡) ℳ] [SetLike.GradedSMul 𝓡 ℳ] [SMulCommClass R Rᵐᵒᵖ M] in
/-- The boundary of `w ⊗ 1` is the sum of the faces of `w` other than the last, tensored
with `1`: the two faces that involve the last factor cancel. -/
theorem koszulBoundary_tmul_one (p : ℕ) {q : ℤ} {w : chains ℤ R M (p + 1)}
    (hw : w ∈ degree ℤ 𝓡 ℳ (p + 1) q) :
    koszulBoundary 𝓡 ℳ (p + 1) (tmul ℤ R M (p + 1) w 1) =
      tmul ℤ R M p (innerBoundary ℤ R M p w) 1 := by
  rw [koszulBoundary_tmul (p + 1) hw (SetLike.GradedOne.one_mem (A := 𝓡)),
    innerBoundary_succ_tmul, rightMul_tmul_one, leftAction_one, chains_zsmul, mul_zero,
    Int.negOnePow_zero, Units.val_one, mul_one, pow_succ (-1 : ℤ) (p + 1), mul_neg_one,
    neg_zsmul, add_assoc, add_neg_cancel, add_zero]

omit [SetLike.GradedSMul 𝓡 ℳ] [SetLike.GradedSMul (opGrading 𝓡) ℳ] [SMulCommClass R Rᵐᵒᵖ M] in
include hR hM in
/-- Over `R` itself every cycle of positive degree is a boundary, up to scalar relations. -/
theorem koszulCycles_le_koszulBoundaries_self (p : ℕ) (q : ℤ) :
    koszulCycles 𝓡 ℳ 𝓡 (p + 1) q ≤ koszulBoundaries 𝓡 ℳ 𝓡 (p + 1) q := by
  rintro z ⟨hz, hd⟩
  set s : ℤ := (-1 : ℤ) ^ (p + 1) with hs
  have hss : s * s = 1 := by rw [hs, ← mul_pow]; simp
  have hw : (-s) • z ∈ degree ℤ 𝓡 ℳ (p + 1) q := AddSubgroup.zsmul_mem _ hz _
  have h1 : (1 : R) ∈ 𝓡 0 := SetLike.GradedOne.one_mem
  refine AddSubgroup.mem_sup.2 ⟨_, ⟨tmul ℤ R M (p + 1) ((-s) • z) 1,
    tmul_mem_degree_of_eq (add_zero q) hw h1, rfl⟩, z - koszulBoundary 𝓡 ℳ (p + 1)
      (tmul ℤ R M (p + 1) ((-s) • z) 1), ?_, add_sub_cancel _ _⟩
  rw [koszulBoundary_tmul_one p hw, map_zsmul]
  have hy : rightMul ℤ R M p z - (-s) • innerBoundary ℤ R M p z ∈
      scalarRelations 𝓡 ℳ 𝓡 p := by
    have hd' : innerBoundary ℤ R M p z + s • lastFace ℤ R M p (koszulTwist 𝓡 ℳ p z) ∈
        scalarRelations 𝓡 ℳ 𝓡 p := hd
    have h := sub_mem (AddSubgroup.zsmul_mem _ hd' s) (lastFace_sub_rightMul_mem hR hM p hz)
    rw [zsmul_add, ← mul_zsmul, hss, one_zsmul] at h
    rw [neg_zsmul]
    convert h using 1
    abel
  have h₂ := tmul_mem_scalarRelations p hy (1 : R)
  rw [map_sub, LinearMap.sub_apply] at h₂
  convert add_mem (sub_rightMul_tmul_one_mem p h1 hz) h₂ using 1
  abel

/-- The Hochschild homology of a graded-commutative ring over itself vanishes in positive
degrees, also when the ring has elements of odd degree. -/
theorem subsingleton_gradedHochschildHomology_self (hflat : IsFlatByEquations R R)
    (p : ℕ) (q : ℤ) :
    Subsingleton (GradedHochschildHomology 𝓡 𝓡 ℳ hR (mul_smul_one_of_gradedComm hR) hM hflat
      (p + 1) q) :=
  QuotientAddGroup.subsingleton_iff.2
    (AddSubgroup.addSubgroupOf_eq_top.2 (koszulCycles_le_koszulBoundaries_self hR hM p q))

end FoundationalLemmas.HochschildKoszul
