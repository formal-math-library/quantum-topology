/-
The Laurent polynomials over the rationals as a graded Lie algebra.
-/
import Canon.Algebra.Lie.Graded.IntGraded
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Ring.Int.Parity

/-!
# The Laurent polynomials as a graded Lie algebra

The commutative algebra `ℚ[T, T⁻¹]`, graded over `ℤ` by the exponent of `T`, with its graded
commutator `[a, b] = ab - (-1)^{|a||b|} ba = 2 a₋ b₋` (where `a₋` is the part of `a` of odd
degree), is a graded Lie algebra in the sense of `GradedLie.IsGradedLieAlgebra`. So is the same
module with the opposite bracket `-[a, b]`. The multiplication is no Lie bracket for this grading.

The substitution `T ↦ T³` commutes with the bracket and triples degrees.

These facts are the examples on which the morphisms of graded Lie algebras
(`GradedLie.IsLieHom`) are tested.
-/

noncomputable section

namespace GradedLie

namespace Laurent

/-- The Laurent polynomials `ℚ[T, T⁻¹]`. -/
abbrev P : Type := AddMonoidAlgebra ℚ ℤ

/-- The grading of `ℚ[T, T⁻¹]` by the exponent of `T`. -/
abbrev Pg : ℤ → Submodule ℚ P := AddMonoidAlgebra.grade ℚ

/-- The variable `T`. -/
def T : P := AddMonoidAlgebra.single 1 1

/-- The projection of `ℚ[T, T⁻¹]` onto its part of odd degree. -/
def oddProj : P →ₗ[ℚ] P :=
  DirectSum.toModule ℚ ℤ P (fun i => if i % 2 = 1 then (Pg i).subtype else 0) ∘ₗ
    (DirectSum.decomposeLinearEquiv Pg).toLinearMap

/-- The graded commutator of the commutative graded algebra `ℚ[T, T⁻¹]`: `[a, b] = 2 a₋ b₋`,
where `a₋` is the part of `a` of odd degree. -/
def superComm : P →ₗ[ℚ] P →ₗ[ℚ] P :=
  (2 : ℚ) • (LinearMap.mul ℚ P).compl₁₂ oddProj oddProj

/-- On an element of degree `i` the odd projection is the identity for odd `i` and zero for
even `i`. -/
theorem oddProj_of_mem {x : P} {i : ℤ} (hx : x ∈ Pg i) :
    oddProj x = if i % 2 = 1 then x else 0 := by
  simp only [oddProj, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem Pg hx, ← DirectSum.lof_eq_of ℚ,
    DirectSum.toModule_lof]
  split_ifs <;> simp

/-- `T` has degree `1`. -/
theorem T_mem : T ∈ Pg 1 :=
  AddMonoidAlgebra.single_mem_grade 1 1

/-- `[T, T] = 2T²`. -/
theorem superComm_T_T : superComm T T = (2 : ℚ) • (T * T) := by
  simp [superComm, oddProj_of_mem T_mem]

/-- `T² ≠ 0`. -/
theorem T_mul_T_ne_zero : T * T ≠ 0 := by
  rw [T, AddMonoidAlgebra.single_mul_single]
  simp

/-- On elements of degrees `i` and `k` the bracket is `2xy` if `i` and `k` are odd, and `0`
otherwise. -/
theorem superComm_of_mem {i k : ℤ} {x y : P} (hx : x ∈ Pg i) (hy : y ∈ Pg k) :
    superComm x y = if i % 2 = 1 ∧ k % 2 = 1 then (2 : ℚ) • (x * y) else 0 := by
  simp only [superComm, LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    oddProj_of_mem hx, oddProj_of_mem hy]
  by_cases hi : i % 2 = 1 <;> by_cases hk : k % 2 = 1 <;> simp [hi, hk]

/-- On elements of degrees `i` and `k` the bracket is the graded commutator
`xy - (-1)^{ik} yx`. -/
theorem superComm_eq_gradedCommutator {i k : ℤ} {x y : P} (hx : x ∈ Pg i) (hy : y ∈ Pg k) :
    superComm x y = x * y - (-1 : ℤˣ) ^ (i * k) • (y * x) := by
  simp only [superComm_of_mem hx hy, mul_comm y x]
  rcases Int.emod_two_eq_zero_or_one i with hi | hi <;>
    rcases Int.emod_two_eq_zero_or_one k with hk | hk
  · simp [hi, hk, (Int.even_mul.mpr (Or.inl (Int.even_iff.mpr hi))).neg_one_zpow]
  · simp [hi, hk, (Int.even_mul.mpr (Or.inl (Int.even_iff.mpr hi))).neg_one_zpow]
  · simp [hi, hk, (Int.even_mul.mpr (Or.inr (Int.even_iff.mpr hk))).neg_one_zpow]
  · simp [hi, hk, (Int.odd_mul.mpr ⟨Int.odd_iff.mpr hi, Int.odd_iff.mpr hk⟩).neg_one_zpow,
      two_smul]

/-- The bracket of elements of degrees `i` and `k` has degree `i + k`. -/
theorem superComm_mem {i k : ℤ} {x y : P} (hx : x ∈ Pg i) (hy : y ∈ Pg k) :
    superComm x y ∈ Pg (i + k) := by
  rw [superComm_of_mem hx hy]
  split_ifs
  · exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded hx hy)
  · exact Submodule.zero_mem _

/-- `ℚ[T, T⁻¹]`, graded by the exponent, is a graded Lie algebra under its graded commutator
(the embedding is the identity). -/
theorem isGradedLieAlgebra_superComm : IsGradedLieAlgebra Pg superComm :=
  ⟨DirectSum.Decomposition.isInternal Pg, fun _ _ _ hx _ hy => superComm_mem hx hy,
    P, inferInstance, inferInstance, Pg, inferInstance, LinearMap.id, Function.injective_id,
    fun _ _ hx => hx, fun _ _ _ hx _ hy => by
      simpa only [LinearMap.id_apply] using superComm_eq_gradedCommutator hx hy⟩

/-- `ℚ[T, T⁻¹]` with the opposite bracket `-[x, y]` is a graded Lie algebra (the embedding is
`x ↦ -x`). -/
theorem isGradedLieAlgebra_neg_superComm : IsGradedLieAlgebra Pg (-superComm) :=
  ⟨DirectSum.Decomposition.isInternal Pg,
    fun _ _ _ hx _ hy => by
      simpa only [LinearMap.neg_apply] using neg_mem (superComm_mem hx hy),
    P, inferInstance, inferInstance, Pg, inferInstance, -LinearMap.id,
    fun a b h => by simpa using h, fun _ _ hx => by simpa using neg_mem hx,
    fun _ _ _ hx _ hy => by
      simp only [LinearMap.neg_apply, LinearMap.id_apply, neg_neg, neg_mul_neg,
        superComm_eq_gradedCommutator hx hy]⟩

/-- The multiplication of `ℚ[T, T⁻¹]` is no Lie bracket for this grading: `1` has degree `0` and
`1 · 1 = 1 ≠ 0`. -/
theorem not_isGradedLieAlgebra_mul : ¬ IsGradedLieAlgebra Pg (LinearMap.mul ℚ P) := by
  rintro ⟨-, -, A, _, _, 𝒜, _, j, hj, -, hb⟩
  have h := hb 0 0 1 SetLike.GradedOne.one_mem 1 SetLike.GradedOne.one_mem
  rw [LinearMap.mul_apply', mul_one, mul_zero, zpow_zero, one_smul, sub_self] at h
  exact one_ne_zero (hj (h.trans (map_zero j).symm))

/-- The substitution `T ↦ T³`, an endomorphism of the algebra `ℚ[T, T⁻¹]`. -/
def cube : P →ₐ[ℚ] P :=
  AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (zmultiplesHom ℤ (3 : ℤ))

/-- The substitution `T ↦ T³` sends `r T^n` to `r T^{3n}`. -/
theorem cube_single (n : ℤ) (r : ℚ) :
    cube (AddMonoidAlgebra.single n r) = AddMonoidAlgebra.single (n * 3) r := by
  simp [cube, AddMonoidAlgebra.mapDomainAlgHom_apply, zmultiplesHom_apply]

/-- The substitution `T ↦ T³` commutes with the projection onto the part of odd degree. -/
theorem cube_oddProj (x : P) : cube (oddProj x) = oddProj (cube x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | single n r =>
    rw [oddProj_of_mem (AddMonoidAlgebra.single_mem_grade n r), cube_single,
      oddProj_of_mem (AddMonoidAlgebra.single_mem_grade (n * 3) r)]
    by_cases hn : n % 2 = 1
    · rw [if_pos hn, if_pos (by omega), cube_single]
    · rw [if_neg hn, if_neg (by omega), map_zero]

/-- The substitution `T ↦ T³` commutes with the graded commutator. -/
theorem cube_superComm (x y : P) : cube (superComm x y) = superComm (cube x) (cube y) := by
  simp only [superComm, LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    map_smul, map_mul, cube_oddProj]

/-- The substitution `T ↦ T³` sends `T`, of degree `1`, to an element that is not of
degree `1`. -/
theorem cube_T_not_mem : cube T ∉ Pg 1 := by
  rw [T, cube_single, AddMonoidAlgebra.mem_grade_iff]
  intro h
  have h3 : (3 : ℤ) ∈ (AddMonoidAlgebra.single (1 * 3 : ℤ) (1 : ℚ)).coeff.support := by simp
  have := h h3
  simp at this

end Laurent

end GradedLie
