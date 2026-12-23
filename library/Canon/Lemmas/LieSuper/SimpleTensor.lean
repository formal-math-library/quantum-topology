import Canon.LieSuper.Metrized
import Canon.LieSuper.HomogeneousBasis
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Algebra.CharP.Algebra

/-!
# Metrized Lie superalgebras with zero odd part: orthonormal bases and structure constants

A Lie superalgebra with zero odd part, of finite dimension over an algebraically closed field,
metrized by a form `B`, has an orthonormal basis, and a structure constant `B([w i, w j], w k)` in
a basis is not zero when the bracket is not zero.

## Main results

* `LieSuperalgebraB.IsMetrized.exists_orthonormal_homogeneousBasis`: an orthonormal basis exists
  when the odd part is zero and the field is algebraically closed.
* `LieSuperalgebraB.IsMetrized.exists_structure_ne_zero`: a structure constant is not zero when
  the bracket is not zero.
-/

namespace LieSuperalgebraB

section Even

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- When the odd part of a Lie superalgebra is zero, every element is even. -/
theorem mem_part_zero_of_part_one_eq_bot (hodd : g.part 1 = ⊥) (x : L) : x ∈ g.part 0 := by
  have h := g.isCompl.sup_eq_top
  rw [hodd, sup_bot_eq] at h
  rw [h]
  exact Submodule.mem_top

/-- When the odd part is zero, the bracket is antisymmetric. -/
theorem bracket_skew_of_part_one_eq_bot (hodd : g.part 1 = ⊥) (x y : L) :
    g.bracket x y = -g.bracket y x := by
  have h := g.bracket_skew 0 0 x y (mem_part_zero_of_part_one_eq_bot hodd x)
    (mem_part_zero_of_part_one_eq_bot hodd y)
  simpa using h

/-- When the odd part is zero, a form that metrizes the Lie superalgebra is symmetric. -/
theorem IsMetrized.symm_of_part_one_eq_bot (h : g.IsMetrized B) (hodd : g.part 1 = ⊥) (x y : L) :
    B x y = B y x := by
  have h1 := h.supersymmetric 0 0 x y (mem_part_zero_of_part_one_eq_bot hodd x)
    (mem_part_zero_of_part_one_eq_bot hodd y)
  simpa using h1

end Even

section Coordinates

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

omit [DecidableEq ι] in
/-- The bracket of two elements in the coordinates of a basis. -/
theorem bracket_eq_sum_repr (w : Module.Basis ι K L) (x y : L) :
    g.bracket x y = ∑ i, ∑ j, (w.repr x i * w.repr y j) • g.bracket (w i) (w j) := by
  conv_lhs => rw [← w.sum_repr x, ← w.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

end Coordinates

section StructureNeZero

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- For a metrized Lie superalgebra whose bracket is not zero, some structure constant
`B([w i, w j], w k)` in a basis `w` is not zero. -/
theorem IsMetrized.exists_structure_ne_zero (h : g.IsMetrized B)
    (hbr : ∃ x y : L, g.bracket x y ≠ 0) (w : Module.Basis ι K L) :
    ∃ i j k, B (g.bracket (w i) (w j)) (w k) ≠ 0 := by
  by_contra hex
  have hall : ∀ i j k, B (g.bracket (w i) (w j)) (w k) = 0 := fun i j k =>
    by_contra fun hne => hex ⟨i, j, k, hne⟩
  obtain ⟨x, y, hxy⟩ := hbr
  have h0 : ∀ i j, g.bracket (w i) (w j) = 0 := by
    intro i j
    refine h.nondegenerate.1 _ fun z => ?_
    have e : B (g.bracket (w i) (w j)) z = B (g.bracket (w i) (w j)) (∑ k, w.repr z k • w k) := by
      rw [w.sum_repr]
    rw [e, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_smul, hall, smul_zero]
  apply hxy
  rw [bracket_eq_sum_repr w x y]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [h0, smul_zero]

end StructureNeZero

section Orthonormal

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- A metrized Lie superalgebra with zero odd part, of finite dimension over an algebraically
closed field, has an orthonormal basis; all its vectors are even. -/
theorem IsMetrized.exists_orthonormal_homogeneousBasis [IsAlgClosed K] [FiniteDimensional K L]
    (h : g.IsMetrized B) (hodd : g.part 1 = ⊥) :
    ∃ (d : ℕ) (b : g.HomogeneousBasis (Fin d)), (∀ i, b.degree i = 0) ∧
      ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0 := by
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have h2 : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hsymm : LinearMap.IsSymm B :=
    LinearMap.BilinForm.isSymm_iff.mp ⟨fun x y => h.symm_of_part_one_eq_bot hodd x y⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  have hne : ∀ i, B (v i) (v i) ≠ 0 := fun i =>
    LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate hv h.nondegenerate i
  choose s hs using fun i => IsAlgClosed.exists_eq_mul_self (B (v i) (v i))
  have hs0 : ∀ i, s i ≠ 0 := fun i h0 => hne i (by rw [hs i, h0, mul_zero])
  refine ⟨_, ⟨v.unitsSMul (fun i => (Units.mk0 (s i) (hs0 i))⁻¹), fun _ => 0,
    fun i => mem_part_zero_of_part_one_eq_bot hodd _⟩, fun _ => rfl, fun i j => ?_⟩
  show B (v.unitsSMul (fun i => (Units.mk0 (s i) (hs0 i))⁻¹) i)
    (v.unitsSMul (fun i => (Units.mk0 (s i) (hs0 i))⁻¹) j) = _
  rw [Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply, Units.smul_def, Units.smul_def]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val,
    Units.val_mk0]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, hs i]
    field_simp [hs0 i]
  · rw [if_neg hij, hv hij, mul_zero, mul_zero]

end Orthonormal

end LieSuperalgebraB
