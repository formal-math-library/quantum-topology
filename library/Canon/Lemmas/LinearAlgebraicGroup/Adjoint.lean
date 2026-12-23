/-
Conjugation by an element of a group of complex matrices preserves the Lie algebra of the group.
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Canon.LinearAlgebraicGroup.LieAlgebra

/-!
# Conjugation and the Lie algebra of a group of matrices

For a subgroup `G` of `GL n ℂ`, an element `g` of `G` and a matrix `x` of the Lie algebra of `G`,
the conjugate `g x g⁻¹` lies in the Lie algebra of `G` again: conjugation by `g` respects sums,
scalar multiples and commutators, and it takes a matrix whose one-parameter group lies in `G` to
another one, since `exp (t g x g⁻¹) = g exp (t x) g⁻¹`.

* `LinearAlgebraicGroup.mem_matrices`: the matrix of an element of `G` lies in `matrices G`.
* `LinearAlgebraicGroup.conj_mem_lieAlgebra_of_mem`: `g x g⁻¹` lies in the Lie algebra of `G`.
-/

open scoped Matrix.Norms.L2Operator

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of an element of a subgroup `G` of `GL n ℂ` belongs to `matrices G`. -/
theorem mem_matrices (G : Subgroup (GL n ℂ)) {g : GL n ℂ} (hg : g ∈ G) :
    (g : Matrix n n ℂ) ∈ matrices G :=
  ⟨g, hg, rfl⟩

attribute [local instance] LieRing.ofAssociativeRing in
/-- Conjugation by an element `g` of a subgroup `G` of `GL n ℂ` preserves the Lie algebra of `G`:
if `x` lies in it, so does `g x g⁻¹`. -/
theorem conj_mem_lieAlgebra_of_mem (G : Subgroup (GL n ℂ)) {g : GL n ℂ} (hg : g ∈ G)
    {x : Matrix n n ℂ} (hx : x ∈ lieAlgebra G) :
    (g : Matrix n n ℂ) * x * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) ∈ lieAlgebra G := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    refine LieSubalgebra.subset_lieSpan fun t => ?_
    have e : t • ((g : Matrix n n ℂ) * x * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ)) =
        (g : Matrix n n ℂ) * (t • x) * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [e, Matrix.exp_units_conj]
    exact mul_mem (mul_mem (mem_matrices G hg) (hx t)) (mem_matrices G (inv_mem hg))
  | zero =>
    rw [mul_zero, zero_mul]
    exact LieSubalgebra.zero_mem _
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact LieSubalgebra.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact LieSubalgebra.smul_mem _ a hx
  | lie x y _ _ hx hy =>
    have e : (g : Matrix n n ℂ) * ⁅x, y⁆ * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) =
        ⁅(g : Matrix n n ℂ) * x * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ),
          (g : Matrix n n ℂ) * y * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ)⁆ := by
      have h1 : ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) * (g : Matrix n n ℂ) = 1 := Units.inv_mul g
      have h2 : ∀ a b : Matrix n n ℂ,
          (g : Matrix n n ℂ) * a * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) *
            ((g : Matrix n n ℂ) * b * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ)) =
          (g : Matrix n n ℂ) * (a * b) * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) := fun a b => by
        calc (g : Matrix n n ℂ) * a * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) *
              ((g : Matrix n n ℂ) * b * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ))
            = (g : Matrix n n ℂ) * a * (((g⁻¹ : GL n ℂ) : Matrix n n ℂ) * (g : Matrix n n ℂ)) *
                b * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) := by simp only [mul_assoc]
          _ = (g : Matrix n n ℂ) * (a * b) * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
            rw [h1, mul_one, mul_assoc (g : Matrix n n ℂ) a b]
      rw [Ring.lie_def, Ring.lie_def, h2, h2, mul_sub, sub_mul]
    rw [e]
    exact LieSubalgebra.lie_mem _ hx hy

end LinearAlgebraicGroup
