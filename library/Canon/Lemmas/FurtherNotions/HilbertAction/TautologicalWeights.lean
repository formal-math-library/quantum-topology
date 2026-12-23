/-
The characters of the tautological bundles at the fixed points of the Hilbert schemes of the plane.
-/
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# The characters of the tautological bundles

## Main results

* `Supplements.HilbertKTheory.injective_sum_cells`: a diagram is determined by the character of
  the tautological bundle at its fixed point.
* `Supplements.HilbertKTheory.mem_span_sum_pow_smul`: combinations with the powers of different
  numbers as coefficients span everything.
-/

noncomputable section

namespace Supplements.HilbertKTheory

variable {K V : Type*} [Field K] [AddCommMonoid V] [Module K V] {q t : K}

/-- The sums of the characters of the boxes are different for different diagrams. -/
theorem injective_sum_cells [Algebra ℚ K] (hqt : AlgebraicIndependent ℚ ![q, t]) :
    Function.Injective fun ν : YoungDiagram => ∑ b ∈ ν.cells, q ^ b.2 * t ^ b.1 := by
  intro ν μ h
  let m (b : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 b.2 + Finsupp.single 1 b.1
  have hm : Function.Injective m := fun b b' h => by
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp [m] at h0 h1
    exact Prod.ext h1 h0
  have h1 (ν : YoungDiagram) : MvPolynomial.aeval ![q, t]
      (∑ b ∈ ν.cells, MvPolynomial.monomial (m b) (1 : ℚ)) = ∑ b ∈ ν.cells, q ^ b.2 * t ^ b.1 := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MvPolynomial.aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two]
    simp [m]
  have h2 := hqt ((h1 ν).trans (h.trans (h1 μ).symm))
  refine YoungDiagram.ext (Finset.ext fun b => ?_)
  have h3 (ν : YoungDiagram) : MvPolynomial.coeff (m b)
      (∑ b ∈ ν.cells, MvPolynomial.monomial (m b) (1 : ℚ)) = if b ∈ ν.cells then 1 else 0 := by
    simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hm.eq_iff]
  have h4 := congrArg (MvPolynomial.coeff (m b)) h2
  rw [h3, h3] at h4
  split_ifs at h4 with h5 h6 h6 <;> simp_all

/-- The combinations with powers of different numbers as coefficients span everything. -/
theorem mem_span_sum_pow_smul {ι : Type*} [Fintype ι] {a c : ι → K} (ha : Function.Injective a)
    (hc : ∀ i, c i ≠ 0) (x : ι → V) (i : ι) :
    x i ∈ Submodule.span K (Set.range fun k : ℕ => ∑ j, (a j ^ k * c j) • x j) := by
  classical
  set p := Lagrange.basis Finset.univ a i
  have h (j : ι) : ∑ k ∈ p.support, ((c i)⁻¹ * p.coeff k) • (a j ^ k * c j) • x j =
      ((c i)⁻¹ * c j * p.eval (a j)) • x j := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]
    congr 1
    ring
  have h1 : x i = ∑ k ∈ p.support, ((c i)⁻¹ * p.coeff k) • ∑ j, (a j ^ k * c j) • x j := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h j, Finset.sum_eq_single i]
    · rw [Lagrange.eval_basis_self ha.injOn (Finset.mem_univ i), mul_one, inv_mul_cancel₀ (hc i),
        one_smul]
    · intro j _ hj
      rw [Lagrange.eval_basis_of_ne hj.symm (Finset.mem_univ j), mul_zero, zero_smul]
    · simp
  rw [h1]
  exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end Supplements.HilbertKTheory

end
