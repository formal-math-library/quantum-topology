/-
Determinants with values in the products of several factors.
-/
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Determinants with respect to a product

A product of several factors with values in a module gives a determinant of a square array of
elements: the sum over the permutations, with signs, of the products.  It is alternating in the
columns.  A derivation of the products that recombines the columns multiplies it by the trace.

## Main definition

* `LaszloVacuum.formDet`: the determinant.

## Main result

* `LaszloVacuum.apply_formDet`: a derivation multiplies the determinant by a trace.
-/

noncomputable section

open Function

namespace LaszloVacuum

variable {k E F ι : Type*} [Field k] [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
  [Fintype ι] [DecidableEq ι]

/-- The determinant of a square of elements with respect to a product of several factors. -/
def formDet (P : MultilinearMap k (fun _ : ι => E) F) : (ι → E) [⋀^ι]→ₗ[k] F :=
  MultilinearMap.alternatization (P.compLinearMap fun i => LinearMap.proj i)

/-- The determinant as a sum over permutations. -/
theorem formDet_apply (P : MultilinearMap k (fun _ : ι => E) F) (ψ : ι → ι → E) :
    formDet P ψ = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • P fun i => ψ (σ i) i := by
  rw [formDet, MultilinearMap.alternatization_apply]
  rfl

/-- **A derivation of the factors that recombines the columns** multiplies the determinant by the
trace. -/
theorem apply_formDet {P : MultilinearMap k (fun _ : ι => E) F} {δ : E →ₗ[k] E} {δ' : F →ₗ[k] F}
    (h : ∀ v, δ' (P v) = ∑ i, P (update v i (δ (v i)))) {ψ : ι → ι → E} {M : Matrix ι ι k}
    (hM : ∀ j i, δ (ψ j i) = ∑ l, M l j • ψ l i) : δ' (formDet P ψ) = M.trace • formDet P ψ := by
  have h1 : δ' (formDet P ψ) = ∑ j, formDet P (update ψ j fun i => δ (ψ j i)) := by
    simp only [formDet_apply, map_sum, LinearMap.map_smul_of_tower, h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    refine (Finset.sum_congr rfl fun i _ => congrArg P (funext fun l => ?_)).trans
      (Equiv.sum_comp σ fun j => P fun i => update ψ j (fun i => δ (ψ j i)) (σ i) i)
    rcases eq_or_ne l i with rfl | hl
    · rw [update_self, update_self]
    · rw [update_of_ne hl, update_of_ne (σ.injective.ne hl)]
  rw [h1, Matrix.trace, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : (fun i => δ (ψ j i)) = ∑ l, M l j • ψ l := by
    ext i
    rw [hM, Finset.sum_apply]
    rfl
  rw [h2, AlternatingMap.map_update_sum, Finset.sum_eq_single j]
  · rw [AlternatingMap.map_update_smul, update_eq_self]
    rfl
  · intro l _ hl
    rw [AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ hl.symm, smul_zero]
  · simp

end LaszloVacuum
