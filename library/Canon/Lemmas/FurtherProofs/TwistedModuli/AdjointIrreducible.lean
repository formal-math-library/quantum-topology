/-
Families of unitary matrices without invariant subspaces in the trace-free matrices.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Tensor products with an adjoint-irreducible family

Let conjugation by the members of a family `σ` of unitary matrices leave no subspace of the
trace-free matrices invariant.  Then invariant spaces of matrices of small dimension consist of
scalar matrices, and a matrix that intertwines the tensor products of two small families with `σ` is
the tensor product of one that intertwines these families with the identity.

## Main definition

* `TwistedModuli.IsAdjointIrreducible`

## Main results

* `TwistedModuli.IsAdjointIrreducible.eq_smul_one`
* `TwistedModuli.IsAdjointIrreducible.exists_eq_kronecker_one`
-/

open Matrix
open scoped Kronecker

namespace TwistedModuli

/-- Conjugation by the members of the family leaves no subspace of the trace-free matrices
invariant. -/
def IsAdjointIrreducible {X r : Type*} [Fintype r] (σ : X → Matrix r r ℂ) : Prop :=
  ∀ W : Submodule ℂ (Matrix r r ℂ), (∀ x, ∀ A ∈ W, σ x * A * star (σ x) ∈ W) →
    (∀ A ∈ W, A.trace = 0) → W = ⊥ ∨ ∀ A : Matrix r r ℂ, A.trace = 0 → A ∈ W

variable {X a b r : Type*} [Fintype a] [Fintype b] [Fintype r] [DecidableEq b] [DecidableEq r]
  {σ : X → Matrix r r ℂ}

/-- **Invariant spaces of matrices of small dimension consist of scalar matrices.** -/
theorem IsAdjointIrreducible.eq_smul_one [Nonempty r] (hσ : IsAdjointIrreducible σ)
    (hu : ∀ x, σ x ∈ unitaryGroup r ℂ) {W : Submodule ℂ (Matrix r r ℂ)}
    (hW : ∀ x, ∀ A ∈ W, σ x * A * star (σ x) ∈ W)
    (hr : Module.finrank ℂ W + 1 < Fintype.card r ^ 2) {A : Matrix r r ℂ} (hA : A ∈ W) :
    A = (A.trace * (Fintype.card r : ℂ)⁻¹) • 1 := by
  -- the trace-free part of a matrix
  let P : Matrix r r ℂ →ₗ[ℂ] Matrix r r ℂ :=
    LinearMap.id - (traceLinearMap r ℂ ℂ).smulRight ((Fintype.card r : ℂ)⁻¹ • 1)
  have hP (A) : P A = A - A.trace • (Fintype.card r : ℂ)⁻¹ • 1 := rfl
  have h := hσ (W.map P) (by
    rintro x _ ⟨B, hB, rfl⟩
    refine ⟨_, hW x B hB, ?_⟩
    rw [hP, hP, trace_mul_comm, ← mul_assoc, mem_unitaryGroup_iff'.1 (hu x), one_mul]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      mem_unitaryGroup_iff.1 (hu x)]) (by
    rintro _ ⟨B, hB, rfl⟩
    rw [hP, trace_sub, trace_smul, trace_smul, trace_one, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_one, sub_self])
  rcases h with h | h
  · rw [mul_smul, ← sub_eq_zero]
    exact (Submodule.mem_bot ℂ).1 (h ▸ Submodule.mem_map_of_mem hA)
  · exfalso
    have h1 : LinearMap.ker (traceLinearMap r ℂ ℂ) ≤ W.map P := fun B hB => h B hB
    have h2 := (traceLinearMap r ℂ ℂ).finrank_range_add_finrank_ker
    have h3 := (Submodule.finrank_le (LinearMap.range (traceLinearMap r ℂ ℂ))).trans_eq
      (Module.finrank_self ℂ)
    have h4 := (Submodule.finrank_mono h1).trans (Submodule.finrank_map_le _ _)
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at h2
    omega

/-- The block of a matrix at two indices. -/
def block (T : Matrix (b × r) (a × r) ℂ) (i : b) (j : a) : Matrix r r ℂ :=
  of fun p q => T (i, p) (j, q)

omit [Fintype a] [DecidableEq r] in
theorem block_one_kronecker_mul (U : Matrix r r ℂ) (T : Matrix (b × r) (a × r) ℂ) (i : b)
    (j : a) : block ((1 : Matrix b b ℂ) ⊗ₖ U * T) i j = U * block T i j := by
  ext p q
  simp [block, mul_apply, Fintype.sum_prod_type, one_apply]

omit [Fintype b] [DecidableEq b] [DecidableEq r] in
theorem block_mul_one_kronecker [DecidableEq a] (U : Matrix r r ℂ) (T : Matrix (b × r) (a × r) ℂ)
    (i : b) (j : a) : block (T * (1 : Matrix a a ℂ) ⊗ₖ U) i j = block T i j * U := by
  ext p q
  simp [block, mul_apply, Fintype.sum_prod_type, one_apply]

omit [Fintype a] [DecidableEq b] in
theorem block_kronecker_one_mul (C : Matrix b b ℂ) (T : Matrix (b × r) (a × r) ℂ) (l : b)
    (j : a) : block (C ⊗ₖ (1 : Matrix r r ℂ) * T) l j = ∑ i, C l i • block T i j := by
  ext p q
  simp [block, mul_apply, Fintype.sum_prod_type, one_apply, Matrix.sum_apply]

omit [Fintype b] [DecidableEq b] in
theorem block_mul_kronecker_one (A : Matrix a a ℂ) (T : Matrix (b × r) (a × r) ℂ) (i : b)
    (j : a) : block (T * A ⊗ₖ (1 : Matrix r r ℂ)) i j = ∑ k, A k j • block T i k := by
  ext p q
  simp [block, mul_apply, Fintype.sum_prod_type, one_apply, Matrix.sum_apply, mul_comm]

/-- **Intertwiners of tensor products** of two small families with an adjoint-irreducible family
are tensor products with the identity. -/
theorem IsAdjointIrreducible.exists_eq_kronecker_one [Nonempty r] (hσ : IsAdjointIrreducible σ)
    (hu : ∀ x, σ x ∈ unitaryGroup r ℂ)
    (hr : Fintype.card b * Fintype.card a + 1 < Fintype.card r ^ 2) {A : X → Matrix a a ℂ}
    {B : X → Matrix b b ℂ} (hB : ∀ x, IsUnit (B x)) {T : Matrix (b × r) (a × r) ℂ}
    (hT : ∀ x, B x ⊗ₖ σ x * T = T * A x ⊗ₖ σ x) :
    ∃ S : Matrix b a ℂ, T = S ⊗ₖ (1 : Matrix r r ℂ) := by
  classical
  let W : Submodule ℂ (Matrix r r ℂ) :=
    Submodule.span ℂ (Set.range fun p : b × a => block T p.1 p.2)
  have hTW (i j) : block T i j ∈ W := Submodule.subset_span ⟨(i, j), rfl⟩
  have hW : ∀ x, ∀ C ∈ W, σ x * C * star (σ x) ∈ W := by
    intro x C hC
    induction hC using Submodule.span_induction with
    | zero => simp
    | add C D _ _ hC hD =>
      rw [mul_add, add_mul]
      exact add_mem hC hD
    | smul c C _ hC =>
      rw [mul_smul_comm, smul_mul_assoc]
      exact W.smul_mem c hC
    | mem C hC =>
      obtain ⟨⟨l, j⟩, rfl⟩ := hC
      obtain ⟨B', hB'⟩ := hB x
      have h1 : (1 : Matrix b b ℂ) ⊗ₖ σ x * (T * (1 : Matrix a a ℂ) ⊗ₖ star (σ x)) =
          B'⁻¹.1 ⊗ₖ (1 : Matrix r r ℂ) * (T * A x ⊗ₖ (1 : Matrix r r ℂ)) := by
        have h2 : (1 : Matrix b b ℂ) ⊗ₖ σ x =
            B'⁻¹.1 ⊗ₖ (1 : Matrix r r ℂ) * B x ⊗ₖ σ x := by
          rw [← mul_kronecker_mul, ← hB', Units.inv_mul, one_mul]
        rw [h2, Matrix.mul_assoc, ← Matrix.mul_assoc _ T, hT, Matrix.mul_assoc T,
          ← mul_kronecker_mul, mul_one, mem_unitaryGroup_iff.1 (hu x)]
      have h2 := congrArg (fun M => block M l j) h1
      simp only [block_one_kronecker_mul, block_mul_one_kronecker, block_kronecker_one_mul,
        block_mul_kronecker_one, ← Matrix.mul_assoc] at h2
      exact h2 ▸ sum_mem fun k _ => W.smul_mem _ (sum_mem fun i _ => W.smul_mem _ (hTW i k))
  have h1 : Module.finrank ℂ W + 1 < Fintype.card r ^ 2 := by
    refine lt_of_le_of_lt (Nat.succ_le_succ ?_) hr
    exact (finrank_range_le_card _).trans_eq (Fintype.card_prod _ _)
  refine ⟨of fun i j => (block T i j).trace * (Fintype.card r : ℂ)⁻¹, ?_⟩
  ext ⟨i, p⟩ ⟨j, q⟩
  exact congrFun (congrFun (hσ.eq_smul_one hu hW h1 (hTW i j)) p) q

end TwistedModuli
