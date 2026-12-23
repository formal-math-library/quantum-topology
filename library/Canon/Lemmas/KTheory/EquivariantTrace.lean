/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Equivariant.Idempotent
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Traces and characters on equivariant `K_0`

A linear functional `t` on a complex algebra `R` with `t (a b) = t (b a)` gives a homomorphism
from the equivariant `K_0` of `R` to `ℂ`, which sends the class of an idempotent matrix `e` to
`t (tr e)`.  For the trivial action on `ℂ` each element `g` of the group gives the character
`[e, ρ] ↦ tr (ρ(g) e)`, the value at `g` of the character of the representation on the image of
`e`.
-/

open Matrix

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G] {R : Type*} [Semiring R] [Algebra ℂ R]
  {α : G →* (R →ₐ[ℂ] R)}

/-- For a functional `t` with `t (a b) = t (b a)` and rectangular matrices `u` and `v`, the
values of `t` on the traces of `v u` and `u v` agree. -/
theorem map_trace_mul_comm (t : R →ₗ[ℂ] ℂ) (ht : ∀ a b, t (a * b) = t (b * a)) {m n : ℕ}
    (u : Matrix (Fin n) (Fin m) R) (v : Matrix (Fin m) (Fin n) R) :
    t (Matrix.trace (v * u)) = t (Matrix.trace (u * v)) := by
  simp only [Matrix.trace, diag_apply, mul_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ht _ _

/-- The trace of a block matrix, with its index set `Fin m ⊕ Fin n` identified with
`Fin (m + n)`, is the sum of the traces of the diagonal blocks. -/
theorem trace_reindex_fromBlocks {A : Type*} [AddCommMonoid A] {m n : ℕ}
    (M₁₁ : Matrix (Fin m) (Fin m) A) (M₁₂ : Matrix (Fin m) (Fin n) A)
    (M₂₁ : Matrix (Fin n) (Fin m) A) (M₂₂ : Matrix (Fin n) (Fin n) A) :
    Matrix.trace (reindex finSumFinEquiv finSumFinEquiv (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂)) =
      Matrix.trace M₁₁ + Matrix.trace M₂₂ := by
  simp only [Matrix.trace, diag_apply, reindex_apply, submatrix_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₂]

/-- The trace of the direct sum of two equivariant idempotents is the sum of the traces. -/
theorem EquivariantIdempotent.trace_sum (P Q : EquivariantIdempotent α) :
    Matrix.trace (P.sum Q).matrix = Matrix.trace P.matrix + Matrix.trace Q.matrix :=
  trace_reindex_fromBlocks _ _ _ _

namespace EquivariantIdempotent

/-- The matrix of the direct sum of two equivariant idempotents is the block matrix of their
matrices, with its index set `Fin m ⊕ Fin n` identified with `Fin (m + n)`. -/
theorem sum_matrix (P Q : EquivariantIdempotent α) :
    (P.sum Q).matrix =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks P.matrix 0 0 Q.matrix) :=
  rfl

/-- The matrix of an equivariant idempotent with the trivial representation is fixed by the
group: `α_g(e) = e` for all `g`. -/
theorem map_matrix_eq_of_rep_eq_one (P : EquivariantIdempotent α) (h : P.rep = 1) (g : G) :
    P.matrix.map (α g) = P.matrix := by
  have h2 := P.equivariant g
  rw [h, MonoidHom.one_apply, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,
    Matrix.mul_one] at h2
  exact h2

/-- An equivariant idempotent with matrix zero is equivalent to its direct sum with itself:
both have the zero module as image. -/
theorem sum_self_equivalent_of_matrix_eq_zero (P : EquivariantIdempotent α)
    (h : P.matrix = 0) : (P.sum P).Equivalent P := by
  have hs : (P.sum P).matrix = 0 := by
    rw [sum_matrix, h, fromBlocks_zero]
    rfl
  refine ⟨0, 0, ?_, ?_, fun g => ?_, fun g => ?_⟩
  · rw [hs, Matrix.zero_mul]
  · rw [h, Matrix.zero_mul]
  · rw [Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Matrix.zero_mul]
  · rw [Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Matrix.zero_mul]

/-- Two free modules `R ⊗ ℂ^m` and `R ⊗ ℂ^n` with representations `ρ` and `σ` are equivalent
when matrices `u` and `v` over `R`, inverse to each other, intertwine the actions. -/
theorem ofRep_equivalent {m n : ℕ} {ρ : G →* Matrix (Fin m) (Fin m) ℂ}
    {σ : G →* Matrix (Fin n) (Fin n) ℂ} (hρ : Continuous ρ) (hσ : Continuous σ)
    (u : Matrix (Fin n) (Fin m) R) (v : Matrix (Fin m) (Fin n) R) (hvu : v * u = 1)
    (huv : u * v = 1)
    (hu : ∀ g, (σ g).map (algebraMap ℂ R) * u.map (α g) = u * (ρ g).map (algebraMap ℂ R))
    (hv : ∀ g, (ρ g).map (algebraMap ℂ R) * v.map (α g) = v * (σ g).map (algebraMap ℂ R)) :
    (ofRep α ρ hρ).Equivalent (ofRep α σ hσ) :=
  ⟨u, v, hvu, huv, hu, hv⟩

end EquivariantIdempotent

namespace equivariantK0

/-- An equivariant idempotent whose matrix is zero has class zero: its image is the zero
module. -/
theorem of_eq_zero_of_matrix_eq_zero (P : EquivariantIdempotent α) (h : P.matrix = 0) :
    of P = 0 := by
  have h2 := of_eq_of_equivalent (P.sum_self_equivalent_of_matrix_eq_zero h)
  rw [of_sum] at h2
  exact add_eq_right.1 h2

/-- The homomorphism from the equivariant `K_0` of `R` to `ℂ` given by a linear functional `t`
with `t (a b) = t (b a)`: the class of an idempotent matrix `e` goes to `t (tr e)`. -/
def traceHom (t : R →ₗ[ℂ] ℂ) (ht : ∀ a b, t (a * b) = t (b * a)) : equivariantK0 α →+ ℂ :=
  lift (fun P => t (Matrix.trace P.matrix))
    (by
      rintro P Q ⟨u, v, hvu, huv, -, -⟩
      rw [← hvu, ← huv]
      exact map_trace_mul_comm t ht u v)
    (fun P Q => by rw [EquivariantIdempotent.trace_sum, map_add])

/-- On the class of an equivariant idempotent with matrix `e` the homomorphism of `t` is
`t (tr e)`. -/
@[simp]
theorem traceHom_of (t : R →ₗ[ℂ] ℂ) (ht : ∀ a b, t (a * b) = t (b * a))
    (P : EquivariantIdempotent α) : traceHom t ht (of P) = t (Matrix.trace P.matrix) :=
  lift_of _ _ _ P

/-- The character at `g` on the equivariant `K_0` of `ℂ` with the trivial action, the
representation ring: the class of an idempotent matrix `e` with the representation `ρ` goes to
`tr (ρ(g) e)`, the trace of `g` on the image of `e`. -/
def character (g : G) : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) →+ ℂ :=
  lift (fun P => Matrix.trace (P.rep g * P.matrix))
    (by
      rintro P Q ⟨u, v, hvu, huv, hu, -⟩
      have h := hu g
      have h₁ : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ),
          M.map ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g) = M := fun M => by
        ext i j
        simp only [map_apply, MonoidHom.one_apply, AlgHom.one_apply]
      have h₂ : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ), M.map (algebraMap ℂ ℂ) = M :=
        fun M => by
          ext i j
          simp only [map_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [h₁, h₂, h₂] at h
      rw [← hvu, ← huv, ← Matrix.mul_assoc (Q.rep g), h, Matrix.mul_assoc u, trace_mul_comm u,
        Matrix.mul_assoc])
    (fun P Q => by
      change Matrix.trace
        (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (P.rep g) 0 0 (Q.rep g)) *
          reindex finSumFinEquiv finSumFinEquiv (fromBlocks P.matrix 0 0 Q.matrix)) = _
      rw [reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      exact trace_reindex_fromBlocks _ _ _ _)

/-- On the class of an equivariant idempotent with matrix `e` and representation `ρ` the character
at `g` is `tr (ρ(g) e)`. -/
@[simp]
theorem character_of (g : G) (P : EquivariantIdempotent (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    character g (of P) = Matrix.trace (P.rep g * P.matrix) :=
  lift_of _ _ _ P

/-- The character at `g` of the class of a representation `ρ` is the trace of `ρ(g)`. -/
theorem character_of_ofRep (g : G) {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (hρ : Continuous ρ) :
    character g (of (EquivariantIdempotent.ofRep 1 ρ hρ)) = Matrix.trace (ρ g) := by
  rw [character_of]
  exact congrArg Matrix.trace (Matrix.mul_one (ρ g))

end equivariantK0

end KTheory
