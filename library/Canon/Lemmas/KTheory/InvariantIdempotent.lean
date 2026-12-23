/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Equivariant.Idempotent
import Canon.Lemmas.KTheory.EquivariantTrace

/-!
# Equivariant idempotents of size one with the trivial representation

An idempotent `p` of an algebra `R` that is fixed by a group acting on `R` gives an equivariant
idempotent of size one with the trivial representation, whose image is the left ideal `R p`.
For complementary fixed idempotents `p` and `q` the free module `R` is the direct sum of `R p`
and `R q`, and the classes add up to the class of the free module.
-/

open Matrix

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G] {R : Type*} [Semiring R] [Algebra ℂ R]

namespace EquivariantIdempotent

/-- The equivariant idempotent of size one with the trivial representation given by an
idempotent `p` of `R` that the group fixes: its image is the left ideal `R p`. -/
def ofInvariant (α : G →* (R →ₐ[ℂ] R)) (p : R) (hp : p * p = p) (hα : ∀ g, α g p = p) :
    EquivariantIdempotent α where
  rank := 1
  rep := 1
  continuous_rep := continuous_const
  matrix := Matrix.of fun _ _ => p
  isIdempotentElem := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, hp]
  equivariant g := by
    rw [MonoidHom.one_apply, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,
      Matrix.mul_one]
    ext i j
    rw [Matrix.map_apply, Matrix.of_apply, hα]

/-- The matrix of the equivariant idempotent of a fixed idempotent `p` is the `1 × 1` matrix with
entry `p`. -/
@[simp]
theorem ofInvariant_matrix (α : G →* (R →ₐ[ℂ] R)) (p : R) (hp : p * p = p)
    (hα : ∀ g, α g p = p) : (ofInvariant α p hp hα).matrix = Matrix.of fun _ _ => p :=
  rfl

/-- The trace of the matrix of the equivariant idempotent of a fixed idempotent `p` is `p`. -/
theorem trace_ofInvariant_matrix (α : G →* (R →ₐ[ℂ] R)) (p : R) (hp : p * p = p)
    (hα : ∀ g, α g p = p) : Matrix.trace (ofInvariant α p hp hα).matrix = p := by
  change Matrix.trace (Matrix.of fun _ _ : Fin 1 => p) = p
  rw [Matrix.trace, Fin.sum_univ_one]
  rfl

/-- For complementary idempotents `p` and `q` that the group fixes, the direct sum of the
modules `R p` and `R q` is the free module `R` with the trivial representation. -/
theorem ofInvariant_sum_equivalent (α : G →* (R →ₐ[ℂ] R)) (p q : R) (hp : p * p = p)
    (hq : q * q = q) (hpq : p * q = 0) (hqp : q * p = 0) (h1 : p + q = 1)
    (hαp : ∀ g, α g p = p) (hαq : ∀ g, α g q = q) :
    ((ofInvariant α p hp hαp).sum (ofInvariant α q hq hαq)).Equivalent
      (ofRep α (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const) := by
  have hrep : ∀ g, (sumRep (1 : G →* Matrix (Fin 1) (Fin 1) ℂ)
      (1 : G →* Matrix (Fin 1) (Fin 1) ℂ)) g = 1 := fun g => by
    simp only [sumRep, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply, fromBlocks_one,
      reindex_apply, submatrix_one_equiv]
  have hvu : (Matrix.of fun (i : Fin (1 + 1)) (_ : Fin 1) =>
        Sum.elim (fun _ : Fin 1 => p) (fun _ : Fin 1 => q) (finSumFinEquiv.symm i)) *
      (Matrix.of fun (_ : Fin 1) (j : Fin (1 + 1)) =>
        Sum.elim (fun _ : Fin 1 => p) (fun _ : Fin 1 => q) (finSumFinEquiv.symm j)) =
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (Matrix.of fun _ _ : Fin 1 => p) 0 0 (Matrix.of fun _ _ : Fin 1 => q)) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.of_apply, reindex_apply,
      submatrix_apply]
    rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
      simp only [Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply, hp, hq, hpq,
        hqp]
  have huv : (Matrix.of fun (_ : Fin 1) (j : Fin (1 + 1)) =>
        Sum.elim (fun _ : Fin 1 => p) (fun _ : Fin 1 => q) (finSumFinEquiv.symm j)) *
      (Matrix.of fun (i : Fin (1 + 1)) (_ : Fin 1) =>
        Sum.elim (fun _ : Fin 1 => p) (fun _ : Fin 1 => q) (finSumFinEquiv.symm i)) =
      (1 : Matrix (Fin 1) (Fin 1) R) := by
    ext i j
    rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Matrix.of_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      Fin.sum_univ_one, hp, hq, h1]
    rw [Subsingleton.elim i j, Matrix.one_apply_eq]
  have hu : ∀ g, (1 : Matrix (Fin 1) (Fin 1) ℂ).map (algebraMap ℂ R) *
      (Matrix.of fun (_ : Fin 1) (j : Fin (1 + 1)) =>
        Sum.elim (fun _ : Fin 1 => p) (fun _ : Fin 1 => q) (finSumFinEquiv.symm j)).map (α g) =
      (Matrix.of fun (_ : Fin 1) (j : Fin (1 + 1)) =>
        Sum.elim (fun _ : Fin 1 => p) (fun _ : Fin 1 => q) (finSumFinEquiv.symm j)) *
      ((sumRep (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) 1) g).map (algebraMap ℂ R) := fun g => by
    rw [hrep, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.one_mul, Matrix.mul_one]
    ext i j
    rw [Matrix.map_apply, Matrix.of_apply]
    rcases finSumFinEquiv.symm j with b | b <;> simp only [Sum.elim_inl, Sum.elim_inr, hαp, hαq]
  have hv : ∀ g, ((sumRep (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) 1) g).map (algebraMap ℂ R) *
      (Matrix.of fun (i : Fin (1 + 1)) (_ : Fin 1) =>
        Sum.elim (fun _ : Fin 1 => p) (fun _ : Fin 1 => q) (finSumFinEquiv.symm i)).map (α g) =
      (Matrix.of fun (i : Fin (1 + 1)) (_ : Fin 1) =>
        Sum.elim (fun _ : Fin 1 => p) (fun _ : Fin 1 => q) (finSumFinEquiv.symm i)) *
      (1 : Matrix (Fin 1) (Fin 1) ℂ).map (algebraMap ℂ R) := fun g => by
    rw [hrep, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.one_mul, Matrix.mul_one]
    ext i j
    rw [Matrix.map_apply, Matrix.of_apply]
    rcases finSumFinEquiv.symm i with b | b <;> simp only [Sum.elim_inl, Sum.elim_inr, hαp, hαq]
  exact ⟨_, _, hvu, huv, hu, hv⟩

end EquivariantIdempotent

end KTheory
