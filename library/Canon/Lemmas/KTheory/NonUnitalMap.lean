/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.EquivariantTrace

/-!
# Maps of equivariant `K_0` induced by maps of algebras that need not preserve the unit

An equivariant map `f : R → S` of complex algebras that is linear and multiplicative, but need
not take the unit to the unit, takes an equivariant idempotent matrix over `R` to one over `S`,
with the same representation, and induces a homomorphism from the equivariant `K_0` of `R` to
that of `S`.  The inclusion of a direct factor of an algebra is such a map.  Two homomorphisms
from an equivariant `K_0` agree when they agree on the classes of the equivariant idempotents.
-/

open Matrix

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G] {R : Type*} [Semiring R] [Algebra ℂ R]
  {S : Type*} [Semiring S] [Algebra ℂ S] {α : G →* (R →ₐ[ℂ] R)} {β : G →* (S →ₐ[ℂ] S)}

/-- A linear and multiplicative map, applied to each entry, takes products of matrices to
products. -/
theorem map_mul_of_nonUnitalAlgHom (f : R →ₙₐ[ℂ] S) {l m n : ℕ} (M : Matrix (Fin l) (Fin m) R)
    (N : Matrix (Fin m) (Fin n) R) : (M * N).map f = M.map f * N.map f := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

/-- A linear and multiplicative map, applied to each entry, takes the product of a complex
matrix with a matrix over `R` to the product of the complex matrix with the image. -/
theorem map_scalar_mul_of_nonUnitalAlgHom (f : R →ₙₐ[ℂ] S) {l m n : ℕ}
    (C : Matrix (Fin l) (Fin m) ℂ) (N : Matrix (Fin m) (Fin n) R) :
    (C.map (algebraMap ℂ R) * N).map f = C.map (algebraMap ℂ S) * N.map f := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, ← Algebra.smul_def, map_smul]

/-- A linear and multiplicative map, applied to each entry, takes the product of a matrix over
`R` with a complex matrix to the product of the image with the complex matrix. -/
theorem map_mul_scalar_of_nonUnitalAlgHom (f : R →ₙₐ[ℂ] S) {l m n : ℕ}
    (N : Matrix (Fin l) (Fin m) R) (C : Matrix (Fin m) (Fin n) ℂ) :
    (N * C.map (algebraMap ℂ R)).map f = N.map f * C.map (algebraMap ℂ S) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, ← Algebra.commutes,
    ← Algebra.smul_def, map_smul]

namespace EquivariantIdempotent

/-- Two equivariant idempotents with the same representation and the same matrix are equal. -/
theorem mk_congr {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℂ} {hρ : Continuous ρ}
    {M M' : Matrix (Fin n) (Fin n) R} (h : M = M') {h₁ : IsIdempotentElem M}
    {h₂ : ∀ g, (ρ g).map (algebraMap ℂ R) * M.map (α g) = M * (ρ g).map (algebraMap ℂ R)}
    {h₁' : IsIdempotentElem M'}
    {h₂' : ∀ g, (ρ g).map (algebraMap ℂ R) * M'.map (α g) = M' * (ρ g).map (algebraMap ℂ R)} :
    (⟨n, ρ, hρ, M, h₁, h₂⟩ : EquivariantIdempotent α) = ⟨n, ρ, hρ, M', h₁', h₂'⟩ := by
  subst h
  rfl

/-- The image of an equivariant idempotent under an equivariant map `f` of algebras that is
linear and multiplicative, but need not preserve the unit: the map is applied to each entry of
the matrix, and the representation is kept. -/
def mapNonUnital (f : R →ₙₐ[ℂ] S) (hf : ∀ g r, f (α g r) = β g (f r))
    (P : EquivariantIdempotent α) : EquivariantIdempotent β where
  rank := P.rank
  rep := P.rep
  continuous_rep := P.continuous_rep
  matrix := P.matrix.map f
  isIdempotentElem := by
    rw [IsIdempotentElem, ← map_mul_of_nonUnitalAlgHom, P.isIdempotentElem.eq]
  equivariant g := by
    have hα : (P.matrix.map (α g)).map f = (P.matrix.map f).map (β g) := by
      ext i j
      simp only [map_apply, hf]
    rw [← hα, ← map_scalar_mul_of_nonUnitalAlgHom, P.equivariant g,
      map_mul_scalar_of_nonUnitalAlgHom]

/-- The matrix of the image of an equivariant idempotent is the image of its matrix. -/
theorem mapNonUnital_matrix (f : R →ₙₐ[ℂ] S) (hf : ∀ g r, f (α g r) = β g (f r))
    (P : EquivariantIdempotent α) : (P.mapNonUnital f hf).matrix = P.matrix.map f :=
  rfl

end EquivariantIdempotent

namespace equivariantK0

/-- Two homomorphisms from an equivariant `K_0` that agree on the classes of the equivariant
idempotents are equal. -/
theorem hom_ext {A : Type*} [AddCommGroup A] {φ ψ : equivariantK0 α →+ A}
    (h : ∀ P : EquivariantIdempotent α, φ (of P) = ψ (of P)) : φ = ψ :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

/-- The homomorphism of equivariant `K_0` induced by an equivariant map `f : R → S` of algebras
that is linear and multiplicative, but need not preserve the unit: the class of a matrix `e`
goes to the class of the matrix `f(e)`. -/
def mapNonUnital (f : R →ₙₐ[ℂ] S) (hf : ∀ g r, f (α g r) = β g (f r)) :
    equivariantK0 α →+ equivariantK0 β :=
  lift (fun P => of (P.mapNonUnital f hf))
    (by
      rintro P Q ⟨u, v, hvu, huv, hu, hv⟩
      refine of_eq_of_equivalent ⟨u.map f, v.map f, ?_, ?_, fun g => ?_, fun g => ?_⟩
      · change v.map f * u.map f = P.matrix.map f
        rw [← map_mul_of_nonUnitalAlgHom, hvu]
      · change u.map f * v.map f = Q.matrix.map f
        rw [← map_mul_of_nonUnitalAlgHom, huv]
      · have hα : (u.map (α g)).map f = (u.map f).map (β g) := by
          ext i j
          simp only [map_apply, hf]
        change (Q.rep g).map (algebraMap ℂ S) * (u.map f).map (β g) =
          u.map f * (P.rep g).map (algebraMap ℂ S)
        rw [← hα, ← map_scalar_mul_of_nonUnitalAlgHom, hu g, map_mul_scalar_of_nonUnitalAlgHom]
      · have hα : (v.map (α g)).map f = (v.map f).map (β g) := by
          ext i j
          simp only [map_apply, hf]
        change (P.rep g).map (algebraMap ℂ S) * (v.map f).map (β g) =
          v.map f * (Q.rep g).map (algebraMap ℂ S)
        rw [← hα, ← map_scalar_mul_of_nonUnitalAlgHom, hv g, map_mul_scalar_of_nonUnitalAlgHom])
    (by
      intro P Q
      rw [← of_sum]
      congr 1
      refine EquivariantIdempotent.mk_congr ?_
      change (reindex finSumFinEquiv finSumFinEquiv (fromBlocks P.matrix 0 0 Q.matrix)).map f =
        reindex finSumFinEquiv finSumFinEquiv (fromBlocks (P.matrix.map f) 0 0 (Q.matrix.map f))
      simp only [reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ (map_zero f)])

/-- The induced homomorphism takes the class of an equivariant idempotent to the class of its
image. -/
@[simp]
theorem mapNonUnital_of (f : R →ₙₐ[ℂ] S) (hf : ∀ g r, f (α g r) = β g (f r))
    (P : EquivariantIdempotent α) : mapNonUnital f hf (of P) = of (P.mapNonUnital f hf) :=
  lift_of _ _ _ P

/-- The homomorphism induced by an equivariant map of algebras takes the class of an
equivariant idempotent to the class of its image. -/
theorem map_of (f : R →ₐ[ℂ] S) (hf : ∀ g r, f (α g r) = β g (f r))
    (P : EquivariantIdempotent α) : map f hf (of P) = of (P.map f hf) :=
  lift_of _ _ _ P

end equivariantK0

end KTheory
