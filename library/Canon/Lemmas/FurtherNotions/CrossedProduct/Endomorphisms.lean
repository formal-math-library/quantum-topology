/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.GreenJulg
import Canon.Lemmas.KTheory.Banach.CollapseCompression
import Canon.Lemmas.KTheory.Banach.IdempotentOps
import Canon.Lemmas.KTheory.Banach.Tensor
import Mathlib.Data.Matrix.Composition

/-!
# Endomorphism algebras of free equivariant modules

Let a group `G` act on an algebra `R` and let `π` be a representation by complex matrices.  The
matrices over `R` that `π` fixes are the endomorphisms of the equivariant module `R ⊗ π`.  An
idempotent matrix over this algebra is one over `R`, of a larger size, that a multiple of `π`
fixes.  This respects equivalence in both directions.

## Main results

* `FurtherNotions.CrossedProduct.fixedAlgebra`: the algebra.
* `FurtherNotions.CrossedProduct.idemEquiv_flatten_iff`: equivalence is respected in both directions.
* `FurtherNotions.CrossedProduct.flattenHom`: the homomorphism from `K_0` of the algebra to the
  equivariant `K_0` of `R`.
-/

open Matrix KTheory Checks.GreenJulg
open scoped Kronecker

namespace FurtherNotions.CrossedProduct

/-- The scalar matrices over an algebra. -/
theorem algebraMap_matrix_eq {κ R : Type*} [Fintype κ] [DecidableEq κ] [Ring R] [Algebra ℂ R]
    (z : ℂ) : algebraMap ℂ (Matrix κ κ R) z = (z • (1 : Matrix κ κ ℂ)).map (algebraMap ℂ R) := by
  ext i j : 1
  rcases eq_or_ne i j with rfl | hij
  · simp [Matrix.algebraMap_matrix_apply]
  · simp [Matrix.algebraMap_matrix_apply, hij]

variable {G : Type*} [Group G] {R : Type*} [Ring R] [Algebra ℂ R] (σ : G →* (R →ₐ[ℂ] R))
  {κ ι μ ν : Type*} [Fintype κ] [DecidableEq κ] (π : G →* Matrix κ κ ℂ)

/-- The algebra of the matrices over `R` that a representation fixes. -/
def fixedAlgebra : Subalgebra ℂ (Matrix κ κ R) where
  carrier := {x | Intertwines σ π π x}
  mul_mem' hx hy := hx.mul hy
  add_mem' hx hy := hx.add hy
  algebraMap_mem' r := by
    show Intertwines σ π π (algebraMap ℂ (Matrix κ κ R) r)
    rw [algebraMap_matrix_eq]
    exact intertwines_map_algebraMap fun g => by simp

variable {σ π}

/-- A matrix over the algebra as a matrix over `R`. -/
def flatten (a : Matrix ι μ (fixedAlgebra σ π)) : Matrix (ι × κ) (μ × κ) R :=
  comp ι μ κ κ R (a.map Subtype.val)

/-- The entries of the larger matrix. -/
@[simp]
theorem flatten_apply (a : Matrix ι μ (fixedAlgebra σ π)) (x : ι × κ) (y : μ × κ) :
    flatten a x y = (a x.1 y.1 : Matrix κ κ R) x.2 y.2 := rfl

/-- The larger matrix determines the matrix. -/
theorem flatten_injective :
    Function.Injective (flatten : Matrix ι μ (fixedAlgebra σ π) → Matrix (ι × κ) (μ × κ) R) :=
  (comp ι μ κ κ R).injective.comp (Matrix.map_injective Subtype.val_injective)

/-- The larger matrix of a product. -/
theorem flatten_mul [Fintype μ] (a : Matrix ι μ (fixedAlgebra σ π))
    (b : Matrix μ ν (fixedAlgebra σ π)) : flatten (a * b) = flatten a * flatten b := by
  ext x y
  simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- The larger matrix of an idempotent is idempotent. -/
theorem isIdempotentElem_flatten [Fintype ι] {a : Matrix ι ι (fixedAlgebra σ π)}
    (ha : IsIdempotentElem a) : IsIdempotentElem (flatten a) := by
  rw [IsIdempotentElem, ← flatten_mul, ha.eq]

variable [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

/-- The intertwiners of multiples of a representation are the matrices whose blocks are
intertwiners. -/
theorem intertwines_tensorRep_iff {u : Matrix (ι × κ) (μ × κ) R} :
    Intertwines σ (tensorRep (1 : G →* Matrix ι ι ℂ) π) (tensorRep (1 : G →* Matrix μ μ ℂ) π) u ↔
      ∀ i j, Intertwines σ π π (Matrix.of fun a b => u (i, a) (j, b)) := by
  have h : ∀ g i j a b,
      (((tensorRep (1 : G →* Matrix ι ι ℂ) π g).map (algebraMap ℂ R) * u.map (σ g)) (i, a) (j, b) =
        ((π g).map (algebraMap ℂ R) *
          (Matrix.of fun a b => u (i, a) (j, b)).map (σ g)) a b) ∧
      ((u * (tensorRep (1 : G →* Matrix μ μ ℂ) π g).map (algebraMap ℂ R)) (i, a) (j, b) =
        ((Matrix.of fun a b => u (i, a) (j, b)) * (π g).map (algebraMap ℂ R)) a b) := by
    intro g i j a b
    constructor
    · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i
        (fun x _ hx => Finset.sum_eq_zero fun c _ => by simp [hx.symm]) (by simp)]
      simp [Matrix.mul_apply]
    · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j
        (fun x _ hx => Finset.sum_eq_zero fun c _ => by simp [hx]) (by simp)]
      simp [Matrix.mul_apply]
  constructor
  · intro hu i j g
    ext a b
    rw [← (h g i j a b).1, ← (h g i j a b).2, hu g]
  · intro hu g
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [(h g i j a b).1, (h g i j a b).2, hu i j g]

/-- A matrix over the algebra is an intertwiner of multiples of the representation. -/
theorem intertwines_flatten (a : Matrix ι μ (fixedAlgebra σ π)) :
    Intertwines σ (tensorRep (1 : G →* Matrix ι ι ℂ) π) (tensorRep (1 : G →* Matrix μ μ ℂ) π)
      (flatten a) :=
  intertwines_tensorRep_iff.2 fun i j => (a i j).2

/-- Every intertwiner of multiples of the representation is a matrix over the algebra. -/
theorem exists_flatten_eq {u : Matrix (ι × κ) (μ × κ) R}
    (hu : Intertwines σ (tensorRep (1 : G →* Matrix ι ι ℂ) π)
      (tensorRep (1 : G →* Matrix μ μ ℂ) π) u) :
    ∃ a : Matrix ι μ (fixedAlgebra σ π), flatten a = u :=
  ⟨Matrix.of fun i j => ⟨_, intertwines_tensorRep_iff.1 hu i j⟩, rfl⟩

/-- Idempotents over the algebra are equivalent when they are so over `R`. -/
theorem idemEquiv_flatten_iff {a : Matrix ι ι (fixedAlgebra σ π)}
    {b : Matrix μ μ (fixedAlgebra σ π)} (ρ : Unit →* Matrix ι ι ℂ) (τ : Unit →* Matrix μ μ ℂ) :
    IdemEquiv (1 : Unit →* (fixedAlgebra σ π →ₐ[ℂ] fixedAlgebra σ π)) ρ a τ b ↔
      IdemEquiv σ (tensorRep (1 : G →* Matrix ι ι ℂ) π) (flatten a)
        (tensorRep (1 : G →* Matrix μ μ ℂ) π) (flatten b) := by
  constructor
  · rintro ⟨u, v, h₁, h₂, -, -⟩
    exact ⟨flatten u, flatten v, by rw [← flatten_mul, h₁], by rw [← flatten_mul, h₂],
      intertwines_flatten u, intertwines_flatten v⟩
  · rintro ⟨u, v, h₁, h₂, hu, hv⟩
    obtain ⟨u, rfl⟩ := exists_flatten_eq hu
    obtain ⟨v, rfl⟩ := exists_flatten_eq hv
    exact ⟨u, v, flatten_injective (by rw [flatten_mul, h₁]),
      flatten_injective (by rw [flatten_mul, h₂]), intertwines_unit _ _ _, intertwines_unit _ _ _⟩

/-- A block sum over the algebra is equivalent over `R` to the block sum of the larger
matrices. -/
theorem idemEquiv_flatten_fromBlocks {a : Matrix ι ι (fixedAlgebra σ π)}
    {b : Matrix μ μ (fixedAlgebra σ π)} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) :
    IdemEquiv σ (tensorRep (1 : G →* Matrix (ι ⊕ μ) (ι ⊕ μ) ℂ) π) (flatten (fromBlocks a 0 0 b))
      (blockRep (tensorRep (1 : G →* Matrix ι ι ℂ) π) (tensorRep (1 : G →* Matrix μ μ ℂ) π))
      (fromBlocks (flatten a) 0 0 (flatten b)) := by
  have hrep : ∀ g, blockRep (tensorRep (1 : G →* Matrix ι ι ℂ) π)
      (tensorRep (1 : G →* Matrix μ μ ℂ) π) g =
      (tensorRep (1 : G →* Matrix (ι ⊕ μ) (ι ⊕ μ) ℂ) π g).submatrix
        (Equiv.sumProdDistrib ι μ κ).symm (Equiv.sumProdDistrib ι μ κ).symm := fun g => by
    ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) <;> simp [Matrix.one_apply]
  have hblock : (flatten (fromBlocks a 0 0 b)).submatrix (Equiv.sumProdDistrib ι μ κ).symm
      (Equiv.sumProdDistrib ι μ κ).symm = fromBlocks (flatten a) 0 0 (flatten b) := by
    ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) <;> simp
  rw [← hblock, funext hrep]
  exact idemEquiv_submatrix _ (isIdempotentElem_flatten (isIdempotentElem_fromBlocks ha hb))
    (intertwines_flatten _)

variable [TopologicalSpace G] (hπ : Continuous π)

include hπ in
omit [Fintype μ] [DecidableEq μ] in
/-- A multiple of a continuous representation is continuous. -/
theorem continuous_tensorRep_one : Continuous (tensorRep (1 : G →* Matrix ι ι ℂ) π) :=
  continuous_tensorRep continuous_const hπ

/-- The equivariant class of an idempotent matrix over the algebra. -/
noncomputable def flattenClass (a : Matrix ι ι (fixedAlgebra σ π)) (ha : IsIdempotentElem a) :
    equivariantK0 σ :=
  idemClass σ (tensorRep (1 : G →* Matrix ι ι ℂ) π) (continuous_tensorRep_one hπ) (flatten a)
    (isIdempotentElem_flatten ha) (intertwines_flatten a)

/-- The class of a block sum. -/
theorem flattenClass_fromBlocks {a : Matrix ι ι (fixedAlgebra σ π)}
    {b : Matrix μ μ (fixedAlgebra σ π)} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) :
    flattenClass hπ (fromBlocks a 0 0 b) (isIdempotentElem_fromBlocks ha hb) =
      flattenClass hπ a ha + flattenClass hπ b hb := by
  rw [flattenClass, flattenClass, flattenClass, ← idemClass_fromBlocks]
  exact idemClass_congr _ _ _ _ _ _ (idemEquiv_flatten_fromBlocks ha hb)

/-- Equivalent idempotents over the algebra have the same equivariant class. -/
theorem flattenClass_congr {a : Matrix ι ι (fixedAlgebra σ π)}
    {b : Matrix μ μ (fixedAlgebra σ π)} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    {ρ : Unit →* Matrix ι ι ℂ} {τ : Unit →* Matrix μ μ ℂ}
    (h : IdemEquiv (1 : Unit →* (fixedAlgebra σ π →ₐ[ℂ] fixedAlgebra σ π)) ρ a τ b) :
    flattenClass hπ a ha = flattenClass hπ b hb :=
  idemClass_congr _ _ _ _ _ _ ((idemEquiv_flatten_iff ρ τ).1 h)

/-- The homomorphism from `K_0` of the algebra of fixed matrices to the equivariant `K_0`. -/
noncomputable def flattenHom :
    equivariantK0 (1 : Unit →* (fixedAlgebra σ π →ₐ[ℂ] fixedAlgebra σ π)) →+ equivariantK0 σ :=
  equivariantK0.lift (fun P => flattenClass hπ P.matrix P.isIdempotentElem)
    (fun P Q h => flattenClass_congr hπ P.isIdempotentElem Q.isIdempotentElem h)
    (fun P Q => by
      have hM := isIdempotentElem_fromBlocks P.isIdempotentElem Q.isIdempotentElem
      have h := idemEquiv_submatrix (σ := (1 : Unit →* (fixedAlgebra σ π →ₐ[ℂ] fixedAlgebra σ π)))
        finSumFinEquiv.symm hM (intertwines_unit (blockRep P.rep Q.rep) (blockRep P.rep Q.rep) _)
      exact (flattenClass_congr (ρ := blockRep P.rep Q.rep) (τ := (P.sum Q).rep) hπ hM
        (P.sum Q).isIdempotentElem h).symm.trans (flattenClass_fromBlocks hπ _ _))

/-- The value of the homomorphism on the class of an idempotent matrix. -/
theorem flattenHom_classOf {a : Matrix ι ι (fixedAlgebra σ π)} (ha : IsIdempotentElem a) :
    flattenHom hπ (classOf a ha) = flattenClass hπ a ha :=
  (equivariantK0.lift_of _ _ _ _).trans (flattenClass_congr hπ _ ha
    (idemEquiv_numbered (ρ := (1 : Unit →* Matrix ι ι ℂ)) _ continuous_const ha
      (intertwines_unit _ _ a)).symm)

end FurtherNotions.CrossedProduct
