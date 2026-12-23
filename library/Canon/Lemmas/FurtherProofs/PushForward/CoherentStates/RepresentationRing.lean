/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.IdempotentOps
import Canon.Lemmas.KTheory.Banach.TensorAssoc
import Canon.Lemmas.KTheory.FHT.CharacterInjective

/-!
# The action of the representation ring on equivariant `K`-theory

The equivariant `K_0` of the complex numbers is the representation ring; it acts on the equivariant
`K_0` of every algebra with an action.

## Main results

* `FurtherProofs.CoherentStates.character_k0Product`: characters are multiplicative;
* `FurtherProofs.CoherentStates.k0Product_idemClass_one_left`, `k0Product_k0Product`: the action.
-/

open KTheory
open scoped Kronecker

noncomputable section

namespace FurtherProofs.CoherentStates

variable {K : Type*} [Group K] [TopologicalSpace K]

/-- The character of the class of an idempotent matrix on any finite index type. -/
theorem character_idemClass {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : K →* Matrix ι ι ℂ}
    (hρ : Continuous ρ) {e : Matrix ι ι ℂ} (he : IsIdempotentElem e)
    (heq : Intertwines (1 : K →* (ℂ →ₐ[ℂ] ℂ)) ρ ρ e) (g : K) :
    equivariantK0.character g (idemClass 1 ρ hρ e he heq) = (ρ g * e).trace := by
  rw [idemClass, equivariantK0.character_of]
  show Matrix.trace ((ρ g).submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm *
    e.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm) = _
  rw [Matrix.submatrix_mul_equiv]
  exact Equiv.sum_comp (Fintype.equivFin ι).symm fun x => (ρ g * e) x x

/-- **Characters are multiplicative.** -/
theorem character_k0Product
    (h : IsCommutingPair (1 : K →* (ℂ →ₐ[ℂ] ℂ)) 1 1 (Algebra.ofId ℂ ℂ) (AlgHom.id ℂ ℂ)) (g : K)
    (a b : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))) :
    equivariantK0.character g (k0Product h a b) =
      equivariantK0.character g a * equivariantK0.character g b := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.character g).comp (k0Product h a))
    (ψ := (AddMonoidHom.mulLeft (equivariantK0.character g a)).comp
      (equivariantK0.character g)) fun Q => ?_) b
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.character g).comp ((k0Product h).flip (equivariantK0.of Q)))
    (ψ := (AddMonoidHom.mulRight (equivariantK0.character g (equivariantK0.of Q))).comp
      (equivariantK0.character g)) fun P => ?_) a
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, k0Product_of, tensorClass,
    character_idemClass, AddMonoidHom.coe_mulRight, equivariantK0.character_of]
  rw [← Matrix.trace_kronecker, Matrix.mul_kronecker_mul]
  rfl

variable {R : Type*} [Semiring R] [Algebra ℂ R] {σ : K →* (R →ₐ[ℂ] R)}

/-- The trivial representation acts by the identity. -/
theorem k0Product_idemClass_one_left
    (h : IsCommutingPair (1 : K →* (ℂ →ₐ[ℂ] ℂ)) σ σ (Algebra.ofId ℂ R) (AlgHom.id ℂ R))
    (h1 : Continuous (1 : K →* Matrix (Fin 1) (Fin 1) ℂ)) (z : equivariantK0 σ) :
    k0Product h (idemClass 1 _ h1 1 IsIdempotentElem.one intertwines_one) z = z := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := k0Product h (idemClass 1 _ h1 1 IsIdempotentElem.one intertwines_one))
    (ψ := AddMonoidHom.id (equivariantK0 σ)) fun P => ?_) z
  have hP : Intertwines σ P.rep P.rep P.matrix := P.equivariant
  rw [AddMonoidHom.id_apply,
    show equivariantK0.of P = idemClass σ P.rep P.continuous_rep P.matrix P.isIdempotentElem hP from
      (idemClass_matrix P).symm, k0Product_idemClass]
  refine (idemClass_congr _ _ _ _ _ _ ?_).symm
  set a : Fin 1 × Fin P.rank ≃ Fin P.rank := Equiv.uniqueProd (Fin P.rank) (Fin 1)
  have hrep : ∀ g, tensorRep (1 : K →* Matrix (Fin 1) (Fin 1) ℂ) P.rep g =
      (P.rep g).submatrix a a := by
    intro g
    ext ⟨i, x⟩ ⟨j, y⟩
    obtain rfl := Subsingleton.elim i j
    simp [a]
  have hmat : tensorMatrix (Algebra.ofId ℂ R) (AlgHom.id ℂ R) (1 : Matrix (Fin 1) (Fin 1) ℂ)
      P.matrix = P.matrix.submatrix a a := by
    ext ⟨i, x⟩ ⟨j, y⟩
    obtain rfl := Subsingleton.elim i j
    simp [a]
  rw [hmat, funext hrep]
  exact idemEquiv_submatrix a P.isIdempotentElem P.equivariant

/-- A change of group does so with the characters. -/
theorem character_restrictMap {G : Type*} [Group G] [TopologicalSpace G] {q : K →* G}
    (hq : Continuous q) (h : ∀ k z, AlgHom.id ℂ ℂ ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) (q k) z) =
      (1 : K →* (ℂ →ₐ[ℂ] ℂ)) k (AlgHom.id ℂ ℂ z))
    (c : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (k : K) :
    equivariantK0.character k (restrictMap h hq c) = equivariantK0.character (q k) c := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.character k).comp (restrictMap h hq))
    (ψ := equivariantK0.character (q k)) fun P => ?_) c
  rw [AddMonoidHom.comp_apply, restrictMap_of, equivariantK0.character_of,
    equivariantK0.character_of]
  rfl

/-- The action of the representation ring is associative. -/
theorem k0Product_k0Product
    (h₁ : IsCommutingPair (1 : K →* (ℂ →ₐ[ℂ] ℂ)) 1 1 (Algebra.ofId ℂ ℂ) (AlgHom.id ℂ ℂ))
    (h : IsCommutingPair (1 : K →* (ℂ →ₐ[ℂ] ℂ)) σ σ (Algebra.ofId ℂ R) (AlgHom.id ℂ R))
    (a b : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))) (z : equivariantK0 σ) :
    k0Product h a (k0Product h b z) = k0Product h (k0Product h₁ a b) z :=
  (k0Product_assoc h₁ h h h (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) a b z).symm

end FurtherProofs.CoherentStates
