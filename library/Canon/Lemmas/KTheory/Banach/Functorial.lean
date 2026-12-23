/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Tensor

/-!
# Functoriality of equivariant `K_0` and of its products

The homomorphism of a composite is the composite of the homomorphisms, that of the identity is
the identity, and a product with scalar classes passes through a product of commuting maps.

## Main results

* `KTheory.k0_map_map`, `KTheory.k0_map_id`, `KTheory.k0_map_congr`: the functoriality.
* `KTheory.k0Product_scalars_left`: scalar classes pass through products.
-/

open Matrix
open scoped Kronecker

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G]

section Map

variable {R S T : Type*} [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S] [Semiring T]
  [Algebra ℂ T] {σ : G →* (R →ₐ[ℂ] R)} {τ : G →* (S →ₐ[ℂ] S)} {υ : G →* (T →ₐ[ℂ] T)}

/-- The homomorphism of a composite is the composite of the homomorphisms. -/
theorem k0_map_map (f : R →ₐ[ℂ] S) (hf : ∀ g r, f (σ g r) = τ g (f r)) (f' : S →ₐ[ℂ] T)
    (hf' : ∀ g r, f' (τ g r) = υ g (f' r)) (h : ∀ g r, f'.comp f (σ g r) = υ g (f'.comp f r))
    (x : equivariantK0 σ) :
    equivariantK0.map f' hf' (equivariantK0.map f hf x) = equivariantK0.map (f'.comp f) h x :=
  DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.map f' hf').comp (equivariantK0.map f hf))
    (ψ := equivariantK0.map (f'.comp f) h) fun P => by
      simp only [AddMonoidHom.comp_apply, equivariantK0.map, equivariantK0.lift_of]
      rfl) x

/-- Equal maps induce equal homomorphisms. -/
theorem k0_map_congr {f f' : R →ₐ[ℂ] S} (hff : f = f') (hf : ∀ g r, f (σ g r) = τ g (f r))
    (hf' : ∀ g r, f' (σ g r) = τ g (f' r)) (x : equivariantK0 σ) :
    equivariantK0.map f hf x = equivariantK0.map f' hf' x := by
  subst hff
  rfl

/-- A commuting triangle of maps gives a commuting triangle of homomorphisms. -/
theorem k0_map_map_eq (f : R →ₐ[ℂ] S) (hf : ∀ g r, f (σ g r) = τ g (f r)) (f' : S →ₐ[ℂ] T)
    (hf' : ∀ g r, f' (τ g r) = υ g (f' r)) (k : R →ₐ[ℂ] T) (hk : ∀ g r, k (σ g r) = υ g (k r))
    (he : ∀ r, f' (f r) = k r) (x : equivariantK0 σ) :
    equivariantK0.map f' hf' (equivariantK0.map f hf x) = equivariantK0.map k hk x :=
  have hcomp : ∀ g r, f'.comp f (σ g r) = υ g (f'.comp f r) := fun g r => by
    simp only [AlgHom.comp_apply, hf, hf']
  (k0_map_map f hf f' hf' hcomp x).trans (k0_map_congr (AlgHom.ext he) hcomp hk x)

/-- The identity induces the identity. -/
theorem k0_map_id (h : ∀ g r, AlgHom.id ℂ R (σ g r) = σ g (AlgHom.id ℂ R r))
    (x : equivariantK0 σ) : equivariantK0.map (AlgHom.id ℂ R) h x = x :=
  DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := equivariantK0.map (AlgHom.id ℂ R) h)
    (ψ := AddMonoidHom.id _) fun P => by
      simp only [equivariantK0.map, equivariantK0.lift_of, AddMonoidHom.id_apply]
      rfl) x

end Map

section Product

variable {A B R : Type*} [Semiring A] [Algebra ℂ A] [Semiring B] [Algebra ℂ B] [Semiring R]
  [Algebra ℂ R] {σA : G →* (A →ₐ[ℂ] A)} {σB : G →* (B →ₐ[ℂ] B)} {σR : G →* (R →ₐ[ℂ] R)}
  {f f' : A →ₐ[ℂ] R} {g g' : B →ₐ[ℂ] R}

/-- Equal pairs of maps give equal products. -/
theorem k0Product_congr (hf : f = f') (hg : g = g') (h : IsCommutingPair σA σB σR f g)
    (h' : IsCommutingPair σA σB σR f' g') (a : equivariantK0 σA) (b : equivariantK0 σB) :
    k0Product h a b = k0Product h' a b := by
  subst hf hg
  rfl

/-- A scalar class passes through a product to the second factor. -/
theorem k0Product_scalars_left (h : IsCommutingPair σA σB σR f g)
    (hR : IsCommutingPair (1 : G →* (ℂ →ₐ[ℂ] ℂ)) σR σR (Algebra.ofId ℂ R) (AlgHom.id ℂ R))
    (hB : IsCommutingPair (1 : G →* (ℂ →ₐ[ℂ] ℂ)) σB σB (Algebra.ofId ℂ B) (AlgHom.id ℂ B))
    (c : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (a : equivariantK0 σA) (b : equivariantK0 σB) :
    k0Product hR c (k0Product h a b) = k0Product h a (k0Product hB c b) := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (k0Product hR c).comp (k0Product h a))
    (ψ := (k0Product h a).comp (k0Product hB c)) fun Q => ?_) b
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (k0Product hR c).comp ((k0Product h).flip (equivariantK0.of Q)))
    (ψ := (k0Product h).flip (k0Product hB c (equivariantK0.of Q))) fun P => ?_) a
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (k0Product hR).flip (k0Product h (equivariantK0.of P) (equivariantK0.of Q)))
    (ψ := (k0Product h (equivariantK0.of P)).comp ((k0Product hB).flip (equivariantK0.of Q)))
      fun W => ?_) c
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply]
  have hP : Intertwines σA P.rep P.rep P.matrix := P.equivariant
  have hQ : Intertwines σB Q.rep Q.rep Q.matrix := Q.equivariant
  have hW : Intertwines (1 : G →* (ℂ →ₐ[ℂ] ℂ)) W.rep W.rep W.matrix := W.equivariant
  rw [show equivariantK0.of P = idemClass σA P.rep P.continuous_rep P.matrix P.isIdempotentElem hP
      from (idemClass_matrix P).symm,
    show equivariantK0.of Q = idemClass σB Q.rep Q.continuous_rep Q.matrix Q.isIdempotentElem hQ
      from (idemClass_matrix Q).symm,
    show equivariantK0.of W = idemClass _ W.rep W.continuous_rep W.matrix W.isIdempotentElem hW
      from (idemClass_matrix W).symm,
    k0Product_idemClass, k0Product_idemClass, k0Product_idemClass, k0Product_idemClass]
  refine idemClass_congr _ _ _ _ _ _ (IdemEquiv.symm ?_)
  set a := ((Equiv.prodAssoc (Fin W.rank) (Fin P.rank) (Fin Q.rank)).symm.trans
    ((Equiv.prodComm (Fin W.rank) (Fin P.rank)).prodCongr (Equiv.refl (Fin Q.rank)))).trans
    (Equiv.prodAssoc (Fin P.rank) (Fin W.rank) (Fin Q.rank))
  have hM : tensorMatrix (Algebra.ofId ℂ R) (AlgHom.id ℂ R) W.matrix
        (tensorMatrix f g P.matrix Q.matrix) =
      (tensorMatrix f g P.matrix
        (tensorMatrix (Algebra.ofId ℂ B) (AlgHom.id ℂ B) W.matrix Q.matrix)).submatrix a a := by
    ext ⟨w, p, q⟩ ⟨w', p', q'⟩
    simp [a, Algebra.ofId_apply, ← mul_assoc, Algebra.commutes]
    rw [mul_assoc, Algebra.commutes, ← mul_assoc]
  have hrep : ∀ x, tensorRep W.rep (tensorRep P.rep Q.rep) x =
      (tensorRep P.rep (tensorRep W.rep Q.rep) x).submatrix a a := by
    intro x
    ext ⟨w, p, q⟩ ⟨w', p', q'⟩
    simp [a, mul_left_comm]
  rw [hM, funext hrep]
  exact idemEquiv_submatrix a
    (isIdempotentElem_tensorMatrix h P.isIdempotentElem
      (isIdempotentElem_tensorMatrix hB W.isIdempotentElem Q.isIdempotentElem))
    (hP.tensor h (hW.tensor hB hQ))

end Product

end KTheory
