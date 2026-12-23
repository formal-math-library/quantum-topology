/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Functorial

/-!
# Associativity of the product on equivariant `K_0`

Three equivariant algebra maps to `R` with commuting images, the first two through an algebra
`S` and the last two through an algebra `T`: the two iterated products of three classes agree.

## Main results

* `KTheory.k0Product_assoc`: associativity.
-/

open Matrix
open scoped Kronecker

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G] {A B C S T R : Type*} [Semiring A]
  [Algebra ℂ A] [Semiring B] [Algebra ℂ B] [Semiring C] [Algebra ℂ C] [Semiring S] [Algebra ℂ S]
  [Semiring T] [Algebra ℂ T] [Semiring R] [Algebra ℂ R]
  {σA : G →* (A →ₐ[ℂ] A)} {σB : G →* (B →ₐ[ℂ] B)} {σC : G →* (C →ₐ[ℂ] C)}
  {σS : G →* (S →ₐ[ℂ] S)} {σT : G →* (T →ₐ[ℂ] T)} {σR : G →* (R →ₐ[ℂ] R)}
  {fA : A →ₐ[ℂ] S} {fB : B →ₐ[ℂ] S} {gB : B →ₐ[ℂ] T} {gC : C →ₐ[ℂ] T}
  {s : S →ₐ[ℂ] R} {c : C →ₐ[ℂ] R} {a : A →ₐ[ℂ] R} {t : T →ₐ[ℂ] R}

/-- The two iterated tensor products of three matrices agree up to the regrouping of indices. -/
theorem tensorMatrix_assoc {ι κ μ : Type*} (ha : ∀ x, s (fA x) = a x)
    (hb : ∀ y, s (fB y) = t (gB y)) (hc : ∀ z, t (gC z) = c z) (P : Matrix ι ι A)
    (P' : Matrix κ κ B) (Q : Matrix μ μ C) :
    tensorMatrix a t P (tensorMatrix gB gC P' Q) =
      (tensorMatrix s c (tensorMatrix fA fB P P') Q).submatrix
        (Equiv.prodAssoc ι κ μ).symm (Equiv.prodAssoc ι κ μ).symm := by
  ext ⟨p, p', q⟩ ⟨i, i', j⟩
  simp [ha, hb, hc, mul_assoc]

/-- The classes of the two iterated products of three idempotents agree. -/
theorem k0Product_assoc_of (hAB : IsCommutingPair σA σB σS fA fB)
    (hBC : IsCommutingPair σB σC σT gB gC) (hSC : IsCommutingPair σS σC σR s c)
    (hAT : IsCommutingPair σA σT σR a t) (ha : ∀ x, s (fA x) = a x)
    (hb : ∀ y, s (fB y) = t (gB y)) (hc : ∀ z, t (gC z) = c z) (P : EquivariantIdempotent σA)
    (P' : EquivariantIdempotent σB) (Q : EquivariantIdempotent σC) :
    k0Product hSC (k0Product hAB (equivariantK0.of P) (equivariantK0.of P'))
        (equivariantK0.of Q) =
      k0Product hAT (equivariantK0.of P)
        (k0Product hBC (equivariantK0.of P') (equivariantK0.of Q)) := by
  have hP : Intertwines σA P.rep P.rep P.matrix := P.equivariant
  have hP' : Intertwines σB P'.rep P'.rep P'.matrix := P'.equivariant
  have hQ : Intertwines σC Q.rep Q.rep Q.matrix := Q.equivariant
  rw [show equivariantK0.of P = idemClass σA P.rep P.continuous_rep P.matrix P.isIdempotentElem hP
      from (idemClass_matrix P).symm,
    show equivariantK0.of P' = idemClass σB P'.rep P'.continuous_rep P'.matrix P'.isIdempotentElem
      hP' from (idemClass_matrix P').symm,
    show equivariantK0.of Q = idemClass σC Q.rep Q.continuous_rep Q.matrix Q.isIdempotentElem hQ
      from (idemClass_matrix Q).symm,
    k0Product_idemClass, k0Product_idemClass, k0Product_idemClass, k0Product_idemClass]
  refine idemClass_congr _ _ _ _ _ _ ?_
  have hrep : ∀ g, tensorRep P.rep (tensorRep P'.rep Q.rep) g =
      (tensorRep (tensorRep P.rep P'.rep) Q.rep g).submatrix
        (Equiv.prodAssoc (Fin P.rank) (Fin P'.rank) (Fin Q.rank)).symm
        (Equiv.prodAssoc (Fin P.rank) (Fin P'.rank) (Fin Q.rank)).symm := by
    intro g
    ext ⟨p, p', q⟩ ⟨i, i', j⟩
    simp [mul_assoc]
  rw [tensorMatrix_assoc ha hb hc, funext hrep]
  exact idemEquiv_submatrix _
    (isIdempotentElem_tensorMatrix hSC
      (isIdempotentElem_tensorMatrix hAB P.isIdempotentElem P'.isIdempotentElem)
      Q.isIdempotentElem)
    ((hP.tensor hAB hP').tensor hSC hQ)

/-- **The product is associative.** -/
theorem k0Product_assoc (hAB : IsCommutingPair σA σB σS fA fB)
    (hBC : IsCommutingPair σB σC σT gB gC) (hSC : IsCommutingPair σS σC σR s c)
    (hAT : IsCommutingPair σA σT σR a t) (ha : ∀ x, s (fA x) = a x)
    (hb : ∀ y, s (fB y) = t (gB y)) (hc : ∀ z, t (gC z) = c z) (x : equivariantK0 σA)
    (y : equivariantK0 σB) (z : equivariantK0 σC) :
    k0Product hSC (k0Product hAB x y) z = k0Product hAT x (k0Product hBC y z) := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := k0Product hSC (k0Product hAB x y))
    (ψ := (k0Product hAT x).comp (k0Product hBC y)) fun Q => ?_) z
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := ((k0Product hSC).flip (equivariantK0.of Q)).comp (k0Product hAB x))
    (ψ := (k0Product hAT x).comp ((k0Product hBC).flip (equivariantK0.of Q))) fun P' => ?_) y
  exact DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := ((k0Product hSC).flip (equivariantK0.of Q)).comp
      ((k0Product hAB).flip (equivariantK0.of P')))
    (ψ := (k0Product hAT).flip (k0Product hBC (equivariantK0.of P') (equivariantK0.of Q)))
      fun P => k0Product_assoc_of hAB hBC hSC hAT ha hb hc P P' Q) x

end KTheory
