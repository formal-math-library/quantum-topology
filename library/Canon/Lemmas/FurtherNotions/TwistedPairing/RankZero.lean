/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing
import Canon.Lemmas.KTheory.NonUnitalMap
import Canon.Lemmas.KTheory.TwistingClasses

/-!
# Classes of rank zero

The twisted `K`-group of a bundle of algebras of compact operators consists of the classes of rank
zero in the `K_0` of its sections with a unit adjoined.  Differences of idempotents with equal
scalar parts have rank zero, and so have their images under maps that keep the scalar parts.

## Main results

* `FurtherNotions.TwistedPairing.augmentation_sub_eq_zero`: differences of idempotents.
* `FurtherNotions.TwistedPairing.augmentation_map`: maps that keep the scalar parts.
-/

open KTheory KTheory.CompactOperatorBundle

namespace FurtherNotions.TwistedPairing

variable {G X H P X' H' P' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X'] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H'] [TopologicalSpace P']
  [MulAction G P'] (τ : CompactOperatorBundle G X H P) (τ' : CompactOperatorBundle G X' H' P')

variable {τ} in
/-- The class of an idempotent without scalar part has rank zero. -/
theorem augmentation_of_eq_zero (E : EquivariantIdempotent τ.action)
    (hE : ∀ i j, (E.matrix i j).fst = 0) : τ.augmentation (equivariantK0.of E) = 0 := by
  rw [augmentation, equivariantK0.map_of]
  exact equivariantK0.of_eq_zero_of_matrix_eq_zero _ (Matrix.ext fun i j => hE i j)

/-- The class of an idempotent section fixed by the group has rank zero. -/
theorem augmentation_idempotentOfSection (e : τ.sectionAlgebra) (he : e * e = e)
    (hinv : ∀ g, τ.translate g e = e) :
    τ.augmentation (equivariantK0.of (τ.idempotentOfSection e he hinv)) = 0 :=
  augmentation_of_eq_zero _ fun _ _ => Unitization.fst_inr ℂ e

variable {τ} in
/-- The difference of two idempotents with equal scalar parts has rank zero. -/
theorem augmentation_sub_eq_zero (E F : EquivariantIdempotent τ.action)
    (σ : Fin E.rank ≃ Fin F.rank)
    (hm : F.matrix.map (Unitization.fstHom ℂ τ.sectionAlgebra) =
      Matrix.reindex σ σ (E.matrix.map (Unitization.fstHom ℂ τ.sectionAlgebra)))
    (hr : ∀ g, F.rep g = Matrix.reindex σ σ (E.rep g)) :
    τ.augmentation (equivariantK0.of E - equivariantK0.of F) = 0 := by
  rw [map_sub, sub_eq_zero, augmentation, equivariantK0.map_of, equivariantK0.map_of]
  exact equivariantK0.of_eq_of_equivalent (EquivariantIdempotent.equivalent_of_reindex σ hm hr)

variable {τ τ'} in
/-- A map of algebras of sections that keeps the scalar parts keeps the rank. -/
theorem augmentation_map
    (F : Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] Unitization ℂ τ'.sectionAlgebra)
    (hF : ∀ g y, F (τ.action g y) = τ'.action g (F y)) (hfst : ∀ y, (F y).fst = y.fst)
    (x : equivariantK0 τ.action) :
    τ'.augmentation (equivariantK0.map F hF x) = τ.augmentation x := by
  refine DFunLike.congr_fun (?_ : (τ'.augmentation).comp (equivariantK0.map F hF) = _) x
  refine equivariantK0.hom_ext fun E => ?_
  rw [AddMonoidHom.comp_apply, augmentation, augmentation, equivariantK0.map_of,
    equivariantK0.map_of, equivariantK0.map_of]
  refine congrArg equivariantK0.of ?_
  simp only [EquivariantIdempotent.map]
  congr 1
  exact Matrix.ext fun i j => hfst _

end FurtherNotions.TwistedPairing
