/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ScalarTwisting
import Canon.Lemmas.KTheory.UnitalRestriction

/-!
# Ranks under restriction and pull-back

Restriction of twisted classes along a homomorphism keeps ranks; it and pull-back along a proper
map keep the twisted groups, the classes of rank zero.

## Main results

* `KTheory.CompactOperatorBundle.rankAt_alongK0`.
* `KTheory.CompactOperatorBundle.alongK0_mem_twistedK`, `pullbackK0_mem_twistedK`.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G' G X P : Type*} [Group G'] [Group G] [TopologicalSpace G'] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X ℂ P)

/-- Restriction along a homomorphism keeps ranks. -/
theorem rankAt_alongK0 (φ : G' →ₜ* G) (x : equivariantK0 τ.action) (p : P) :
    (τ.along φ).rankAt (Along.mk φ p) (τ.alongK0 φ x) = τ.rankAt p x := by
  have key : ((τ.along φ).rankAt (Along.mk φ p)).comp (τ.alongK0 φ) = τ.rankAt p :=
    equivariantK0.hom_ext fun e => by
      have hv : ((τ.along φ).valueAt (Along.mk φ p)).comp (τ.alongUnit φ) = τ.valueAt p :=
        Unitization.algHom_ext'' fun s => by
          simp [valueAt, alongUnit]
          rfl
      refine ((congrArg _ ((congrArg _ (equivariantK0.restrict_of φ e)).trans
        (equivariantK0.map_of _ _ _))).trans (rankAt_of _ _ _)).trans ?_
      rw [rankAt_of, ← hv, AlgHom.comp_apply]
      exact congrArg _ (AddMonoidHom.map_trace (τ.alongUnit φ).toAddMonoidHom e.matrix).symm
  exact DFunLike.congr_fun key x

end KTheory.CompactOperatorBundle

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G' G X H P : Type*} [Group G'] [Group G] [TopologicalSpace G'] [TopologicalSpace G]
  [IsTopologicalGroup G'] [CompactSpace G'] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P)

/-- Restriction commutes with the augmentations, so it keeps classes of rank zero. -/
theorem alongK0_mem_twistedK (φ : G' →ₜ* G) {x : equivariantK0 τ.action}
    (hx : x ∈ τ.twistedK) : τ.alongK0 φ x ∈ (τ.along φ).twistedK := by
  have key : ((τ.along φ).augmentation).comp (τ.alongK0 φ) =
      ((equivariantK0.map (AlgHom.id ℂ ℂ) fun _ _ => rfl).comp (equivariantK0.restrict φ)).comp
        τ.augmentation :=
    equivariantK0.hom_ext fun e => by
      simp only [AddMonoidHom.comp_apply, augmentation, alongK0, equivariantK0.restrict_of,
        equivariantK0.map_of]
      refine congrArg equivariantK0.of ?_
      simp only [EquivariantIdempotent.map, equivariantK0.restrictIdempotent]
      congr 1
      ext i j
      simp [alongUnit, Unitization.algebraMap_eq_inl]
  change (τ.along φ).augmentation (τ.alongK0 φ x) = 0
  rw [← AddMonoidHom.comp_apply, key, AddMonoidHom.comp_apply, show τ.augmentation x = 0 from hx,
    map_zero]

/-- Pull-back along a proper map commutes with the augmentations, so it keeps classes of rank
zero. -/
theorem pullbackK0_mem_twistedK {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (f : EquivariantMap G Y X) (hf : IsProperMap f.1)
    {x : equivariantK0 τ.action} (hx : x ∈ τ.twistedK) :
    τ.pullbackK0 f hf x ∈ (τ.pullback f).twistedK := by
  have key : ((τ.pullback f).augmentation).comp (τ.pullbackK0 f hf) = τ.augmentation :=
    equivariantK0.hom_ext fun e => by
      simp only [AddMonoidHom.comp_apply, augmentation, pullbackK0, equivariantK0.map_of]
      refine congrArg equivariantK0.of ?_
      simp only [EquivariantIdempotent.map]
      congr 1
      ext i j
      simp [pullbackUnit, Unitization.algebraMap_eq_inl]
  change (τ.pullback f).augmentation (τ.pullbackK0 f hf x) = 0
  rw [← AddMonoidHom.comp_apply, key]
  exact hx

end KTheory.CompactOperatorBundle

end
