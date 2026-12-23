/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.KroneckerProduct
import Canon.Lemmas.KTheory.NonUnitalMap
import Canon.Lemmas.KTheory.RestrictionClasses
import Canon.Lemmas.KTheory.UnitalRestriction

/-!
# Laws of restriction along homomorphisms of groups

Restriction of equivariant classes is functorial in the homomorphism, commutes with equivariant
maps of algebras and with products; restriction of twisted classes is functorial, and commutes
with pull-back along proper maps.  So the product of classes for two groups, restricted along the
diagonal, is the product of the two classes for one group.

## Main results

* `KTheory.equivariantK0.restrict_restrict`, `KTheory.equivariantK0.restrict_id`.
* `KTheory.equivariantK0.restrict_map`, `KTheory.equivariantK0.restrict_cross`.
* `KTheory.equivariantK0.restrict_diagonal_cross`: restriction along the diagonal `G → G × G`.
* `KTheory.CompactOperatorBundle.alongK0_alongK0`,
  `KTheory.CompactOperatorBundle.alongK0_pullbackK0`.
-/

noncomputable section

namespace KTheory

namespace equivariantK0

variable {G'' G' G : Type*} [Group G''] [Group G'] [Group G] [TopologicalSpace G'']
  [TopologicalSpace G'] [TopologicalSpace G] {R S D : Type*} [Semiring R] [Algebra ℂ R]
  [Semiring S] [Algebra ℂ S] [Semiring D] [Algebra ℂ D]
  {α : G →* (R →ₐ[ℂ] R)} {β : G →* (S →ₐ[ℂ] S)} {δ : G →* (D →ₐ[ℂ] D)}

/-- Restriction along a composite is the composite of the restrictions. -/
theorem restrict_restrict (φ : G' →ₜ* G) (ψ : G'' →ₜ* G') (x : equivariantK0 α) :
    restrict ψ (restrict φ x) = restrict (φ.comp ψ) x := by
  have key : (restrict ψ).comp (restrict φ) = restrict (α := α) (φ.comp ψ) :=
    hom_ext fun P => by
      rw [AddMonoidHom.comp_apply, restrict_of, restrict_of]
      exact (restrict_of (φ.comp ψ) P).symm
  exact DFunLike.congr_fun key x

/-- Restriction along the identity is the identity. -/
theorem restrict_id (x : equivariantK0 α) : restrict (ContinuousMonoidHom.id G) x = x := by
  have key : restrict (α := α) (ContinuousMonoidHom.id G) = AddMonoidHom.id (equivariantK0 α) :=
    hom_ext fun P => restrict_of (ContinuousMonoidHom.id G) P
  exact DFunLike.congr_fun key x

/-- Restriction commutes with the maps of groups that equivariant maps of algebras give. -/
theorem restrict_map (φ : G' →ₜ* G) (f : R →ₐ[ℂ] S) (hf : ∀ g r, f (α g r) = β g (f r))
    (x : equivariantK0 α) :
    restrict φ (map f hf x) =
      map (α := α.comp φ.toMonoidHom) (β := β.comp φ.toMonoidHom) f (fun g => hf (φ g))
        (restrict φ x) := by
  have key : (restrict φ).comp (map f hf) =
      (map (α := α.comp φ.toMonoidHom) (β := β.comp φ.toMonoidHom) f fun g => hf (φ g)).comp
        (restrict φ) := hom_ext fun P => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, map_of, restrict_of, restrict_of, map_of]
    rfl
  exact DFunLike.congr_fun key x

/-- Two commuting equivariant maps are so for a group that acts through `φ`. -/
def _root_.KTheory.CommutingMaps.restrict (i : CommutingMaps α β δ) (φ : G' →ₜ* G) :
    CommutingMaps (α.comp φ.toMonoidHom) (β.comp φ.toMonoidHom) (δ.comp φ.toMonoidHom) where
  left := i.left
  right := i.right
  left_comm g := i.left_comm (φ g)
  right_comm g := i.right_comm (φ g)
  commute := i.commute

/-- The restriction of a product is the product of the restrictions. -/
theorem restrict_cross (i : CommutingMaps α β δ) (φ : G' →ₜ* G) (x : equivariantK0 α)
    (y : equivariantK0 β) :
    restrict φ (cross i x y) = cross (i.restrict φ) (restrict φ x) (restrict φ y) := by
  have key : (cross i).compr₂ (restrict φ) =
      (((cross (i.restrict φ)).comp (restrict φ)).compl₂ (restrict φ)) := by
    refine hom_ext fun P => hom_ext fun Q => ?_
    rw [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
      restrict_of, restrict_of]
    exact restrict_of φ (i.prod P Q)
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

/-- The product of two classes for the two factors of `G × G`, restricted along the diagonal
`G → G × G`, is their product as classes for `G`. -/
theorem restrict_diagonal_cross {δ : G × G →* (D →ₐ[ℂ] D)}
    (i : CommutingMaps (α.comp (ContinuousMonoidHom.fst G G).toMonoidHom)
      (β.comp (ContinuousMonoidHom.snd G G).toMonoidHom) δ) (x : equivariantK0 α)
    (y : equivariantK0 β) :
    restrict (ContinuousMonoidHom.diag G)
        (cross i (restrict (ContinuousMonoidHom.fst G G) x)
          (restrict (ContinuousMonoidHom.snd G G) y)) =
      cross (α := α) (β := β) (i.restrict (ContinuousMonoidHom.diag G)) x y := by
  rw [restrict_cross, restrict_restrict, restrict_restrict]
  exact congrArg₂ (fun x y => cross (α := α) (β := β)
    (i.restrict (ContinuousMonoidHom.diag G)) x y) (restrict_id x) (restrict_id y)

end equivariantK0

namespace CompactOperatorBundle

variable {G'' G' G X H P : Type*} [Group G''] [Group G'] [Group G] [TopologicalSpace G'']
  [TopologicalSpace G'] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- Restriction of twisted classes along a composite is the composite of the restrictions. -/
theorem alongK0_alongK0 (φ : G' →ₜ* G) (ψ : G'' →ₜ* G') (x : equivariantK0 τ.action) :
    (τ.along φ).alongK0 ψ (τ.alongK0 φ x) = τ.alongK0 (φ.comp ψ) x := by
  have hunit (r : Unitization ℂ τ.sectionAlgebra) :
      (τ.along φ).alongUnit ψ (τ.alongUnit φ r) = τ.alongUnit (φ.comp ψ) r := by
    induction r using Unitization.ind with
    | inl_add_inr z s => ?_
    simp [alongUnit, Unitization.algebraMap_eq_inl]
    rfl
  have key : ((τ.along φ).alongK0 ψ).comp (τ.alongK0 φ) = τ.alongK0 (φ.comp ψ) :=
    equivariantK0.hom_ext fun P => by
      simp only [alongK0, AddMonoidHom.comp_apply, equivariantK0.restrict_of,
        equivariantK0.map_of]
      exact congrArg equivariantK0.of (EquivariantIdempotent.mk_congr
        (Matrix.ext fun i j => hunit (P.matrix i j)))
  exact DFunLike.congr_fun key x

/-- Restriction of twisted classes along the identity is the identity. -/
theorem alongK0_id (x : equivariantK0 τ.action) :
    τ.alongK0 (ContinuousMonoidHom.id G) x = x := by
  have hunit (r : Unitization ℂ τ.sectionAlgebra) :
      τ.alongUnit (ContinuousMonoidHom.id G) r = r := by
    induction r using Unitization.ind with
    | inl_add_inr z s => ?_
    simp [alongUnit, Unitization.algebraMap_eq_inl]
    rfl
  have key : τ.alongK0 (ContinuousMonoidHom.id G) = AddMonoidHom.id (equivariantK0 τ.action) :=
    equivariantK0.hom_ext fun P => by
      simp only [alongK0, AddMonoidHom.comp_apply, equivariantK0.restrict_of,
        equivariantK0.map_of]
      exact congrArg equivariantK0.of (EquivariantIdempotent.mk_congr
        (Matrix.ext fun i j => hunit (P.matrix i j)))
  exact DFunLike.congr_fun key x

/-- An equivariant map as one for a group that acts through a homomorphism. -/
def _root_.KTheory.EquivariantMap.along {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    (f : EquivariantMap G Y X) (φ : G' →ₜ* G) : EquivariantMap G' (Along φ Y) (Along φ X) :=
  ⟨⟨fun y => Along.mk φ (f.1 y.out), f.1.continuous⟩, fun g y => f.2 (φ g) y.out⟩

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- Pull-back along a proper map commutes with restriction along a homomorphism. -/
theorem alongK0_pullbackK0 {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (f : EquivariantMap G Y X) (hf : IsProperMap f.1) (φ : G' →ₜ* G)
    (x : equivariantK0 τ.action) :
    (τ.pullback f).alongK0 φ (τ.pullbackK0 f hf x) =
      (τ.along φ).pullbackK0 (f.along φ) hf (τ.alongK0 φ x) := by
  have hunit (r : Unitization ℂ τ.sectionAlgebra) :
      (τ.pullback f).alongUnit φ (τ.pullbackUnit f hf r) =
        (τ.along φ).pullbackUnit (f.along φ) hf (τ.alongUnit φ r) := by
    induction r using Unitization.ind with
    | inl_add_inr z s => ?_
    simp [alongUnit, pullbackUnit, Unitization.algebraMap_eq_inl]
    rfl
  have key : ((τ.pullback f).alongK0 φ).comp (τ.pullbackK0 f hf) =
      ((τ.along φ).pullbackK0 (f.along φ) hf).comp (τ.alongK0 φ) :=
    equivariantK0.hom_ext fun P => by
      simp only [alongK0, pullbackK0, AddMonoidHom.comp_apply, equivariantK0.restrict_of,
        equivariantK0.map_of]
      exact congrArg equivariantK0.of (EquivariantIdempotent.mk_congr
        (Matrix.ext fun i j => hunit (P.matrix i j)))
  exact DFunLike.congr_fun key x

end CompactOperatorBundle

end KTheory
