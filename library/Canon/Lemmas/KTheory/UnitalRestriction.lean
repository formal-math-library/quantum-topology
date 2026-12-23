/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.GroupRestriction

/-!
# Restriction and pull-back of classes of sections with a unit adjoined

The maps of the twisted groups that a homomorphism of groups and a proper map give come from maps of
the larger groups `K_0` of the sections with a unit adjoined.

## Main definitions

* `KTheory.CompactOperatorBundle.alongK0 τ φ`: restriction along a homomorphism.
* `KTheory.CompactOperatorBundle.pullbackK0 τ f hf`: pull-back along a proper map.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G' G X H P : Type*} [Group G'] [Group G] [TopologicalSpace G'] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P) (φ : G' →ₜ* G)

/-- The sections of a twisting as those of the twisting for `G'`. -/
def alongSection : τ.sectionAlgebra →ₙₐ[ℂ] (τ.along φ).sectionAlgebra where
  toFun s := ⟨fun p => s.1 p.out, s.2⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The sections with a unit as those of the twisting for `G'`. -/
def alongUnit :
    Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] Unitization ℂ (τ.along φ).sectionAlgebra :=
  Unitization.lift ((Unitization.inrNonUnitalAlgHom ℂ (τ.along φ).sectionAlgebra).comp
    (τ.alongSection φ))

/-- Reading sections for `G'` commutes with the translations. -/
theorem alongUnit_action (g : G') (x : Unitization ℂ τ.sectionAlgebra) :
    τ.alongUnit φ ((τ.action.comp φ.toMonoidHom) g x) =
      (τ.along φ).action g (τ.alongUnit φ x) := by
  have key : ∀ s, τ.alongSection φ (τ.translate (φ g) s) =
      (τ.along φ).translate g (τ.alongSection φ s) := fun s =>
    Subtype.ext <| funext fun p => by
      change s.1 ((φ g)⁻¹ • p.out) = s.1 (φ g⁻¹ • p.out)
      rw [map_inv]
  ext
  · simp [alongUnit, action, Unitization.algebraMap_eq_inl]
  · simp [alongUnit, action, Unitization.algebraMap_eq_inl, key]

/-- **Restriction of twisted classes** along `φ : G' → G`: a twisted bundle with an action of `G`
as one with an action of `G'`. -/
def alongK0 : equivariantK0 τ.action →+ equivariantK0 (τ.along φ).action :=
  (equivariantK0.map (τ.alongUnit φ) (τ.alongUnit_action φ)).comp (equivariantK0.restrict φ)

section pullback

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  (f : EquivariantMap G Y X)

variable (hf : IsProperMap f.1)

/-- The sections pulled back along a proper map. -/
def pullbackSection : τ.sectionAlgebra →ₙₐ[ℂ] (τ.pullback f).sectionAlgebra where
  toFun s := ⟨fun q => s.1 q.1.2, (τ.isBundleMap_pullback f).isSection_comp hf s.2⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The sections with a unit pulled back along a proper map. -/
def pullbackUnit :
    Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] Unitization ℂ (τ.pullback f).sectionAlgebra :=
  Unitization.lift ((Unitization.inrNonUnitalAlgHom ℂ (τ.pullback f).sectionAlgebra).comp
    (τ.pullbackSection f hf))

/-- Pull-back of sections commutes with the translations. -/
theorem pullbackUnit_action (g : G) (x : Unitization ℂ τ.sectionAlgebra) :
    τ.pullbackUnit f hf (τ.action g x) = (τ.pullback f).action g (τ.pullbackUnit f hf x) := by
  have key : ∀ s, τ.pullbackSection f hf (τ.translate g s) =
      (τ.pullback f).translate g (τ.pullbackSection f hf s) := fun _ => rfl
  ext
  · simp [pullbackUnit, action, Unitization.algebraMap_eq_inl]
  · simp [pullbackUnit, action, Unitization.algebraMap_eq_inl, key]

/-- **Pull-back of twisted classes** along a proper equivariant map `f : Y → X`, from the twisting
`τ` to its pull-back. -/
def pullbackK0 : equivariantK0 τ.action →+ equivariantK0 (τ.pullback f).action :=
  equivariantK0.map (τ.pullbackUnit f hf) (τ.pullbackUnit_action f hf)

end pullback

end KTheory.CompactOperatorBundle
