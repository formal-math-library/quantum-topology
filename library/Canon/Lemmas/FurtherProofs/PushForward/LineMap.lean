/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardRestrict

/-!
# Classes of scalar functions and their push-forward along frames

The equivariant `K`-classes of the scalar functions on a space are pulled back along proper maps and
changes of the group, and extended by zero along open embeddings.  Frames `F` of a twisting over an
open embedding and a vector `v` give a line in the algebra over each of its points, and a function
times the projection on this line is a section: this takes classes of functions to twisted classes.

## Main definitions

* `KTheory.ScalarK`: the classes of scalar functions, with `scalarPull` and `scalarPush`.
* `KTheory.repAct`: the action of the representation ring on equivariant `K`-groups.
* `KTheory.CompactOperatorBundle.IsLineMap`: the map of functions to sections.
* `KTheory.CompactOperatorBundle.IsLineMap.push`: its map of classes.
-/

open Topology InnerProductSpace

noncomputable section

namespace KTheory

open CompactOperatorBundle

section scalar

variable (G V : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace V] [MulAction G V]
  [ContinuousSMul G V]

/-- The equivariant classes of scalar functions on `V` with a unit adjoined. -/
abbrev ScalarK : Type _ :=
  equivariantK0 (trivialTwisting G V ℂ).action

variable {G V} {K W : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace W] [MulAction K W]
  [ContinuousSMul K W]

/-- The pull-back along a proper map and a change of the group. -/
def scalarPull {ψ : K →* G} (hψ : Continuous ψ) {v : W → V} (hv : IsProperMap v)
    (hvg : ∀ k w, v (k • w) = ψ k • v w) : ScalarK G V →+ ScalarK K W :=
  restrictMap (sectionUnitMap_action_along _ (scalarsComp_translate hv hvg)) hψ

/-- An equivariant map is a map of the twistings by scalars. -/
theorem isBundleMap_scalar {V' : Type*} [TopologicalSpace V'] [MulAction G V']
    [ContinuousSMul G V'] (J : EquivariantMap G V V') :
    IsBundleMap (trivialTwisting G V ℂ) (trivialTwisting G V' ℂ) J.1 (Prod.map J.1 id) where
  continuous_map := J.1.continuous.prodMap continuous_id
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g r := (congrArg (Prod.map J.1 id) (smul_trivialTwisting g r)).trans
    ((Prod.ext (J.2 g r.1) rfl : Prod.map J.1 id (g • r.1, r.2) = (g • J.1 r.1, r.2)).trans
      (smul_trivialTwisting g (J.1 r.1, r.2)).symm)

/-- The extension by zero along an open embedding. -/
def scalarPush [IsTopologicalGroup G] [CompactSpace G] {V' : Type*} [TopologicalSpace V']
    [T2Space V'] [MulAction G V'] [ContinuousSMul G V'] (J : EquivariantMap G V V')
    (hJ : IsOpenEmbedding J.1) : ScalarK G V →+ ScalarK G V' :=
  (isBundleMap_scalar J).push hJ

omit [TopologicalSpace G] in
/-- The numbers commute with every algebra. -/
theorem isCommutingPair_numbers {R : Type*} [Semiring R] [Algebra ℂ R] (σ : G →* (R →ₐ[ℂ] R)) :
    IsCommutingPair (1 : G →* (ℂ →ₐ[ℂ] ℂ)) σ σ (Algebra.ofId ℂ R) (AlgHom.id ℂ R) :=
  ⟨fun a b => Algebra.commutes a b, fun g a => ((σ g).commutes a).symm, fun _ _ => rfl⟩

/-- The action of the representation ring on an equivariant `K`-group. -/
def repAct {R : Type*} [Semiring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)} :
    equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) →+ equivariantK0 σ →+ equivariantK0 σ :=
  k0Product (isCommutingPair_numbers σ)

end scalar

namespace CompactOperatorBundle

variable {G Ω Z H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Ω] [MulAction G Ω]
  [ContinuousSMul G Ω] [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G Z H P}

variable (τ) in
/-- The map `φ` takes a function `b` on `Ω` to the section that at the frame `F w` is `b w` times the
projection on the line of `v`, and zero off the image of `J`. -/
structure IsLineMap (J : Ω → Z) (F : Ω → P) (v : H)
    (φ : (trivialTwisting G Ω ℂ).sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra) : Prop where
  /-- It is equivariant. -/
  map_translate : ∀ g b, φ ((trivialTwisting G Ω ℂ).translate g b) = τ.translate g (φ b)
  /-- Its values at the frames. -/
  apply_act : ∀ b w (u : unitary (H →L[ℂ] H)), (φ b).1 (τ.act (F w) u) =
    scalarOf (b.1 (unitFrame G w)) • (star (u : H →L[ℂ] H) * rankOne ℂ v v * u)
  /-- It is zero elsewhere. -/
  apply_eq_zero : ∀ b p, τ.proj p ∉ Set.range J → (φ b).1 p = 0

/-- The map of classes. -/
def IsLineMap.push {J : Ω → Z} {F : Ω → P} {v : H}
    {φ : (trivialTwisting G Ω ℂ).sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra}
    (hφ : τ.IsLineMap J F v φ) : ScalarK G Ω →+ equivariantK0 τ.action :=
  equivariantK0.map (sectionUnitMap φ) (sectionUnitMap_action φ hφ.map_translate)

end CompactOperatorBundle

end KTheory
