/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.BoundaryRestrict
import Canon.Lemmas.KTheory.Banach.SkeletalTower

/-!
# Suspended maps along a change of group

A map of algebras that is equivariant along a homomorphism of groups gives maps of the suspended
equivariant `K_0`.

## Main definitions

* `KTheory.AlgAction.suspendedRestrict`: the map.
-/

open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory.AlgAction

variable {G K : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  {A A' B B' : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [NonUnitalNormedRing A'] [NormedSpace ℂ A'] [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A']
  [NonUnitalNormedRing B'] [NormedSpace ℂ B'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B']
  {α : AlgAction G A} {α' : AlgAction K A'} {β : AlgAction G B} {β' : AlgAction K B'}
  {ψ : K →* G} {hψ : Continuous ψ}

/-- **The suspended map of a map equivariant along a homomorphism of groups.** -/
def suspendedRestrict {f : A →ₙₐ[ℂ] A'} (hf : (α.comap ψ hψ).IsEquivariant α' f)
    (hc : Continuous f) (Y : Type*) [TopologicalSpace Y] :
    (α.zeroAtInfty Y).k0 →+ (α'.zeroAtInfty Y).k0 :=
  (k0Map (α := (α.zeroAtInfty Y).comap ψ hψ)
    (mapValues Y f hc) (IsEquivariant.mapValues hf hc)).comp
      ((α.zeroAtInfty Y).k0Restrict ψ hψ)

end KTheory.AlgAction
