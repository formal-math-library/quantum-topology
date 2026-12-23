/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.PowerSystem

/-!
# Suspended maps to flat connections on circles

A map to the flat connections on some circles is suspended by a vector of `ℝ^d` for each of them.
It pulls back the exterior powers of a twisting and their classes.

## Main definitions

* `FurtherNotions.SurfaceComponents.suspendedMap`: the suspended map.
* `FurtherNotions.SurfaceComponents.pulledTwisting`, `FurtherNotions.SurfaceComponents.pulledClass`:
  twistings and classes pulled back along it.
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting Topology

namespace FurtherNotions.SurfaceComponents

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G Γ Y : Type} [Group G] [TopologicalSpace G] [Group Γ] [TopologicalSpace Γ]
  [TopologicalSpace Y] [MulAction Γ Y] {a : ℕ} {φ : Γ →ₜ* (Fin a → G)}
  (h : EquivariantMap Γ Y (Along φ (Fin a → Conjugation G))) {d : ℕ}

variable (d) in
/-- A map to the flat connections on `a` circles times the identity of their suspension
coordinates. -/
def suspendedMap :
    EquivariantMap Γ (Y × WithTrivialAction Γ (Fin a → EuclideanSpace ℝ (Fin d)))
      (Along φ (CirclePower G d a)) :=
  ⟨⟨fun y => Along.mk φ fun j => ((h.1 y.1).out j, WithTrivialAction.mk (y.2.out j)),
    continuous_pi fun j => (((continuous_apply j).comp h.1.continuous).comp continuous_fst).prodMk
      ((continuous_apply j).comp continuous_snd)⟩,
    fun u y => funext fun j => Prod.ext (congrFun (h.2 u y.1) j) rfl⟩

/-- It is proper for a compact space. -/
theorem isProperMap_suspendedMap [CompactSpace Y] [T2Space G] :
    IsProperMap (suspendedMap h d).1 := by
  have : T2Space (Along φ (Fin a → Conjugation G)) := inferInstanceAs (T2Space (Fin a → G))
  let e : (Along φ (Fin a → Conjugation G) × (Fin a → EuclideanSpace ℝ (Fin d))) ≃ₜ
      Along φ (CirclePower G d a) :=
    { toFun := fun q => Along.mk φ fun j => (q.1.out j, WithTrivialAction.mk (q.2 j))
      invFun := fun q => (Along.mk φ fun j => (q.out j).1, fun j => (q.out j).2.out)
      continuous_toFun := continuous_pi fun j =>
        ((continuous_apply j).comp continuous_fst).prodMk ((continuous_apply j).comp continuous_snd)
      continuous_invFun := (continuous_pi fun j => continuous_fst.comp (continuous_apply j)).prodMk
        (continuous_pi fun j => continuous_snd.comp (continuous_apply j)) }
  exact (e.isProperMap.comp (h.1.continuous.isProperMap.prodMap
    (isProperMap_id (X := Fin a → EuclideanSpace ℝ (Fin d)))) : _)

variable [IsTopologicalGroup G] [ContinuousSMul Γ Y] {K P : Type} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} (T : PowerSystem τ d)

/-- **The exterior power of a twisting** pulled back along the map. -/
abbrev pulledTwisting : CompactOperatorBundle Γ
    (Y × WithTrivialAction Γ (Fin a → EuclideanSpace ℝ (Fin d))) K
      (((T.twisting a).along φ).PullbackFrames (suspendedMap h d)) :=
  ((T.twisting a).along φ).pullback (suspendedMap h d)

/-- **A class on the circles** pulled back along the map. -/
abbrev pulledClass [IsTopologicalGroup Γ] [CompactSpace Γ] [CompactSpace G] [CompactSpace Y]
    [T2Space G] (z : equivariantK0 (T.twisting a).action) :
    equivariantK0 (pulledTwisting h T).action :=
  ((T.twisting a).along φ).pullbackK0 (suspendedMap h d) (isProperMap_suspendedMap h)
    ((T.twisting a).alongK0 φ z)

end FurtherNotions.SurfaceComponents
