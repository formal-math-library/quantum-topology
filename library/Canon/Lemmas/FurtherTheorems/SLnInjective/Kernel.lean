/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.RaisedStates

/-!
# Injective maps on the reduced `SLₙ` skein algebra

For `n ≤ 3` an algebra map on the reduced `SLₙ` skein algebra of a triangulated surface is injective
if it is injective on the span of the webs with highest states.

## Main results

* `FurtherTheorems.SLnInjective.injective_of_highest`: the criterion.
* `FurtherTheorems.SLnInjective.span_highest_eq_top`: on a surface without boundary all webs have
  highest states.
-/

open scoped Manifold ContDiff
open Skein

namespace FurtherTheorems.SLnInjective

open SLnQuantumTrace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*}
  {lam : Surface.IdealTriangulation S F E} {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ}

/-- **Injectivity on the reduced algebra** follows from that on the span of the webs with highest
states. -/
theorem injective_of_highest (hlam : lam.IsSmooth (𝓡∂ 2) o) (hn : 2 ≤ n) (hn3 : n ≤ 3)
    {A : Type*} [Ring A] [Algebra R A] (φ : ReducedSLnSkein n o R v →ₐ[R] A)
    (h : ∀ y ∈ Submodule.span R (StatedSLnSkein.mk o R v '' {W | HasHighestStates W}),
      φ (.ofStated n o R v y) = 0 → y = 0) : Function.Injective φ := by
  refine (injective_iff_map_eq_zero φ).2 fun y hy => ?_
  obtain ⟨x, rfl⟩ : ∃ x, ReducedSLnSkein.ofStated n o R v x = y := RingCon.mkₐ_surjective _ y
  obtain ⟨m, m', hm, z, hz, e⟩ := exists_mul_mem_highest (ReducedSLnSkein.ofStated n o R v) hlam hn
    hn3 (fun W hW => (RingCon.eq _).2 ((TwoSidedIdeal.mem_iff _ _).1
      (TwoSidedIdeal.subset_span ⟨W, hW, rfl⟩))) x
  change ReducedSLnSkein.ofStated n o R v z = _ at e
  have h0 := h z hz (by rw [e, map_mul, hy, mul_zero])
  rw [← one_mul (ReducedSLnSkein.ofStated n o R v x), ← hm, mul_assoc, ← e, h0, map_zero, mul_zero]

/-- On a surface without boundary all webs have highest states. -/
theorem span_highest_eq_top (hb : (𝓡∂ 2).boundary S = ∅) :
    Submodule.span R (StatedSLnSkein.mk o R v '' {W : FramedWeb (𝓡∂ 2) S n | HasHighestStates W}) =
      ⊤ := by
  rw [← StatedSLnSkein.span_range_mk, ← Set.image_univ]
  congr 2
  refine Set.eq_univ_of_forall fun W k _ => Set.eq_empty_of_forall_notMem fun p hp => ?_
  have := (FramedWeb.states_subset _ hp).2
  rwa [hb] at this

end FurtherTheorems.SLnInjective
