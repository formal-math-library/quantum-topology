/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheorems.SLnQuantumTrace
import Mathlib.RingTheory.Congruence.Hom

/-!
# Algebra maps on the reduced `SLₙ` skein algebra

An algebra map on the stated `SLₙ` skein algebra factors through the reduced skein algebra exactly
when it kills the bad arcs, and then in one way.

## Main results

* `FurtherTheorems.SLnInjective.exists_reduced_lift`: the factor.
* `FurtherTheorems.SLnInjective.existsUnique_comp_ofStated_iff`: the universal property of the reduced
  skein algebra.
-/

open scoped Manifold ContDiff
open Skein

namespace FurtherTheorems.SLnInjective

open SLnQuantumTrace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {n : ℕ} {R : Type*} [CommRing R]
  {v : Rˣ} {A : Type*} [Ring A] [Algebra R A]

/-- **An algebra map that kills the bad arcs factors through the reduced algebra.** -/
theorem exists_reduced_lift (φ : StatedSLnSkein n o R v →ₐ[R] A)
    (h : ∀ W, IsBadArc o W → φ (StatedSLnSkein.mk o R v W) = 0) :
    ∃ φ' : ReducedSLnSkein n o R v →ₐ[R] A,
      ∀ x, φ' (ReducedSLnSkein.ofStated n o R v x) = φ x := by
  have hle : badArcIdeal n o R v ≤ TwoSidedIdeal.ker φ.toRingHom :=
    TwoSidedIdeal.span_le.2 fun _ ⟨W, hW, e⟩ => (TwoSidedIdeal.mem_ker _).2 (e ▸ h W hW)
  refine ⟨RingCon.liftₐ _ φ fun x y hxy => ?_, fun _ => rfl⟩
  have := (TwoSidedIdeal.mem_ker _).1 (hle ((TwoSidedIdeal.rel_iff _ x y).1 hxy))
  exact sub_eq_zero.1 ((map_sub φ x y).symm.trans this)

/-- **The universal property of the reduced skein algebra.**  An algebra map on the stated `SLₙ`
skein algebra factors through the reduced skein algebra, and then in one way, exactly when it sends
every bad arc to zero. -/
theorem existsUnique_comp_ofStated_iff (φ : StatedSLnSkein n o R v →ₐ[R] A) :
    (∃! φ' : ReducedSLnSkein n o R v →ₐ[R] A, φ'.comp (ReducedSLnSkein.ofStated n o R v) = φ) ↔
      ∀ W, IsBadArc o W → φ (StatedSLnSkein.mk o R v W) = 0 := by
  refine ⟨fun ⟨φ', h, _⟩ W hW => ?_, fun h => ?_⟩
  · have h0 : ReducedSLnSkein.ofStated n o R v (StatedSLnSkein.mk o R v W) = 0 :=
      (RingCon.eq _).2 ((TwoSidedIdeal.mem_iff _ _).1 (TwoSidedIdeal.subset_span ⟨W, hW, rfl⟩))
    rw [← h, AlgHom.comp_apply, h0, map_zero]
  · obtain ⟨φ', h'⟩ := exists_reduced_lift φ h
    refine ⟨φ', AlgHom.ext h', fun ψ hψ => AlgHom.ext fun x => ?_⟩
    obtain ⟨y, rfl⟩ := RingCon.mkₐ_surjective (α := R) (badArcIdeal n o R v).ringCon x
    exact (DFunLike.congr_fun hψ y).trans (h' y).symm

end FurtherTheorems.SLnInjective
