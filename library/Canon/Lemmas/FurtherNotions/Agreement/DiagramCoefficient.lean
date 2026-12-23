/-
The coefficient of the empty diagram in the rational skein algebra of a marked surface.
-/
import Canon.Lemmas.FurtherNotions.OpenSurface.StateModule
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The coefficient of the empty diagram

The classes of the irreducible diagrams are a basis of the skein algebra of a marked surface, and so
of its tensor product with `ℚ`.  The coefficient of the empty diagram in this basis is an additive
map.

* `FurtherNotions.exists_coefficient_empty`: the map.
-/

open MarkedSurface Set
open scoped Manifold ContDiff TensorProduct

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- The coefficient of the empty diagram in the rational skein algebra: an additive map that sends
`1` to `1` and the class of every other irreducible diagram to `0`. -/
theorem exists_coefficient_empty (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    ∃ G : SkeinAlgebra M ⊗[ℤ] ℚ →+ ℚ, G 1 = 1 ∧
      ∀ K, IsIrreducible M K → K.Nonempty → G (SkeinAlgebra.mk M K ⊗ₜ[ℤ] 1) = 0 := by
  obtain ⟨Φ, hΦ⟩ := OpenSurface.exists_linearMap_stateModule hSM hS
  have hE : IsIrreducible M ∅ := by
    refine ⟨isCurveDiagram_empty M, fun p hp => hp.elim, ?_, ?_, ?_⟩
    · rintro K' ⟨B, C, hD, hK, -⟩
      exact not_nonempty_empty ((SkeinAlgebra.nonempty_of_isDisk hD).mono (hK ▸ subset_union_right))
    · rintro K' p ⟨B, C, hD, hK, -⟩
      exact not_nonempty_empty ((SkeinAlgebra.nonempty_of_isDisk hD).mono (hK ▸ subset_union_right))
    · rintro ⟨B, C, K', p, hD, -, hK, -⟩
      exact not_nonempty_empty ((SkeinAlgebra.nonempty_of_isDisk hD).mono (hK ▸ subset_union_right))
  set c : SkeinAlgebra M →ₗ[ℤ] ℤ := (Finsupp.lapply (IrrClass.mk M hE)).comp Φ with hc
  have key : ∀ x, TensorProduct.lift ((LinearMap.lsmul ℤ ℚ).comp c) (x ⊗ₜ[ℤ] (1 : ℚ)) = c x :=
    fun x => by
      rw [TensorProduct.lift.tmul]
      exact (zsmul_eq_mul _ _).trans (mul_one _)
  refine ⟨(TensorProduct.lift ((LinearMap.lsmul ℤ ℚ).comp c)).toAddMonoidHom, ?_,
    fun K hK hn => (key _).trans ?_⟩
  · refine (key 1).trans ?_
    rw [← SkeinAlgebra.mk_empty M, hc, LinearMap.comp_apply, hΦ ∅ hE]
    simp [StateModule.of]
  · have hne : IrrClass.mk M hK ≠ IrrClass.mk M hE := fun h => by
      obtain ⟨g, -, -, -, h1⟩ := (IrrClass.mk_eq_mk_iff hK hE).1 h
      exact hn.ne_empty (image_eq_empty.1 h1)
    rw [hc, LinearMap.comp_apply, hΦ K hK]
    simp [StateModule.of, hne]

end FurtherNotions
