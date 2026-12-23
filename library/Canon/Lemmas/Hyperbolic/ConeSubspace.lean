/-
Cone metrics on a subspace that is the whole space.
-/
import Canon.Hyperbolic.ConeVolume
import Canon.Lemmas.Hyperbolic.ConeModel
import Canon.Lemmas.Hyperbolic.HausdorffVolume

/-!
# Cone metrics on the subspace of all points

A metric on a space gives one on the subspace of all its points, with the same completeness, the
same volume and the same cone charts.
-/

namespace Hyperbolic

open scoped ENNReal

/-- A complete or incomplete cone metric on `N`, read on a subset `s` that is all of `N`. -/
theorem exists_metricSpace_subtype_of_eq_univ {N : Type*} [t : TopologicalSpace N] {s : Set N}
    (hs : s = Set.univ) (m : MetricSpace N) (hm : m.toUniformSpace.toTopologicalSpace = t) :
    ∃ m' : MetricSpace s,
      m'.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
      (@CompleteSpace N m.toUniformSpace → @CompleteSpace s m'.toUniformSpace) ∧
      @deformedVolume.metricVolume s m' = @deformedVolume.metricVolume N m ∧
      ∀ (Sing : Set N) (α : N → ℝ), @IsConeManifold N m Sing α →
        @IsConeManifold s m' {y | (y : N) ∈ Sing} fun y => α y := by
  subst hs
  let m' : MetricSpace (Set.univ : Set N) :=
    MetricSpace.induced Subtype.val Subtype.val_injective m
  let E : N ≃ᵢ (Set.univ : Set N) :=
    IsometryEquiv.mk (Equiv.Set.univ N).symm (Isometry.of_dist_eq fun _ _ => rfl)
  refine ⟨m', ?_, fun hc => ?_, ?_, fun Sing α h => ?_⟩
  · show TopologicalSpace.induced Subtype.val m.toUniformSpace.toTopologicalSpace = _
    rw [hm]
    rfl
  · exact E.symm.completeSpace
  · exact (hausdorffVolume_eq_of_isometryEquiv E 3).symm
  · have hch := ConeModel.charts_of_isometryEquiv E (α := α) ⟨h.1, fun y hy => (h.2 y hy).2⟩
    have he : E '' Sing = {y : (Set.univ : Set N) | (y : N) ∈ Sing} := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨z, hz, e⟩
        rw [← e]
        exact hz
      · intro hz
        exact ⟨y, hz, rfl⟩
    rw [he] at hch
    exact ⟨hch.1, fun y hy => ⟨(h.2 y hy).1, hch.2 y hy⟩⟩

end Hyperbolic
