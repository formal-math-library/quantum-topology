/-
A finite measure with the null sets of the Lebesgue class of representations.
-/
import Canon.Lemmas.FurtherTheorems.PickrellXia.ConjugateAverage
import Canon.Lemmas.FurtherTheorems.PickrellXia.Transition
import Canon.FurtherTheorems.PickrellXia

/-!
# The Lebesgue class of representations is a measure class

Countably many smooth parametrisations cover the nonsingular representations of a surface group in a
compact Lie group.  The sum of the images of Lebesgue measure has the null sets of the Lebesgue
class.

## Main results

* `FurtherTheorems.PickrellXia.exists_measure_isLebesgueNull_iff`: the measure.
-/

open Set MeasureTheory TopologicalSpace Goldman
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.PickrellXia

/-- **The Lebesgue class is a measure class**: a finite Borel measure has its null sets. -/
theorem exists_measure_isLebesgueNull_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type*} [Group π] {g : ℕ}
    (e : π ≃* SurfaceGroup g) :
    letI := homTopology π G
    letI : MeasurableSpace (π →* G) := borel _
    ∃ μ : Measure (π →* G), IsFiniteMeasure μ ∧ ∀ A, IsLebesgueNull 𝓘(ℝ, E) A ↔ μ A = 0 := by
  let _ := homTopology π G
  let _ : MeasurableSpace (π →* G) := borel _
  have : BorelSpace (π →* G) := ⟨rfl⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G :=
    ChartedSpace.secondCountable_of_sigmaCompact E G
  have := polishSpace_hom (G := G) e
  -- the parametrisations by nonsingular representations
  let P := Σ n : ℕ, Σ V : Opens (EuclideanSpace ℝ (Fin n)), {ψ : V → (π →* G) //
    IsLocalParametrization 𝓘(ℝ, E) ψ ∧ ∀ y, IsSmoothPoint 𝓘(ℝ, E) (ψ y)}
  obtain ⟨T, hT, hcover⟩ := isOpen_iUnion_countable (fun p : P => range p.2.2.1)
    fun p => p.2.2.2.1.isOpen_range
  have : Countable T := hT
  let ν (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) := volume.toFinite
  let μ (p : T) : Measure (π →* G) := (Measure.comap Subtype.val (ν p.1.1)).map p.1.2.2.1
  have hμ (p : T) (A : Set (π →* G)) :
      μ p A = 0 ↔ volume (Subtype.val '' (p.1.2.2.1 ⁻¹' A)) = 0 := by
    have h := p.1.2.2.2.1
    have h1 : μ p A = ν p.1.1 (Subtype.val '' (p.1.2.2.1 ⁻¹' A)) :=
      ((Topology.IsOpenEmbedding.mk h.isEmbedding h.isOpen_range).measurableEmbedding.map_apply
        _ _).trans ((MeasurableEmbedding.subtype_coe p.1.2.1.isOpen.measurableSet).comap_apply _ _)
    rw [h1, toFinite_apply_eq_zero_iff]
  refine ⟨(Measure.sum μ).toFinite, inferInstance, fun A => ?_⟩
  rw [toFinite_apply_eq_zero_iff, Measure.sum_apply_eq_zero]
  refine ⟨fun h p => (hμ p A).2 (h _ _ _ p.1.2.2.2.1 p.1.2.2.2.2), fun h n V ψ hψ hs => ?_⟩
  have hsub : ψ ⁻¹' A ⊆ ⋃ p : T, ψ ⁻¹' (A ∩ range p.1.2.2.1) := fun y hy => by
    have hy' : ψ y ∈ ⋃ p ∈ T, range p.2.2.1 := by
      rw [hcover]
      exact mem_iUnion.2 ⟨(⟨n, V, ψ, hψ, hs⟩ : P), mem_range_self y⟩
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy'
    exact mem_iUnion.2 ⟨⟨p, hp⟩, hy, hyp⟩
  refine measure_mono_null (image_mono hsub) ?_
  rw [image_iUnion]
  exact measure_iUnion_null fun p => volume_preimage_eq_zero p.1.2.2.2.1 hψ inter_subset_right
    (measure_mono_null (image_mono (preimage_mono inter_subset_left)) ((hμ p A).1 (h p)))

end FurtherTheorems.PickrellXia
