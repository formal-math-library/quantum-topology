/-
Cone manifolds are completions of deformed link structures.
-/
import Canon.Lemmas.Hyperbolic.LinkConeAngle
import Canon.Lemmas.Hyperbolic.LinkStructure.Meridian
import Canon.Lemmas.Hyperbolic.LinkStructure.PathMetric

/-!
# Deformed link structures from cone manifolds

Let the space without the cusps be a complete cone manifold with the cone angles `2π|a|`.  If the
meridians about the cusps have parabolic holonomy, the path metric on the complement of the link is
a deformed link structure of the same volume.

## Main result

* `Hyperbolic.exists_isDeformedLinkStructure`.
-/

open Set Metric Topology

noncomputable section

namespace Hyperbolic

open IsDeformedLinkStructure

/-- The deformed volume is at most that of each structure. -/
theorem IsDeformedLinkStructure.deformedLinkVolume_le {N : Type*} [TopologicalSpace N] {L : Set N}
    {a : ConnectedComponents L → ℝ} {m : MetricSpace ↥Lᶜ} (h : IsDeformedLinkStructure L a m) :
    deformedLinkVolume L a ≤ @deformedVolume.metricVolume _ m :=
  iInf_le_of_le ⟨m, h⟩ le_rfl

/-- **A deformed link structure from its completion.** -/
theorem exists_isDeformedLinkStructure {N : Type*} [TopologicalSpace N] {L : Set N}
    {a : ConnectedComponents L → ℝ} [PathConnectedSpace ↥Lᶜ]
    [SecondCountableTopology ↥(deformedLinkVolume.cusps L a)ᶜ] (hL : IsClosed L)
    (hK : IsClosed (deformedLinkVolume.cusps L a))
    (m' : MetricSpace ↥(deformedLinkVolume.cusps L a)ᶜ)
    (htop : m'.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype)
    (hcomplete : @CompleteSpace _ m'.toUniformSpace)
    (hcone : @IsConeManifold _ m' {y | (y : N) ∈ L} (deformedLinkVolume.angle L a))
    (hfin : @deformedVolume.metricVolume _ m' < ⊤)
    (hcusp : ∀ m : MetricSpace ↥Lᶜ,
      (∀ z, ∃ r > 0, ∀ (x x' : ↥Lᶜ) (u u' : ↥(deformedLinkVolume.cusps L a)ᶜ), (u : N) = x →
        (u' : N) = x' → m'.dist u z < r → m'.dist u' z < r → m.dist x x' = m'.dist u u') →
      ∀ y : L, a (ConnectedComponents.mk y) = 0 → HasMeridianHolonomy L m y 0) :
    ∃ m, IsDeformedLinkStructure L a m ∧
      @deformedVolume.metricVolume _ m = @deformedVolume.metricVolume _ m' := by
  let e := @Homeomorph.mk _ _ instTopologicalSpaceSubtype m'.toUniformSpace.toTopologicalSpace
    (Equiv.refl ↥(deformedLinkVolume.cusps L a)ᶜ) (by rw [htop]; exact continuous_id)
    (by rw [htop]; exact continuous_id)
  have hsc : @SecondCountableTopology _ m'.toUniformSpace.toTopologicalSpace := by
    rw [htop]; infer_instance
  have he : ∀ S : Set ↥(deformedLinkVolume.cusps L a)ᶜ, e '' S = S := image_id
  have hKL : deformedLinkVolume.cusps L a ⊆ L := fun x ⟨h, _⟩ => h
  obtain ⟨m, h1, h2, h3, h4, h5⟩ := @Branched.exists_pathMetric N _ L _ hL hKL _ _ m' hcomplete hsc
    e _ (by rw [he]; exact hcone)
  refine ⟨m, ⟨h1, h2, h3, h4.trans_lt hfin, fun y => ?_⟩, h4⟩
  by_cases ha : a (ConnectedComponents.mk y) = 0
  · rw [ha]
    exact hcusp m h5 y ha
  · have hy : (y : N) ∈ (deformedLinkVolume.cusps L a)ᶜ := fun ⟨_, h⟩ => ha h
    refine @hasMeridianHolonomy_of_hasConeChart N _ L m _ _ hK _ m' e h5 ⟨y, hy⟩ y.2 ha ?_
    have hc := (hcone.2 ⟨y, hy⟩ y.2).2
    rw [deformedLinkVolume.angle, dif_pos y.2] at hc
    rw [he]
    exact hc

end Hyperbolic
