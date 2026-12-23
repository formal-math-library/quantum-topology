/-
Deformed hyperbolic structures on a link complement and hyperbolic cone manifolds.
-/
import Canon.Lemmas.Hyperbolic.LinkStructure.ConeStructure
import Canon.Lemmas.Hyperbolic.LinkStructure.Meridian

/-!
# Deformed structures as cone manifolds

The eigenvalues `exp (± π i a)` of the holonomy of the meridians, for the parameters `a ≠ 0`, say
that the hyperbolic structure on the complement of the link completes to a cone manifold with the
cone angles `2π|a|` along the link.

## Main result

* `Hyperbolic.isDeformedLinkStructure_iff_isConeManifold`
-/

noncomputable section

namespace Hyperbolic

open IsDeformedLinkStructure deformedLinkVolume

/-- **`(N \ L)_a` by its completion.** A hyperbolic metric of finite volume on `N \ L` gives
`(N \ L)_a` if and only if it completes to a hyperbolic cone manifold with the cone angle `2π|a|`
along each component of parameter `a ≠ 0`, and a meridian of each component of parameter `0` has
an upper triangular holonomy with the eigenvalues `1`. -/
theorem isDeformedLinkStructure_iff_isConeManifold {N : Type*} [TopologicalSpace N] {L : Set N}
    {a : ConnectedComponents L → ℝ} [SecondCountableTopology ↥(cusps L a)ᶜ]
    (hK : IsClosed (cusps L a)) (m : MetricSpace ↥Lᶜ) :
    IsDeformedLinkStructure L a m ↔
      m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
      @IsHyperbolicMetric _ m ∧ @deformedVolume.metricVolume _ m < ⊤ ∧
      (∃ m' : MetricSpace ↥(cusps L a)ᶜ,
        m'.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
        @CompleteSpace _ m'.toUniformSpace ∧
        (∀ (x x' : ↥(cusps L a)ᶜ) (h : (x : N) ∈ Lᶜ) (h' : (x' : N) ∈ Lᶜ),
          m'.dist x x' = m.dist ⟨x, h⟩ ⟨x', h'⟩) ∧
        @IsConeManifold _ m' {y | (y : N) ∈ L} (angle L a)) ∧
      ∀ y : L, a (ConnectedComponents.mk y) = 0 → HasMeridianHolonomy L m y 0 := by
  constructor
  · intro h
    obtain ⟨m', h1, h2, h3, h4, -⟩ := h.exists_isConeManifold
    exact ⟨h.1, h.2.1, h.2.2.2.1, ⟨m', h1, h2, h3, h4⟩, fun y hy => hy ▸ h.2.2.2.2 y⟩
  · rintro ⟨h1, h2, h3, ⟨m', h4, h5, h6, h7⟩, h8⟩
    refine ⟨h1, h2, ⟨m', h4, h5, h6⟩, h3, fun y => ?_⟩
    by_cases ha : a (ConnectedComponents.mk y) = 0
    · exact ha ▸ h8 y ha
    · have hy : (y : N) ∈ (cusps L a)ᶜ := fun ⟨_, h⟩ => ha h
      let e := @Homeomorph.mk _ _ instTopologicalSpaceSubtype m'.toUniformSpace.toTopologicalSpace
        (Equiv.refl ↥(cusps L a)ᶜ) (by rw [h4]; exact continuous_id)
        (by rw [h4]; exact continuous_id)
      have he : ∀ S : Set ↥(cusps L a)ᶜ, e '' S = S := Set.image_id
      refine @hasMeridianHolonomy_of_hasConeChart N _ L m _ _ hK _ m' e (fun z => ⟨1, one_pos,
        ?_⟩) ⟨y, hy⟩ y.2 ha ?_
      · rintro ⟨_, hx⟩ ⟨_, hx'⟩ u u' rfl rfl - -
        exact (h6 u u' hx hx').symm
      · have hc := (h7.2 ⟨y, hy⟩ y.2).2
        rw [angle, dif_pos y.2] at hc
        rw [he]
        exact hc

end Hyperbolic
