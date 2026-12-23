/-
Systems of spheres given by regular functions.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Planar
import Canon.Published2.SphereSystem.Basic

/-!
# Systems of spheres given by functions

The proof of Kneser's theorem describes a system of spheres in a smooth three-manifold by a smooth
function `h` that is regular on its zero set.  The spheres are the connected components of the zero
set, and they are a sphere system in the official sense.

## Main results

* `Published2.Links.KneserMilnor.isSphereSystem_iff`
-/

open Metric Set Topology
open scoped Manifold ContDiff

namespace Published2.Links.KneserMilnor

/-- **Systems of spheres.**  A smooth function on a three-manifold describes a system of spheres in
the sense of the proofs exactly when it is regular at its zeros and the connected components of its
zero set are an official sphere system. -/
theorem isSphereSystem_iff {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) :
    KneserMilnor.IsSphereSystem h ↔
      (∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) ∧ SphereSystem.IsSphereSystem
        {S | ∃ x, h x = 0 ∧ connectedComponentIn {y | h y = 0} x = S} := by
  constructor
  · intro H
    refine ⟨H.regular, H.finite_spheres, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, hc, hr, -⟩ := H.exists_collar_univ hx
      exact ⟨hr ▸ (isCompact_range (hc.continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed, c, hc, hr⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact disjoint_left.2 fun z hzx hzy =>
        hne ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)
  · rintro ⟨hr, H⟩
    have hsphere : ∀ x, h x = 0 → Nonempty (connectedComponentIn {y | h y = 0} x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x hx => by
      obtain ⟨-, c, hc, hcS⟩ := H.isEmbeddedSphere _ ⟨x, hx, rfl⟩
      have he : IsEmbedding fun v => c (v, 0) := hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
      exact ⟨(he.toHomeomorph.trans (Homeomorph.setCongr hcS)).symm⟩
    refine ⟨hh, hr, ?_, hsphere⟩
    have hu : {x | h x = 0} =
        ⋃₀ {S | ∃ x, h x = 0 ∧ connectedComponentIn {y | h y = 0} x = S} := by
      refine Subset.antisymm (fun x hx => ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩) ?_
      rintro x ⟨_, ⟨y, -, rfl⟩, hx⟩
      exact connectedComponentIn_subset _ _ hx
    rw [hu]
    refine H.finite.isCompact_sUnion ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e⟩ := hsphere x hx
    have : CompactSpace (connectedComponentIn {y | h y = 0} x) := e.symm.compactSpace
    exact isCompact_iff_compactSpace.2 this

end Published2.Links.KneserMilnor
