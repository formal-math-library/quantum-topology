/-
The regions with marked points are the closures of domains with smooth boundary.
-/
import Canon.Khovanov.Mutation.Region
import Canon.Lemmas.Analysis.BoundaryEquation

/-!
# The regions of Wehrli's cobordisms

* `Supplements.MarkedRegion.exists_isConnected_interior_iff`: the regions with connected inside
  are the closures of the domains of the plane with smooth boundary.
-/

open Set
open scoped ContDiff Topology

namespace Supplements.MarkedRegion

/-- **The regions are the closures of domains.** The closure `U` of a domain of the plane, with a
finite set `P` of points of its boundary, is a region with marked points if its boundary is smooth,
that is, if `U` is one side of a smooth curve near each point of the boundary. All regions with
connected inside are of this kind. -/
theorem exists_isConnected_interior_iff {U : Set ℂ} {P : Finset ℂ} :
    (∃ R : MarkedRegion, IsConnected (interior R.carrier) ∧ R.carrier = U ∧ R.marked = P) ↔
      (∃ V, IsOpen V ∧ IsConnected V ∧ closure V = U) ∧ ↑P ⊆ frontier U ∧
        ∀ p ∈ frontier U, ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧
          ∀ᶠ z in 𝓝 p, z ∈ U ↔ g z ≤ 0 := by
  refine ⟨?_, fun ⟨⟨V, hV, hVc, hVU⟩, hP, h⟩ => ?_⟩
  · rintro ⟨R, hc, rfl, rfl⟩
    obtain ⟨u, hu, hR : R.carrier = u ⁻¹' Iic 0, h⟩ := R.2.1
    rw [hR] at hc ⊢
    exact ⟨⟨_, isOpen_interior, hc, closure_interior_preimage_Iic hu.continuous h⟩, hR ▸ R.2.2,
      fun p hp => ⟨u, hu, h p (frontier_le_subset_eq hu.continuous continuous_const hp),
        .of_forall fun z => Iff.rfl⟩⟩
  · obtain ⟨u, hu, huU, hu'⟩ := exists_contDiff_preimage_Iic_eq (hVU ▸ isClosed_closure) h
    refine ⟨⟨(U, P), ⟨u, hu, huU.symm, hu'⟩, hP⟩, hVc.subset_closure ?_ ?_, rfl, rfl⟩
    · exact interior_maximal (subset_closure.trans hVU.subset) hV
    · exact interior_subset.trans hVU.superset

end Supplements.MarkedRegion
