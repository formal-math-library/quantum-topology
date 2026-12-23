/-
Jordan domains: the notion of the proofs and the official one.
-/
import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.DiscImage
import Canon.Published2.PlaneTopology.JordanDomain

/-!
# Jordan domains

`Canon.IsJordanDomain` asks of a bounded domain of the plane with a Jordan curve as boundary that
holomorphic functions without zeros have logarithms on it.  By the theorem of Schoenflies this
holds for every such domain, so the notion is the official one.

## Main results

* `Published2.Links.Plane.isJordanDomain_iff`: the two notions agree.
-/

open Set Metric

namespace Published2.Links.Plane

/-- A subset of the plane is a Jordan domain in the sense of the proofs, where holomorphic functions
without zeros are asked to have logarithms, if and only if it is a Jordan domain in the official
sense, a bounded domain whose boundary is a simple closed curve. -/
theorem isJordanDomain_iff {U : Set ℂ} :
    Canon.IsJordanDomain U ↔ PlaneTopology.IsJordanDomain U where
  mp h :=
    { isOpen := h.isOpen
      isConnected := h.isConnected
      isBounded := h.isBounded
      isSimpleClosedCurve_frontier := by
        obtain ⟨γ, hγ, hinj, e⟩ := h.exists_curve
        exact ⟨γ, (hγ.isClosedEmbedding hinj).isEmbedding, e.symm⟩ }
  mpr h := by
    obtain ⟨γ, hγ, e⟩ := h.isSimpleClosedCurve_frontier
    obtain ⟨a, ha⟩ := h.isConnected.nonempty
    have hdisj : U ⊆ (range γ)ᶜ := fun x hx hx' => by
      rw [e, h.isOpen.frontier_eq] at hx'
      exact hx'.2 hx
    have hU : connectedComponentIn (range γ)ᶜ a = U := by
      refine Subset.antisymm ?_
        (h.isConnected.isPreconnected.subset_connectedComponentIn ha hdisj)
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset h.isOpen
        ⟨a, mem_connectedComponentIn (hdisj ha), ha⟩ fun x ⟨hx, hxc⟩ => ?_
      by_contra hxU
      refine connectedComponentIn_subset _ _ hxc ?_
      rw [e, h.isOpen.frontier_eq]
      exact ⟨hx, hxU⟩
    obtain ⟨F, hF, hFi, -, hFU, -⟩ := Canon.exists_jordan_disc_of_isBounded hγ.continuous
      hγ.injective (hdisj ha) (hU ▸ h.isBounded)
    rw [← hU, ← hFU]
    exact Canon.IsDiscEmbedding.isJordanDomain ⟨hF, hFi⟩

end Published2.Links.Plane
