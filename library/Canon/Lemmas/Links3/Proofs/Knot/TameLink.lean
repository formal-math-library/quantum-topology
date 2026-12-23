/-
Tame links as unions of cores of disjoint tubes and as disjoint unions of knots with tubes.
-/
import Canon.Bridge.Proofs.Knot.Tame
import Canon.QuantumHyperbolic.StateSum.Proofs.StraightLink

/-!
# Tame links

`Canon.IsTameLink` asks for finitely many disjoint tubes, each extending to an open embedding of
`S¹ × ℂ`, whose cores make up the set; `QuantumHyperbolic.IsTameLink` asks for finitely many
disjoint knots, each with a closed tubular neighbourhood. The first implies the second in every
space. In a Hausdorff space the tubes can be shrunk until they are disjoint, and the two notions
are the same.

## Main results

* `Published3.Links.TameLink.isTameLink_of_isTameLink`
* `Published3.Links.TameLink.isTameLink_iff`
-/

open Set Topology

namespace Published3.Links.TameLink

variable {X : Type*} [TopologicalSpace X] {L : Set X}

/-- The union of the cores of disjoint tubes is a disjoint union of knots with tubular
neighbourhoods. -/
theorem isTameLink_of_isTameLink (h : Canon.IsTameLink L) : QuantumHyperbolic.IsTameLink L := by
  obtain ⟨n, τ, hτ, rfl⟩ := h
  refine ⟨n, fun i => Canon.tubeCore (τ i), fun i j hij => ?_, rfl,
    fun i => ⟨τ i, Knot.isTube_of_isTube (hτ.isTube i)⟩⟩
  exact (hτ.disjoint hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)

/-- In a Hausdorff space a subset is the union of the cores of finitely many disjoint tubes exactly
when it is a finite disjoint union of knots with tubular neighbourhoods. -/
theorem isTameLink_iff [T2Space X] : Canon.IsTameLink L ↔ QuantumHyperbolic.IsTameLink L := by
  refine ⟨isTameLink_of_isTameLink, fun h => ?_⟩
  obtain ⟨n, σ, hσ, hd, rfl⟩ := h.exists_openTubes
  refine ⟨n, fun i p => σ i (p.1, p.2), ⟨fun i => ⟨σ i, hσ i, fun _ => rfl⟩, fun i j hij => ?_⟩,
    iUnion_congr fun i => ?_⟩
  · refine (hd hij).mono ?_ ?_ <;> rintro _ ⟨p, rfl⟩ <;> exact mem_range_self _
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(z, 0), rfl, rfl⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨z, congrArg (σ i) (Prod.ext rfl (Eq.symm hw))⟩

end Published3.Links.TameLink
