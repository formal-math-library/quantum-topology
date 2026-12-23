/-
The hat homology of the mapping cones of the surgery formula, in the proofs and officially.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.ConeCount
import Canon.Published2.HatMappingCone

/-!
# The hat homology of a mapping cone

The hat version of the mapping cone of a knot complex is the part that `U` sends to zero.  The
proofs on cosmetic surgeries divide its cycles of one degree by the boundaries of all its chains,
and officially `Published2.HatMappingCone.homology` divides them by the boundaries of the chains of
the next degree.  As the differential has degree `-1`, these are the same boundaries.

## Main results

* `Published2.Links.HatMappingCone.exists_linearEquiv`: the homologies are isomorphic. -/

open Finsupp FarFloer.Cosmetic KnotFloer KnotFloer.SurgeryFormula KnotFloer.PlusCone

namespace Published2.Links.HatMappingCone

variable {G : Type*} {C : KnotComplex G} (hC : HasFlipEquivalence C) (s : ℤ → ℤ) (x : ℤ)

/-- The cycles are the same. -/
theorem coneCycles_eq : coneCycles hC s x =
    Published2.HatMappingCone.chains C s 1 x ⊓ LinearMap.ker (coneDifferential C hC s 1) := by
  rw [Published2.HatMappingCone.chains, inf_comm (LinearMap.ker (coneU C s)), coneCycles,
    killedCycles]

/-- A boundary of a chain that `U` sends to zero is that of such a chain of the next degree. -/
theorem mem_map_chains_iff {z : ConeBasis C s →₀ ZMod 2} (hz : z ∈ coneCycles hC s x) :
    z ∈ (Published2.HatMappingCone.chains C s 1 (x + 1)).map (coneDifferential C hC s 1) ↔
      z ∈ killedBounds (coneU C s) (coneDifferential C hC s 1) := by
  have h : IsPlusComplex (coneU C s) (coneDifferential C hC s 1) (coneGrading C s 1) := by
    rw [← shiftGrading_coneShift C s 1 zero_le_one]
    exact isPlusComplex_cone hC fun n => coneShift_succ (s := s) (n := n)
  refine ⟨fun ⟨u, hu, e⟩ => ⟨u, hu.1, e⟩, fun ⟨u, hu, e⟩ =>
    ⟨u.filter (coneGrading C s 1 · = x + 1), ⟨?_, filter_mem_degree u _⟩, ?_⟩⟩
  · exact (filter_apply h.U_homogeneous _ u).symm.trans
      ((congrArg _ (show coneU C s u = 0 from hu)).trans (Finsupp.filter_zero _))
  · rw [← filter_apply h.differential_homogeneous, e, add_neg_cancel_right]
    exact filter_eq_of_mem_supported (mem_killedCycles.1 hz).1

/-- **The hat homology of a mapping cone.**  In every degree the hat homology of the mapping cone in
the proofs is isomorphic to the official one, for the cones with `step = 1`, the class of a cycle
going to the class of the same cycle. -/
theorem exists_linearEquiv :
    ∃ φ : coneClasses hC s x ≃ₗ[ZMod 2] Published2.HatMappingCone.homology C hC s 1 x,
      ∀ z : coneCycles hC s x, φ (Submodule.Quotient.mk z) =
        Submodule.Quotient.mk (Submodule.inclusion (coneCycles_eq hC s x).le z) := by
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (coneCycles_eq hC s x)) ?_,
    fun z => rfl⟩
  ext z
  obtain ⟨z, rfl⟩ := (LinearEquiv.ofEq _ _ (coneCycles_eq hC s x)).surjective z
  exact (Submodule.mem_map_equiv _).trans (mem_map_chains_iff hC s x z.2).symm

end Published2.Links.HatMappingCone
