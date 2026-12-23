/-
Solvable subalgebras lie in the Lie algebras of Borel subgroups.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Existence

/-!
# Borel subgroups that contain a solvable subalgebra

Every solvable subalgebra of the Lie algebra of an affine algebraic group lies in the Lie algebra
of a Borel subgroup.

See more: Arzhantsev–Zaidenberg, Borel subalgebras of Lie algebras of vector fields,
arXiv:2510.17223, Section 1 (Introduction); Etingof, Lie groups and Lie algebras, arXiv:2201.09397,
51.5.

## Main results

* `HopfAlgebra.exists_borel_le_idealLie`: solvable subalgebras.
-/

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- **A solvable subalgebra lies in the Lie algebra of a Borel subgroup.** -/
theorem exists_borel_le_idealLie (L : LieSubalgebra k (PointDerivation k H))
    [LieAlgebra.IsSolvable L] :
    ∃ (J : Ideal H) (_ : J.IsHopfIdeal k), Minimal (fun I : Ideal H ↦
      IsOppositeBorelPair.IsSmoothConnected k I ∧ Group.IsSolvable (pointsOn k I)) J ∧
        L ≤ idealLie k J := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  have : FiniteDimensional k (PointDerivation k H) :=
    FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective hM)
  let S : Set (Submodule k (PointDerivation k H)) :=
    {s | L.toSubmodule ≤ s ∧ IsOppositeBorelPair.IsSmoothConnected k (generatedIdeal s) ∧
      Group.IsSolvable (pointsOn k (generatedIdeal s))}
  obtain ⟨s, hs, hmax⟩ := (wellFounded_gt (α := Submodule k (PointDerivation k H))).has_min S
    ⟨L.toSubmodule, le_rfl, isSmoothConnected_generatedIdeal _, isSolvable_closure_generatedIdeal L⟩
  have : (generatedIdeal s).IsHopfIdeal k := hs.2.1.1
  refine ⟨generatedIdeal s, this, ⟨hs.2, fun I hI hle ↦ ?_⟩,
    hs.1.trans (le_idealLie_generatedIdeal s)⟩
  have := hI.1.1
  have := hI.1.2.2
  have hI' := eq_generatedIdeal_idealLie (k := k) I
  have hle' : s ≤ (idealLie k I).toSubmodule := (le_idealLie_generatedIdeal s).trans
    fun ξ hξ a ha ↦ hξ a (hle ha)
  have hmem : (idealLie k I).toSubmodule ∈ S := by
    refine ⟨hs.1.trans hle', hI' ▸ hI.1, ?_⟩
    rw [← hI']
    exact hI.2
  rw [hI', ← eq_of_le_of_not_lt hle' (hmax _ hmem)]

end HopfAlgebra
