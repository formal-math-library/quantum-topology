/-
Maximal tori through a toral subspace of the Lie algebra.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus

/-!
# Maximal tori through toral subspaces

Every toral subspace of the Lie algebra of an affine algebraic group lies in a maximal one, which
is the Lie algebra of a maximal torus.

## Main results

* `HopfAlgebra.PointDerivation.IsToral.exists_minimal_isTorus_ker`: the maximal torus.
-/

noncomputable section

universe u

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- Every toral subspace lies in the Lie algebra of a maximal torus. -/
theorem PointDerivation.IsToral.exists_minimal_isTorus_ker
    {s : Submodule k (PointDerivation k H)} (hs : PointDerivation.IsToral s) :
    ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X)
      (φ : H →ₐc[k] AddMonoidAlgebra k X), Function.Surjective φ ∧
      Minimal (IsOppositeBorelPair.IsTorus k)
        (RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X)) ∧
      s ≤ LinearMap.range (PointDerivation.map φ).toLinearMap := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  have : FiniteDimensional k (PointDerivation k H) :=
    FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective hM)
  obtain ⟨t, ⟨ht, hst⟩, htmax⟩ := (wellFounded_gt (α := Submodule k (PointDerivation k H))).has_min
    {t | PointDerivation.IsToral t ∧ s ≤ t} ⟨s, hs, le_rfl⟩
  obtain ⟨hfree, hfin⟩ := free_finite_toralCharacters ht
  have : UniqueSums (toralCharacters ht) :=
    (Module.Free.chooseBasis ℤ _).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have : IsDomain (AddMonoidAlgebra k (toralCharacters ht)) := NoZeroDivisors.to_isDomain _
  refine ⟨toralCharacters ht, inferInstance, hfree, hfin, toralTorusMap ht,
    toralTorusMap_surjective ht, ⟨SatakeCategory.isTorus_ker _ (toralTorusMap_surjective ht),
      fun J hJ hle ↦ ?_⟩, hst.trans ht.le_range_map⟩
  have : J.IsHopfIdeal k := hJ.1.1
  have : ConnectedSpace (PrimeSpectrum (H ⧸ J)) := hJ.1.2.2
  have htJ : t ≤ (idealLie k J).toSubmodule := fun ξ hξ a ha ↦
    toForm_eq_zero_of_mem_generatedIdeal t (ker_le_generatedIdeal _ ht.le_range_map (hle ha)) hξ
  have heq : t = (idealLie k J).toSubmodule := eq_of_le_of_not_lt htJ fun hlt ↦
    htmax _ ⟨isToral_idealLie hJ, hst.trans htJ⟩ hlt
  exact (ker_le_generatedIdeal _ ht.le_range_map).trans
    (heq ▸ (eq_generatedIdeal_idealLie (k := k) J).ge)

end HopfAlgebra

end
