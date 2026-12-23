/-
Even cohomology of a finite cyclic group with divisible coefficients vanishes.
-/
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Even cohomology of cyclic groups with divisible trivial coefficients

* `groupCohomology.even_eq_zero_of_surjective_norm`: for a finite cyclic group the positive even
  cohomology vanishes when the norm of the representation is surjective.
* `groupCohomology.even_trivial_eq_zero`: so it does for trivial coefficients divisible by the
  order of the group, as `k^×` for an algebraically closed field `k`.
-/

universe u

open CategoryTheory

namespace groupCohomology

variable {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]

/-- Positive even cohomology of a finite cyclic group vanishes when the norm is surjective. -/
theorem even_eq_zero_of_surjective_norm (A : Rep R G) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (i : ℕ) [NeZero i] (hi : Even i)
    (hN : Function.Surjective A.norm.hom) (x : groupCohomology A i) : x = 0 := by
  let S := Rep.FiniteCyclicGroup.normHomCompSub A g
  let e := Rep.FiniteCyclicGroup.groupCohomologyIsoEven A g hg i hi
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance (e.hom x)
  obtain ⟨y, rfl⟩ : ∃ y, Rep.FiniteCyclicGroup.groupCohomologyπEven A g hg i hi y = x := by
    refine ⟨S.moduleCatCyclesIso.hom z, ?_⟩
    change e.inv (S.homologyπ (S.moduleCatCyclesIso.inv (S.moduleCatCyclesIso.hom z))) = x
    rw [S.moduleCatCyclesIso.hom_inv_id_apply, hz, e.hom_inv_id_apply]
  rw [Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff]
  exact hN y.1

/-- Positive even cohomology of a finite cyclic group with trivial coefficients divisible by the
order of the group vanishes. -/
theorem even_trivial_eq_zero {V : Type u} [AddCommGroup V] [Module R V] (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (i : ℕ) [NeZero i] (hi : Even i)
    (hdiv : ∀ v : V, ∃ u : V, Fintype.card G • u = v)
    (x : groupCohomology (Rep.trivial R G V) i) : x = 0 := by
  refine even_eq_zero_of_surjective_norm _ g hg i hi (fun v => ?_) x
  obtain ⟨u, hu⟩ := hdiv v
  refine ⟨u, ?_⟩
  change (Representation.norm _) u = v
  simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply]
  change ∑ _h : G, u = v
  rw [Finset.sum_const, Finset.card_univ, hu]

end groupCohomology
