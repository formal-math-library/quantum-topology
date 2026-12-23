/-
Stallings' theorem for the fundamental group of a space with vanishing second homology.
-/
import Canon.Lemmas.FundamentalGroup.CentralExtensionLift
import Canon.Lemmas.GroupTheory.StallingsQuotient
import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# Stallings' theorem on nilpotent quotients

Let `X` be a path-connected space with vanishing second homology and `f` a homomorphism from a
free group to its fundamental group that is bijective on the abelianisations.  Then `f` induces
isomorphisms of the quotients by all terms of the lower central series.  This is the case of
Stallings' theorem that homology cylinders over a surface with boundary need.

## Main results

* `FundamentalGroup.projective_homology_one_of_abelianization`: the first homology is free.
* `FundamentalGroup.bijective_map_lowerCentralSeries_of_homology_two`: the isomorphisms.
* `FundamentalGroup.comap_lowerCentralSeries_of_homology_two`: the inverse images of the terms.
-/

universe u

open CategoryTheory AlgebraicTopology

namespace FundamentalGroup

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {α : Type*}

/-- The first homology of a space is projective when the abelianised fundamental group is that
of a free group. -/
theorem projective_homology_one_of_abelianization (x : X)
    (f : FreeGroup α →* FundamentalGroup X x)
    (hab : Function.Bijective (Abelianization.map f)) :
    Module.Projective ℤ ((singularChainsOver ℤ X).homology 1) := by
  let e : FreeAbelianGroup α ≃+ Additive (Abelianization (FundamentalGroup X x)) :=
    MulEquiv.toAdditive (MulEquiv.ofBijective _ hab)
  have h0 : Module.Free ℤ (FreeAbelianGroup α) :=
    Module.Free.of_equiv (FreeAbelianGroup.equivFinsupp α).symm.toIntLinearEquiv
  have h1 : Module.Free ℤ (Additive (Abelianization (FundamentalGroup X x))) :=
    Module.Free.of_equiv e.toIntLinearEquiv
  have : Module.Free ℤ ((singularChainsOver ℤ X).homology 1) :=
    Module.Free.of_equiv ((TensorProduct.lid ℤ _).symm.trans
      (Hurewicz.hurewiczIso X (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ))
        (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) x).toLinearEquiv)
  infer_instance

variable {α : Type u}

/-- The inverse image of a term of the lower central series of the fundamental group is the term
of the free group, when the second homology vanishes and `f` is bijective on abelianisations. -/
theorem comap_lowerCentralSeries_of_homology_two (x : X)
    (f : FreeGroup α →* FundamentalGroup X x)
    (hab : Function.Bijective (Abelianization.map f))
    (h2 : Subsingleton ((singularChainsOver ℤ X).homology 2)) (m : ℕ) :
    ((⊤ : Subgroup (FundamentalGroup X x)).lowerCentralSeries m).comap f =
      (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries m :=
  have := projective_homology_one_of_abelianization x f hab
  FreeGroup.comap_lowerCentralSeries_eq f hab
    (fun _ _ _ _ p hp hc ψ => exists_lift_of_homology_two x p hp hc h2 ψ) m

/-- **Stallings' theorem**: for a path-connected space with vanishing second homology, a
homomorphism from a free group to the fundamental group that is bijective on abelianisations is
bijective on the quotients by the terms of the lower central series. -/
theorem bijective_map_lowerCentralSeries_of_homology_two (x : X)
    (f : FreeGroup α →* FundamentalGroup X x)
    (hab : Function.Bijective (Abelianization.map f))
    (h2 : Subsingleton ((singularChainsOver ℤ X).homology 2)) (m : ℕ) :
    Function.Bijective (QuotientGroup.map ((⊤ : Subgroup (FreeGroup α)).lowerCentralSeries m)
      ((⊤ : Subgroup (FundamentalGroup X x)).lowerCentralSeries m) f
      (comap_lowerCentralSeries_of_homology_two x f hab h2 m).ge) :=
  have := projective_homology_one_of_abelianization x f hab
  FreeGroup.bijective_map_lowerCentralSeries f hab
    (fun _ _ _ _ p hp hc ψ => exists_lift_of_homology_two x p hp hc h2 ψ) m

end FundamentalGroup
