/-
The partially ordered set of the unions of smooth discs in a surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SmoothDiscs
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.DiscOpens

/-!
# Unions of smooth discs in a surface

The proofs on factorization homology use the partially ordered set `Bridge.SmoothDiscs e` of the
unions of smooth discs in an oriented surface `M`, as open subsets of a homeomorphic copy of `M`,
which may lie in another universe.  It is the official set of the open subsets of `M` that are
diffeomorphic to a finite disjoint union of planes, ordered by inclusion.

## Main results

* `Published2.Links.SmoothDiscs.isDiskUnion_restrict_iff`: the open subsets are the same.
* `Published2.Links.SmoothDiscs.smoothDiscsEquiv`: the isomorphism of partially ordered sets.
-/

universe u w

noncomputable section

open FactorizationHomology TopologicalSpace

namespace Published2.Links.SmoothDiscs

variable {M : Surface.{u} false}

/-- An open subset of an oriented surface is, as a surface, a disjoint union of planes with their
standard orientations exactly when it is diffeomorphic to a finite disjoint union of planes. -/
theorem isDiskUnion_restrict_iff (U : Opens M) :
    (M.restrict U).IsDiskUnion false ↔ U ∈ DiskOpens.smoothDiskUnions M.corners 2 M := by
  refine Iff.trans ⟨fun h => ⟨_, M.ofRestrict U, h, Bridge.range_ofRestrict U⟩, ?_⟩
    DiscOpens.isDiscOpen_iff
  rintro ⟨D, g, hD, hg⟩
  obtain rfl : Bridge.imageOpens g = U := Opens.ext hg
  exact Bridge.isDiskUnion_restrict_imageOpens hD g

variable {M₀ : Type w} [TopologicalSpace M₀] (e : M ≃ₜ M₀)

/-- **Unions of smooth discs.**  The partially ordered set of the proofs is isomorphic to the
official one: an open subset of the copy corresponds to its preimage in the surface. -/
def smoothDiscsEquiv :
    Bridge.SmoothDiscs e ≃o DiskOpens.smoothDiskUnions M.corners 2 M :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun U : Bridge.SmoothDiscs e =>
      (⟨Bridge.pullOpens e U.1.1, (isDiskUnion_restrict_iff _).1 U.2⟩ :
        DiskOpens.smoothDiskUnions M.corners 2 M))
    fun _ _ => (Bridge.SmoothDiscs.le_iff e).symm) fun U =>
      ⟨Bridge.SmoothDiscs.ofHom e ((isDiskUnion_restrict_iff U.1).2 U.2) (M.ofRestrict U.1),
        Subtype.ext ((Bridge.SmoothDiscs.pullOpens_ofHom e _ _).trans
          (Opens.ext (Bridge.range_ofRestrict U.1)))⟩

/-- An open subset of the copy corresponds to its preimage in the surface. -/
theorem coe_smoothDiscsEquiv (U : Bridge.SmoothDiscs e) :
    ((smoothDiscsEquiv e U).1 : Set M) = e ⁻¹' U.1.1 :=
  rfl

end Published2.Links.SmoothDiscs
