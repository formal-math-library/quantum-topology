/-
The restriction of local homology used for convex sets is the official one.
-/
import Canon.Lemmas.Links2.Proofs.LocalHomology.Maps
import Canon.Models.ConvexLocalHomology

/-!
# Restriction of local homology, as used for convex sets

`ConvexLocalHomology.restrict R h k` is the map `H_k(M, M ∖ L; R) → H_k(M, M ∖ K; R)` for `K ⊆ L`,
on the homology of all singular chains.  The official restriction `TopCat.localHomologyRestrict`
is taken on normalized singular chains, in degrees `ℤ`.

## Main results

* `Published2.Links.LocalHomology.lhIso_restrict`: the two maps agree, for every space, all subsets
  `K ⊆ L` of it and every degree, under the comparison of the two chain complexes.
* `Published2.Links.LocalHomology.bijective_localHomologyRestrict_iff`: one is bijective exactly
  when the other is.
-/

universe u

open CategoryTheory TopCat

namespace Published2.Links.LocalHomology

variable (R : Type u) [CommRing R] {M : Type u} [TopologicalSpace M]

/-- **Restriction of local homology agrees**: for all subsets `K ⊆ L` of a space `M` and every
degree `k`, the comparison `lhIso` of all singular chains with the normalized ones carries
`ConvexLocalHomology.restrict`, the map from `H_k(M, M ∖ L; R)` to `H_k(M, M ∖ K; R)`, to the
official `TopCat.localHomologyRestrict`. -/
theorem lhIso_restrict {K L : Set M} (h : K ⊆ L) (k : ℕ) (a : ConvexLocalHomology.LH R M L k) :
    (lhIso R K k).hom (ConvexLocalHomology.restrict R h k a) =
      localHomologyRestrict R (of M) h k ((lhIso R L k).hom a) :=
  lhIso_lhMap_id R h k a

/-- The official restriction from `L` to `K` is bijective exactly when the one of the proofs is. -/
theorem bijective_localHomologyRestrict_iff {K L : Set M} (h : K ⊆ L) (k : ℕ) :
    Function.Bijective (localHomologyRestrict R (of M) h k) ↔
      Function.Bijective (ConvexLocalHomology.restrict R h k) := by
  have e : (localHomologyRestrict R (of M) h k) ∘ (lhIso R L k).toLinearEquiv =
      (lhIso R K k).toLinearEquiv ∘ ConvexLocalHomology.restrict R h k :=
    funext fun a => (lhIso_restrict R h k a).symm
  rw [← (lhIso R L k).toLinearEquiv.bijective.of_comp_iff, e,
    (lhIso R K k).toLinearEquiv.bijective.of_comp_iff']

end Published2.Links.LocalHomology
