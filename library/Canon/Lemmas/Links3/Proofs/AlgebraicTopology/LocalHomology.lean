import Canon.AlgebraicTopology.Manifold.Orientation
import Canon.Lemmas.SingularHomology.PairIsoNaturality
import Canon.Models.LocalHomologyPairs

/-!
# Restriction of local homology: all singular chains and normalized chains

The local homology `H_n(M, M ∖ K; R)` of a subset `K` of a space `M` is formed in the models from
all singular chains (`LocalHomologyPairs.LH`) and officially from normalized singular chains
(`TopCat.relativeSingularHomologyFunctor`). The projection of all chains onto the normalized ones
is an isomorphism of these modules, and it carries the restriction from a set to a subset, and in
particular to a point, to the official restriction.
-/

universe u

noncomputable section

open CategoryTheory Limits

namespace Published3.Links.LocalHomology

variable (R : Type u) [CommRing R] (M : Type u) [TopologicalSpace M]

/-- The two local homology modules of a subset are isomorphic: the official one, of normalized
singular chains, and that of all singular chains. -/
def localHomologyIso (K : Set M) (n : ℕ) :
    (TopCat.relativeSingularHomologyFunctor R n).obj (TopCat.pair (TopCat.of M) Kᶜ) ≅
      LocalHomologyPairs.LH R M K n :=
  TopCat.relativeSingularHomologyIso R (TopCat.pair (TopCat.of M) Kᶜ).hom n

variable {M} {K L : Set M}

/-- The isomorphisms of the two kinds of local homology commute with the restrictions. -/
theorem localHomologyRestrict_comp_localHomologyIso_hom (h : K ⊆ L) (n : ℕ) :
    TopCat.localHomologyRestrict R (TopCat.of M) h n ≫ (localHomologyIso R M K n).hom =
      (localHomologyIso R M L n).hom ≫
        TopPair.singularHomologyMap R (LocalHomologyPairs.pairRestrict h) n := by
  let r := TopCat.pairRestrict (TopCat.of M) (Set.compl_subset_compl.2 h)
  have w : (TopCat.pair (TopCat.of M) Lᶜ).hom ≫ r.right =
      r.left ≫ (TopCat.pair (TopCat.of M) Kᶜ).hom := rfl
  have e1 := TopCat.relativeSingularHomologyIsoNormalizedNat_hom_naturality R _ _ r.left r.right w n
  have e2 := TopCat.homologyCokernelSingularIsoNormalized_hom_naturality R _ _ r.left r.right w n
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at e2
  exact ((reassoc_of% e1) _).trans ((congrArg _ e2.symm).trans (Category.assoc _ _ _).symm)

/-- **Restriction to a subset.** For `K ⊆ L` the restriction `H_n(M, M ∖ L; R) → H_n(M, M ∖ K; R)`
of the models is the official one, read through the isomorphisms of the two kinds of local
homology. -/
theorem restrict_agreement (h : K ⊆ L) (n : ℕ)
    (z : (TopCat.relativeSingularHomologyFunctor R n).obj (TopCat.pair (TopCat.of M) Lᶜ)) :
    LocalHomologyPairs.restrict R h n ((localHomologyIso R M L n).hom z) =
      (localHomologyIso R M K n).hom (TopCat.localHomologyRestrict R (TopCat.of M) h n z) :=
  (ConcreteCategory.congr_hom (localHomologyRestrict_comp_localHomologyIso_hom R h n) z).symm

/-- **Restriction to a point.** For a point `x` of `K` the map
`H_n(M, M ∖ K; R) → H_n(M, M ∖ x; R)` of the models is the official restriction to the subset
`{x}`, read through the isomorphisms of the two kinds of local homology. -/
theorem toPoint_agreement {x : M} (hx : x ∈ K) (n : ℕ)
    (z : (TopCat.relativeSingularHomologyFunctor R n).obj (TopCat.pair (TopCat.of M) Kᶜ)) :
    LocalHomologyPairs.toPoint R hx n ((localHomologyIso R M K n).hom z) =
      (localHomologyIso R M {x} n).hom
        (TopCat.localHomologyRestrict R (TopCat.of M) (Set.singleton_subset_iff.2 hx) n z) :=
  restrict_agreement R _ n z

end Published3.Links.LocalHomology
