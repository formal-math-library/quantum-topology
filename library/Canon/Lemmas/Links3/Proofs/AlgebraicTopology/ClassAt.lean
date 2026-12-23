import Canon.AlgebraicTopology.Manifold.Orientation
import Canon.Lemmas.NormalSurfaces.Orientation.ClassAt
import Canon.Lemmas.SingularHomology.PairIsoNaturality

/-!
# The class at a point of a class along a set

The proof about the orientation of a glued 3-manifold restricts a class of `H₃(X, X ∖ V; ℤ)` to a
point `y` of `V`.  This is the official restriction of local homology, under the isomorphism of the
homology of a pair of normalized singular chains with that of all singular chains.
-/

noncomputable section

open AlgebraicTopology CategoryTheory

namespace Published3.Links.LocalHomology

/-- **The class at a point** is the official restriction of the class to this point. -/
theorem classAt_agreement {X : Type} [TopologicalSpace X] {V : Set X} {y : X} (hy : y ∈ V)
    (z : (TopCat.relativeSingularHomologyFunctor ℤ 3).obj (TopCat.pair (TopCat.of X) Vᶜ)) :
    NormalSurfaces.classAt
        ((TopCat.relativeSingularHomologyPairIso ℤ (TopCat.of X) Vᶜ 3).hom.hom z) hy =
      (TopCat.relativeSingularHomologyPairIso ℤ (TopCat.of X) {y}ᶜ 3).hom.hom
        ((TopCat.localHomologyRestrict ℤ (TopCat.of X) (Set.singleton_subset_iff.2 hy) 3).hom z) :=
  (ConcreteCategory.congr_hom (TopCat.relativeSingularHomologyPairIso_hom_naturality ℤ (TopCat.of X)
    (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hy)) 3) z).symm

end Published3.Links.LocalHomology
