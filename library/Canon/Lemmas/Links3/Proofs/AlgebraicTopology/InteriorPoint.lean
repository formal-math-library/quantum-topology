import Canon.AlgebraicTopology.Manifold.Orientation
import Canon.Lemmas.SingularHomology.PairIsoNaturality
import Canon.Manifold3.GromovNorm.Proofs.CompactTransfer.Detection

/-!
# Restriction of relative classes to interior points

The proof about the Gromov norm restricts a class of a manifold modulo its boundary to an interior
point.  This is the official restriction of local homology from the interior to the point: the
boundary is the complement of the interior.
-/

open AlgebraicTopology CategoryTheory Set TopManifold

universe u

namespace Published3.Links.LocalHomology

variable (R : Type u) [CommRing R] {M : Type u} [TopologicalSpace M]

/-- The homology modulo the complement of the complement of a subset is the homology modulo the
subset. -/
noncomputable def complIso (B : Set M) (n : ℕ) :
    (TopCat.relativeSingularHomologyFunctor R n).obj (TopCat.pair (TopCat.of M) Bᶜᶜ) ≅
      relativeHomology R (univ : Set M) B (subset_univ B) n :=
  TopCat.relativeSingularHomologyPairIso R (TopCat.of M) Bᶜᶜ n ≪≫
    eqToIso (by simp only [compl_compl])

/-- **The restriction to an interior point** of a class modulo the boundary is the official
restriction from the interior. -/
theorem restrictLocal_agreement {n : ℕ} {y : M} (hy : y ∉ manifoldBoundary (n + 1) M)
    (z : (TopCat.relativeSingularHomologyFunctor R (n + 1 : ℕ)).obj
      (TopCat.pair (TopCat.of M) (manifoldBoundary (n + 1) M)ᶜᶜ)) :
    (Manifold3.GromovThurston.restrictLocal R hy).hom ((complIso R _ (n + 1)).hom z) =
      (TopCat.relativeSingularHomologyPairIso R (TopCat.of M) {y}ᶜ (n + 1)).hom
        (TopCat.localHomologyRestrict R (TopCat.of M) (singleton_subset_iff.2 hy) _ z) := by
  have key {A B C : Set M} (e : A = B) (hA : A ⊆ C) (hB : B ⊆ C) :
      eqToHom (by rw [e]) ≫ relativeHomology.map R (ContinuousMap.id M) (subset_univ B)
        (subset_univ C) (mapsTo_univ _ _) hB (n + 1) =
      relativeHomology.map R (ContinuousMap.id M) (subset_univ A) (subset_univ C)
        (mapsTo_univ _ _) hA (n + 1) := by
    subst e
    exact Category.id_comp _
  have hsub : (manifoldBoundary (n + 1) M)ᶜᶜ ⊆ {y}ᶜ :=
    compl_subset_compl.2 (singleton_subset_iff.2 hy)
  have h₁ := TopCat.relativeSingularHomologyPairIso_hom_naturality R (TopCat.of M) hsub (n + 1)
  have h₂ : (complIso R (manifoldBoundary (n + 1) M) (n + 1)).hom ≫
      Manifold3.GromovThurston.restrictLocal R hy =
      TopCat.localHomologyRestrict R (TopCat.of M) (singleton_subset_iff.2 hy) _ ≫
        (TopCat.relativeSingularHomologyPairIso R (TopCat.of M) {y}ᶜ (n + 1)).hom := by
    refine Eq.trans ?_ h₁.symm
    rw [← key (compl_compl (manifoldBoundary (n + 1) M)) hsub (compl_compl
      (manifoldBoundary (n + 1) M) ▸ hsub)]
    rfl
  exact ConcreteCategory.congr_hom h₂ z

end Published3.Links.LocalHomology
