/-
The connecting map of the Mayer–Vietoris sequence in the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.SingularHomology.ReducedFunctor
import Canon.Lemmas.Links2.SquareSequence
import Canon.Published2.MayerVietoris

/-!
# The connecting map of the Mayer–Vietoris sequence

For a cover of a space by two open sets the proofs construct the connecting map of reduced integral
homology on cycles.  It is the official connecting homomorphism.

## Main results

* `Published2.Links.SingularHomology.reducedHomologyEquiv_connectingMap`
-/

open CategoryTheory AlgebraicTopology Set SingularHomology

namespace Published2.Links.SingularHomology

universe u

/-- The official connecting homomorphism on cycles: for chains `x` of `A` and `y` of `B` and a chain
`z` of `A ∩ B` with `z = ∂x` in `A` and `z = -∂y` in `B`, the class of `x + y` goes to that of
`z`. -/
theorem reducedConnecting_cycleClass (R : Type u) [CommRing R] {X : TopCat.{u}} (A B : Set X)
    (h : interior A ∪ interior B = univ) (n : ℕ)
    (x : (TopCat.augmentedSingularChainComplex R (TopCat.of A)).X (n + 2))
    (y : (TopCat.augmentedSingularChainComplex R (TopCat.of B)).X (n + 2))
    (z : (TopCat.augmentedSingularChainComplex R (TopCat.of ↥(A ∩ B))).X (n + 1))
    (hx : ((TopCat.augmentedSingularChainMap (subspaceInclusion inter_subset_left)).f
      (n + 1)).hom z =
        ((TopCat.augmentedSingularChainComplex R (TopCat.of A)).d (n + 2) (n + 1)).hom x)
    (hy : ((TopCat.augmentedSingularChainMap (subspaceInclusion inter_subset_right)).f
      (n + 1)).hom z =
        -((TopCat.augmentedSingularChainComplex R (TopCat.of B)).d (n + 2) (n + 1)).hom y) :
    (MayerVietoris.reducedConnecting R A B h n).hom
        (cycleClass R (TopCat.augmentedSingularChainComplex R X) (n + 2)
          (((TopCat.augmentedSingularChainMap (subspaceι A)).f (n + 2)).hom x +
            ((TopCat.augmentedSingularChainMap (subspaceι B)).f (n + 2)).hom y)) =
      cycleClass R (TopCat.augmentedSingularChainComplex R (TopCat.of ↥(A ∩ B))) (n + 1) z := by
  have e := SplitSquare.inv_δ_cycleClass (SmallChains.augmentedShortComplex_shortExact R A B)
    (n + 1) (SmallChains.augmentedHomotopyEquiv R A B h).hom
    ((SmallChains.augmentedHomotopyEquiv R A B h).toHomologyIso (n + 2)) rfl x y z hx hy
  rw [SmallChains.augmentedInl_comp, SmallChains.augmentedInr_comp] at e
  exact e

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : Set X}

/-- The connecting map of the proofs for a cover by two open sets is the official connecting
homomorphism of reduced homology. -/
theorem reducedHomologyEquiv_connectingMap (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (h : interior U ∪ interior V = univ) (a : Canon.ReducedHomology X (n + 1)) :
    reducedHomologyEquiv ↥(U ∩ V) n (Canon.connectingMap hU hV hUV n a) =
      (MayerVietoris.reducedConnecting ℤ (X := TopCat.of X) U V h n).hom
        (reducedHomologyEquiv X (n + 1) a) := by
  obtain ⟨z, rfl⟩ := Canon.reducedClass_surjective a
  obtain ⟨y, hzy⟩ := Canon.exists_isConnectingPair hU hV hUV z
  rw [Canon.connectingMap_reducedClass hU hV hUV hzy]
  obtain ⟨a, ha, b, hb, ⟨w, hw⟩, hy⟩ := hzy
  obtain ⟨a, rfl⟩ := Canon.exists_pushChain_eq ha
  obtain ⟨b, rfl⟩ := Canon.exists_pushChain_eq hb
  have hc : Canon.pushChain (Canon.subtypeInclusion U) (n + 1) a +
      Canon.pushChain (Canon.subtypeInclusion V) (n + 1) b ∈ Canon.reducedCycles X (n + 1) := by
    rw [← sub_sub_cancel z.1 (_ + _), ← hw]
    exact sub_mem z.2 (Canon.singularBoundary_mem_reducedCycles w)
  have hx : Canon.pushChain (ContinuousMap.inclusion inter_subset_left) n y.1 =
      Canon.singularBoundary U n a := by
    refine Canon.pushChain_subtypeInclusion_injective U ?_
    rw [Canon.pushChain_singularBoundary, ← hy]
    exact (Canon.pushChain_comp _ _ y.1).symm
  have hx' : Canon.pushChain (ContinuousMap.inclusion inter_subset_right) n y.1 =
      -Canon.singularBoundary V n b := by
    refine Canon.pushChain_subtypeInclusion_injective V ?_
    rw [map_neg, Canon.pushChain_singularBoundary, eq_neg_iff_add_eq_zero]
    refine Eq.trans ?_ ((map_add (Canon.singularBoundary X n) _ _).symm.trans hc)
    exact congrArg (· + _) ((Canon.pushChain_comp _ _ y.1).symm.trans hy)
  rw [Canon.reducedClass_eq_of_sub_eq (a := z) (b := ⟨_, hc⟩) hw, reducedHomologyEquiv_cycleClass,
    reducedHomologyEquiv_cycleClass]
  refine (reducedConnecting_cycleClass ℤ (X := TopCat.of X) U V h n (toAugmented U (n + 1) a)
    (toAugmented V (n + 1) b) (toAugmented ↥(U ∩ V) n y.1) ?_ ?_).symm.trans ?_
  · exact (Canon.pushChain_eq_map _ _).symm.trans hx
  · exact (Canon.pushChain_eq_map _ _).symm.trans hx'
  · refine congrArg _ (congrArg (cycleClass ℤ (augmented X) (n + 2)) ?_)
    exact congrArg₂ (· + ·) (Canon.pushChain_eq_map _ a).symm (Canon.pushChain_eq_map _ b).symm

end Published2.Links.SingularHomology
